--[[
Offline Mode read-state sync: sends the read/unread changes made in the
Offline list to the accounts' servers, and pulls Miniflux read-state deltas.

Automatic mode runs it when the device comes online, before a download, and
before a remote account's tree loads; manual mode only from the Offline
menu or the Dispatcher action. It runs in one go (no yields), so the queue
cannot change under it. Items that fail stay queued for the next run.
]]

local ConfirmBox = require("ui/widget/confirmbox")
local InfoMessage = require("ui/widget/infomessage")
local NetworkMgr = require("ui/network/manager")
local UIManager = require("ui/uimanager")
local logger = require("logger")
local _ = require("gettext")
local T = require("ffi/util").template

local OfflineStore = require("rssreader_offline_store")
local OfflineDownload = require("rssreader_offline_download")

local OfflineSync = {}

local LOG_TAG = "RSSReader Offline"
-- Above this many server requests, an automatic sync asks first.
local CONFIRM_REQUESTS = 20
local BATCH_SIZE = 100
local MINIFLUX_BATCH_SIZE = 10

local running = false

local function groupByAccount(queue, only_account)
    local groups, order = {}, {}
    for _i, item in ipairs(queue) do
        if not only_account or item.account == only_account then
            if not groups[item.account] then
                groups[item.account] = {}
                table.insert(order, item.account)
            end
            table.insert(groups[item.account], item)
        end
    end
    return groups, order
end

local function hasBatch(client)
    return type(client.markStoriesAsRead) == "function"
end

local function estimateRequests(client, items, batch_size)
    local reads, unreads = 0, 0
    for _i, item in ipairs(items) do
        if item.read then
            reads = reads + 1
        else
            unreads = unreads + 1
        end
    end
    if hasBatch(client) then
        return math.ceil(reads / (batch_size or BATCH_SIZE)) + unreads
    end
    return reads + unreads
end

-- pcall around a backend call that returns ok, err.
local function call(client, method, ...)
    local fn = client[method]
    if type(fn) ~= "function" then
        return false, "unsupported"
    end
    local call_ok, ok, err, fatal = pcall(fn, client, ...)
    if not call_ok then
        return false, ok, true
    end
    return ok and true or false, err, fatal
end

-- Sends one account's items; every item that reached the server goes into
-- the sent set.
local function sendAccount(client, items, sent)
    local reads, unreads = {}, {}
    for _i, item in ipairs(items) do
        table.insert(item.read and reads or unreads, item)
    end

    if #reads > 0 and hasBatch(client) then
        local stories = {}
        for _i, item in ipairs(reads) do
            table.insert(stories, item.story or {})
        end
        local ok, err = call(client, "markStoriesAsRead", stories)
        if ok then
            for _i, item in ipairs(reads) do
                sent[item] = true
            end
        else
            logger.warn(LOG_TAG, "Batch mark-read failed", err)
        end
    else
        for _i, item in ipairs(reads) do
            local ok, err = call(client, "markStoryAsRead", item.feed_id, item.story or {})
            if ok then
                sent[item] = true
            else
                logger.warn(LOG_TAG, "Mark-read failed", item.key, err)
            end
        end
    end

    for _i, item in ipairs(unreads) do
        local ok, err = call(client, "markStoryAsUnread", item.feed_id, item.story or {})
        if ok then
            sent[item] = true
        else
            logger.warn(LOG_TAG, "Mark-unread failed", item.key, err)
        end
    end
end

-- Miniflux needs a fresh status check only for the batch about to be
-- written. Reuse the existing sender; other backends need no new path.
local function sendMinifluxAccount(client, items, sent, prepare)
    local reads = {}
    local function flush(batch)
        local ready = prepare(batch)
        if ready and #ready > 0 then sendAccount(client, ready, sent) end
    end
    for _, item in ipairs(items) do
        if item.read then
            reads[#reads + 1] = item
            if #reads == MINIFLUX_BATCH_SIZE then flush(reads); reads = {} end
        end
    end
    if #reads > 0 then flush(reads) end
    for _, item in ipairs(items) do
        if not item.read then flush({ item }) end
    end
end

local function entryId(story)
    local id = type(story) == "table" and (story.id or story.story_id)
    return id and tostring(id) or nil
end

-- Pull account-wide Miniflux changes before uploading pending states or
-- applying retention. Match by entry ID, not virtual feed ID: the same
-- article can exist in multiple downloaded lists.
local function pullMiniflux(account_name, client, full_pull, verify_items, feed_states)
    local manifests, cached = {}, {}
    local queue, queue_err = OfflineStore.loadPending()
    if queue_err then return false, queue_err end
    local all_manifests, manifest_err = OfflineStore.listFeeds(account_name)
    if manifest_err and not feed_states then return false, manifest_err end

    local pending, remote = {}, feed_states or {}
    local cursor = OfflineStore.getReadSyncCursor(account_name)
    local earliest, legacy = cursor, false
    for _, manifest in ipairs(all_manifests) do
        if manifest.account_type == "miniflux" then
            table.insert(manifests, manifest)
            for _, entry in ipairs(manifest.stories) do
                local id = entryId(entry.story)
                if id then
                    cached[id] = math.max(cached[id] or 0, math.floor(entry.server_changed_at or 0))
                    -- A legacy entry has no observation time; the first
                    -- bounded delta must include its historical state.
                    if not cursor and not entry.fetched_at and not entry.server_changed_at then
                        earliest, legacy = 0, true
                    end
                end
                -- If the first watermark failed, start before the feed
                -- fetch, not the article's historical server timestamp or
                -- the later completion of downloading its content.
                local bound = entry.fetched_at or entry.server_changed_at
                if not cursor and type(bound) == "number"
                        and (not earliest or bound < earliest) then
                    earliest = bound
                end
            end
        end
    end
    for _, item in ipairs(queue) do
        if item.account == account_name then
            local id = entryId(item.story)
            if not id then return false, "Missing pending Miniflux entry ID" end
            pending[id] = item
        end
    end

    local new_cursor
    if full_pull then
        -- Seed the watermark before the first download. Subsequent passes
        -- never rewind to an old pending edit; check its current state by ID
        -- before uploading instead.
        local start = earliest and (next(cached) or next(pending))
            and math.max(0, math.floor(earliest) - 1) or nil
        -- Newer entry IDs are not in our cache or queue; omit them from
        -- the delta so a busy server does not resend unrelated new articles.
        local min_id, max_id, ids, count = nil, nil, {}, 0
        local function include(id)
            if ids[id] then return end
            ids[id], count = true, count + 1
            id = tonumber(id)
            if not id then return end
            min_id = math.min(min_id or id, id)
            max_id = math.max(max_id or id, id)
        end
        for id in pairs(cached) do include(id) end
        for id in pairs(pending) do include(id) end
        -- For sparse legacy IDs, individual requests are cheaper than
        -- fetching many pages of unrelated historical article content.
        local sparse = legacy and min_id and max_id - min_id + 1 > count * 100
        local ok, result = client:fetchChangedEntries(not sparse and start or nil, function(id, read, changed_at)
            if cached[id] or pending[id] then
                remote[id] = { read = read, changed_at = changed_at }
            end
        end, max_id, min_id)
        if not ok then return false, result end
        new_cursor = result
        if sparse then
            for id in pairs(ids) do
                local found, state = client:fetchEntryReadState(id)
                if not found then return false, state end
                remote[id] = state
            end
        end
    end

    -- Verify only the batch about to be sent. The delta's upper bound is
    -- not sufficient evidence for a later status write.
    local unverified = {}
    for _, item in ipairs(verify_items or {}) do
        local id = entryId(item.story)
        local ok, state, fatal = call(client, "fetchEntryReadState", id)
        if not ok and fatal then return false, state end
        if not ok or (state.changed_at and state.changed_at < (cached[id] or 0)) then
            unverified[item.key] = true
            logger.warn(LOG_TAG, "Read-state verification failed", item.key, ok and "Stale Miniflux read state" or state)
        else
            remote[id] = state
        end
    end
    for id, state in pairs(remote) do
        if state.changed_at and state.changed_at < (cached[id] or 0) then
            remote[id] = nil
        end
    end

    -- Choose a winner once per entry, then apply it to every cached copy.
    local resolved = {}
    for id, item in pairs(pending) do
        local state = remote[id]
        if state and (state.missing or state.read == item.read
                or not OfflineStore.localReadWins(item, state.changed_at)) then
            resolved[item.key] = true
        end
        -- Only the full account pull may restore pending edits without
        -- remote evidence. A feed page or verification batch handles its IDs.
        if (not resolved[item.key] or state.missing)
                and (state or (full_pull and OfflineStore.localReadWins(item, cached[id]))) then
            remote[id] = { read = item.read, changed_at = state and state.changed_at, local_edit = true }
        end
    end
    for _, manifest in ipairs(manifests) do
        local dirty = false
        for _, entry in ipairs(manifest.stories) do
            local state = remote[entryId(entry.story)]
            if state and (state.local_edit or (state.changed_at and state.changed_at >= math.floor(entry.server_changed_at or 0))) then
                if entry.read ~= state.read then
                    entry.read, dirty = state.read, true
                end
                if state.changed_at and state.changed_at > (entry.server_changed_at or 0) then
                    entry.server_changed_at, dirty = state.changed_at, true
                end
            end
        end
        if dirty and not OfflineStore.saveManifest(manifest.dir, manifest) then
            return false, "Cannot save offline read states"
        end
    end
    if next(resolved) then
        local kept = {}
        for _, item in ipairs(queue) do
            if item.account ~= account_name or not resolved[item.key] then table.insert(kept, item) end
        end
        if not OfflineStore.savePending(kept) then
            return false, "Cannot save pending read states"
        end
    end
    if new_cursor and (not cursor or new_cursor > cursor) then
        OfflineStore.setReadSyncCursor(account_name, new_cursor)
    end
    return true, resolved, unverified
end

-- Feed pages are a second source of server read-state evidence, potentially
-- newer than the bounded delta. Use the same account-wide reconciliation
-- and queue persistence before choosing which downloaded copies to retain.
function OfflineSync.reconcileFeedStories(account_name, stories)
    local states = {}
    local utils = require("rssreader_menu_utils")
    for _, story in ipairs(stories) do
        local id = entryId(story)
        if id and type(story.changed_at) == "number"
                and (not states[id] or story.changed_at >= states[id].changed_at) then
            states[id] = { read = not utils.isUnread(story), changed_at = story.changed_at }
        end
    end
    return pullMiniflux(account_name, nil, false, nil, states)
end

function OfflineSync.pendingCount(account_name)
    local queue, err = OfflineStore.loadPending()
    return OfflineStore.countPending(queue, account_name), err
end

function OfflineSync.isAuto()
    return OfflineStore.getSyncMode() == OfflineStore.SYNC_AUTO
end

-- Upload pending local edits. Download-time pulls are separate so a
-- manual upload setting (or declining a confirmation) cannot skip them.
function OfflineSync.run(builder, opts)
    opts = opts or {}
    local result = opts.result or { sent = 0, failed = 0, pull_failed = {} }
    local function done()
        if opts.on_done then opts.on_done(result) end
    end
    if running or (OfflineDownload.isDownloading() and not opts.download) then
        result.pull_skipped = true
        return done()
    end

    local queue, err = OfflineStore.loadPending()
    if err then
        result.queue_failed = true
        UIManager:show(InfoMessage:new{ text = _("Could not load pending read states."), timeout = 3 })
        return done()
    end
    local _groups, order = groupByAccount(queue, opts.account)
    local plans = {}
    for _, name in ipairs(order) do
        local account = OfflineDownload.findAccount(builder, name)
        local client = account and OfflineDownload.getClient(builder, account)
        if client and not result.pull_failed[name] then
            local miniflux = account.type == "miniflux"
            plans[#plans + 1] = { client = client, name = name, miniflux = miniflux }
        end
    end
    if #plans == 0 then
        if not opts.quiet then
            UIManager:show(InfoMessage:new{ text = _("No read states to sync."), timeout = 2 })
        end
        return done()
    end

    local function go(approved_requests)
        if OfflineDownload.isDownloading() and not opts.download then
            running = false
            return done()
        end
        -- Re-read and estimate after any network or confirmation wait.
        local current, queue_err = OfflineStore.loadPending()
        local current_groups = groupByAccount(current, opts.account)
        if not queue_err and opts.confirm then
            local total_items, total_requests = 0, 0
            for _, plan in ipairs(plans) do
                local items = current_groups[plan.name] or {}
                total_items = total_items + #items
                total_requests = total_requests + estimateRequests(plan.client, items,
                    plan.miniflux and MINIFLUX_BATCH_SIZE or BATCH_SIZE) + (plan.miniflux and #items or 0)
            end
            if total_requests > math.max(CONFIRM_REQUESTS, approved_requests or 0) then
                running = true
                UIManager:show(ConfirmBox:new{
                    text = T(_("Send %1 read states from offline reading to the server now?\nThis takes about %2 requests."), total_items, total_requests),
                    ok_text = _("Sync"),
                    cancel_text = _("Later"),
                    ok_callback = function() go(total_requests) end,
                    cancel_callback = function() running = false; done() end,
                })
                return
            end
        end
        running = true
        local progress = InfoMessage:new{ text = _("Syncing read states…"), timeout = nil }
        UIManager:show(progress)
        UIManager:forceRePaint()
        local sent = {}
        if queue_err then result.queue_failed = true end
        for _, plan in ipairs(plans) do
            if result.queue_failed then break end
            local items = current_groups[plan.name] or {}
            local resolved = {}
            local prepare
            if plan.miniflux then
                prepare = function(batch)
                    if result.pull_failed[plan.name] then return nil end
                    local success, ok, keys, unverified = pcall(pullMiniflux, plan.name, plan.client, false, batch)
                    if not success or not ok then
                        result.pull_failed[plan.name] = true
                        logger.warn(LOG_TAG, "Read-state verification failed", plan.name, success and keys or ok)
                        return nil
                    end
                    local ready = {}
                    for _, item in ipairs(batch) do
                        if keys[item.key] then resolved[item] = true
                        elseif not unverified[item.key] then ready[#ready + 1] = item end
                    end
                    return ready
                end
            end
            if prepare then sendMinifluxAccount(plan.client, items, sent, prepare)
            else sendAccount(plan.client, items, sent) end
            for _, item in ipairs(items) do
                if sent[item] then result.sent = result.sent + 1
                elseif not resolved[item] then result.failed = result.failed + 1 end
            end
        end
        local sent_items = {}
        for item in pairs(sent) do sent_items[#sent_items + 1] = item end
        if #sent_items > 0 then
            local latest, load_err = OfflineStore.loadPending()
            if load_err or not OfflineStore.savePending(OfflineStore.removeSent(latest, sent_items)) then
                result.queue_failed = true
                result.failed = result.failed + result.sent
                result.sent = 0
            end
        end
        running = false
        UIManager:close(progress)

        local text = T(_("%1 read states synced."), result.sent)
        if result.failed > 0 then
            text = text .. "\n" .. T(_("%1 could not be synced; they will be tried again next time."), result.failed)
        end
        if result.queue_failed then text = text .. "\n" .. _("Could not load or save pending read states.") end
        if next(result.pull_failed) then text = text .. "\n" .. _("Could not fetch Miniflux read states.") end
        local failed = result.failed > 0 or result.queue_failed or next(result.pull_failed)
        if not opts.quiet or result.sent > 0 or failed then
            UIManager:show(InfoMessage:new{ text = text, timeout = failed and 4 or 2 })
        end
        done()
    end

    local function start()
        if running then return done() end
        go()
    end
    if opts.download then start() else NetworkMgr:runWhenOnline(start) end
end

-- The automatic run: nothing at all in manual mode or with an empty queue.
function OfflineSync.autoSync(builder, opts)
    opts = opts or {}
    if not OfflineSync.isAuto() or OfflineSync.pendingCount(opts.account) == 0 then
        if opts.on_done then
            opts.on_done({ sent = 0, failed = 0 })
        end
        return
    end
    OfflineSync.run(builder, {
        account = opts.account,
        confirm = true,
        quiet = true,
        on_done = opts.on_done,
    })
end

-- Pull the selected Miniflux accounts before a download. Other accounts
-- and backends do not need a delta request.
function OfflineSync.syncForDownload(builder, selection, on_done)
    local result = { sent = 0, failed = 0, pull_failed = {} }
    if running then
        result.pull_skipped = true
        return on_done(result)
    end
    local accounts = {}
    local function add(entry)
        if entry.account_type == "miniflux" and type(entry.account) == "string" then
            accounts[entry.account] = true
        end
    end
    for _, entry in ipairs(selection) do add(entry) end
    for name in pairs(accounts) do
        local account = OfflineDownload.findAccount(builder, name)
        local client = account and OfflineDownload.getClient(builder, account)
        if client then
            local success, ok, err = pcall(pullMiniflux, name, client, true)
            if not success or not ok then
                result.pull_failed[name] = true
                logger.warn(LOG_TAG, "Read-state pull failed", name, success and err or ok)
            end
        end
    end
    if OfflineSync.isAuto() then
        OfflineSync.run(builder, { download = true, confirm = true, quiet = true, result = result, on_done = on_done })
    else
        on_done(result)
    end
end

-- True when opening this account should wait for its read states first.
function OfflineSync.shouldSyncBeforeOpen(account_name)
    return OfflineSync.isAuto() and OfflineSync.pendingCount(account_name) > 0
end

return OfflineSync
