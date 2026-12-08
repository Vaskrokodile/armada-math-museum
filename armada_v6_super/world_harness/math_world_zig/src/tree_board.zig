//! Tree-Structured Shared Blackboard for Multi-Model Armada V6 Discovery.
//!
//! Cross-platform (Linux x86_64 & Windows) append-only JSONL (`tree_blackboard.jsonl`).

const std = @import("std");

pub const NodeType = enum {
    root,
    hypothesis,
    simulation,
    observation,
    invariant,
    lemma,
    counterexample,
    lean_proof,
    dead_end,
    synthesis,

    pub fn fromStr(s: []const u8) ?NodeType {
        inline for (@typeInfo(NodeType).@"enum".fields) |f| {
            if (std.mem.eql(u8, s, f.name)) return @enumFromInt(f.value);
        }
        return null;
    }

    pub fn badge(self: NodeType) []const u8 {
        return switch (self) {
            .root => "ROOT",
            .hypothesis => "HYP",
            .simulation => "SIM",
            .observation => "OBS",
            .invariant => "INV",
            .lemma => "LEM",
            .counterexample => "CEX",
            .lean_proof => "LEAN",
            .dead_end => "DEAD",
            .synthesis => "SYN",
        };
    }
};

pub const NodeStatus = enum {
    open,
    verified,
    pruned,
    promoted,

    pub fn fromStr(s: []const u8) ?NodeStatus {
        inline for (@typeInfo(NodeStatus).@"enum".fields) |f| {
            if (std.mem.eql(u8, s, f.name)) return @enumFromInt(f.value);
        }
        return null;
    }
};

pub const TreeNode = struct {
    id: u32,
    parent_id: u32,
    depth: u16,
    author: []const u8,
    node_type: NodeType,
    status: NodeStatus,
    score: f64,
    timestamp_ms: i64,
    scope: []const u8,
    dsl_payload: []const u8,
    evidence_hash: []const u8,
    prune_reason: []const u8,
};

pub const TreeBoard = struct {
    alloc: std.mem.Allocator,
    jsonl_path: []const u8,
    nodes: std.ArrayList(TreeNode),
    arena: std.heap.ArenaAllocator,
    append_file: ?std.fs.File,

    pub fn init(alloc: std.mem.Allocator, jsonl_path: []const u8) !TreeBoard {
        var tb = TreeBoard{
            .alloc = alloc,
            .jsonl_path = try alloc.dupe(u8, jsonl_path),
            .nodes = std.ArrayList(TreeNode).init(alloc),
            .arena = std.heap.ArenaAllocator.init(alloc),
            .append_file = null,
        };
        try tb.loadFromDisk();
        return tb;
    }

    pub fn deinit(self: *TreeBoard) void {
        if (self.append_file) |f| f.close();
        self.nodes.deinit();
        self.arena.deinit();
        self.alloc.free(self.jsonl_path);
    }

    pub fn sha256Hex(self: *TreeBoard, data: []const u8) ![]const u8 {
        var digest: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(data, &digest, .{});
        const hex = std.fmt.bytesToHex(digest, .lower);
        return try self.arena.allocator().dupe(u8, &hex);
    }

    fn appendJsonlLine(self: *TreeBoard, line: []const u8) !void {
        if (self.append_file == null) {
            if (std.fs.path.dirname(self.jsonl_path)) |dir| {
                std.fs.cwd().makePath(dir) catch {};
            }
            const f = try std.fs.cwd().createFile(self.jsonl_path, .{ .truncate = false, .read = true });
            try f.seekFromEnd(0);
            self.append_file = f;
        }
        const w = self.append_file.?.writer();
        try w.writeAll(line);
        try w.writeByte('\n');
    }

    fn loadFromDisk(self: *TreeBoard) !void {
        const file = std.fs.cwd().openFile(self.jsonl_path, .{}) catch |err| {
            if (err == error.FileNotFound) return;
            return err;
        };
        defer file.close();
        const raw = try file.readToEndAlloc(self.alloc, 32 * 1024 * 1024);
        defer self.alloc.free(raw);

        const aa = self.arena.allocator();
        var it = std.mem.tokenizeScalar(u8, raw, '\n');
        while (it.next()) |line_raw| {
            const line = std.mem.trim(u8, line_raw, " \r\t");
            if (line.len == 0) continue;

            const OpProbe = struct {
                op: []const u8 = "node",
                id: u32 = 0,
                parent_id: u32 = 0,
                depth: u16 = 0,
                author: []const u8 = "",
                node_type: []const u8 = "observation",
                status: []const u8 = "open",
                score: f64 = 0.0,
                timestamp_ms: i64 = 0,
                scope: []const u8 = "",
                dsl_payload: []const u8 = "",
                evidence_hash: []const u8 = "",
                prune_reason: []const u8 = "",
            };
            const parsed = std.json.parseFromSlice(OpProbe, self.alloc, line, .{ .ignore_unknown_fields = true }) catch continue;
            defer parsed.deinit();
            const rec = parsed.value;

            if (std.mem.eql(u8, rec.op, "node")) {
                const nt = NodeType.fromStr(rec.node_type) orelse .observation;
                const st = NodeStatus.fromStr(rec.status) orelse .open;
                try self.nodes.append(.{
                    .id = rec.id,
                    .parent_id = rec.parent_id,
                    .depth = rec.depth,
                    .author = try aa.dupe(u8, rec.author),
                    .node_type = nt,
                    .status = st,
                    .score = rec.score,
                    .timestamp_ms = rec.timestamp_ms,
                    .scope = try aa.dupe(u8, rec.scope),
                    .dsl_payload = try aa.dupe(u8, rec.dsl_payload),
                    .evidence_hash = try aa.dupe(u8, rec.evidence_hash),
                    .prune_reason = try aa.dupe(u8, rec.prune_reason),
                });
            } else if (std.mem.eql(u8, rec.op, "status")) {
                if (rec.id < self.nodes.items.len) {
                    const st = NodeStatus.fromStr(rec.status) orelse self.nodes.items[rec.id].status;
                    self.nodes.items[rec.id].status = st;
                    if (rec.score > 0.0 or st == .pruned) self.nodes.items[rec.id].score = rec.score;
                    if (rec.evidence_hash.len > 0) self.nodes.items[rec.id].evidence_hash = try aa.dupe(u8, rec.evidence_hash);
                    if (rec.prune_reason.len > 0) self.nodes.items[rec.id].prune_reason = try aa.dupe(u8, rec.prune_reason);
                }
            }
        }
    }

    pub fn boardInit(self: *TreeBoard, root_goal: []const u8) !TreeNode {
        if (self.nodes.items.len > 0) return self.nodes.items[0];
        const aa = self.arena.allocator();
        const ev = try self.sha256Hex(root_goal);
        const node = TreeNode{
            .id = 0,
            .parent_id = 0,
            .depth = 0,
            .author = try aa.dupe(u8, "coordinator"),
            .node_type = .root,
            .status = .open,
            .score = 1.0,
            .timestamp_ms = std.time.milliTimestamp(),
            .scope = try aa.dupe(u8, "MATH_WORLD_GLOBAL"),
            .dsl_payload = try aa.dupe(u8, root_goal),
            .evidence_hash = ev,
            .prune_reason = try aa.dupe(u8, ""),
        };
        try self.nodes.append(node);
        try self.persistNodeLine(node);
        return node;
    }

    fn persistNodeLine(self: *TreeBoard, node: TreeNode) !void {
        var buf = std.ArrayList(u8).init(self.alloc);
        defer buf.deinit();
        var jw = std.json.writeStream(buf.writer(), .{});
        try jw.beginObject();
        try jw.objectField("op");
        try jw.write("node");
        try jw.objectField("id");
        try jw.write(node.id);
        try jw.objectField("parent_id");
        try jw.write(node.parent_id);
        try jw.objectField("depth");
        try jw.write(node.depth);
        try jw.objectField("author");
        try jw.write(node.author);
        try jw.objectField("node_type");
        try jw.write(@tagName(node.node_type));
        try jw.objectField("status");
        try jw.write(@tagName(node.status));
        try jw.objectField("score");
        try jw.write(node.score);
        try jw.objectField("timestamp_ms");
        try jw.write(node.timestamp_ms);
        try jw.objectField("scope");
        try jw.write(node.scope);
        try jw.objectField("dsl_payload");
        try jw.write(node.dsl_payload);
        try jw.objectField("evidence_hash");
        try jw.write(node.evidence_hash);
        try jw.objectField("prune_reason");
        try jw.write(node.prune_reason);
        try jw.endObject();
        try self.appendJsonlLine(buf.items);
    }

    fn persistStatusLine(self: *TreeBoard, node: TreeNode) !void {
        var buf = std.ArrayList(u8).init(self.alloc);
        defer buf.deinit();
        var jw = std.json.writeStream(buf.writer(), .{});
        try jw.beginObject();
        try jw.objectField("op");
        try jw.write("status");
        try jw.objectField("id");
        try jw.write(node.id);
        try jw.objectField("status");
        try jw.write(@tagName(node.status));
        try jw.objectField("score");
        try jw.write(node.score);
        try jw.objectField("timestamp_ms");
        try jw.write(std.time.milliTimestamp());
        try jw.objectField("evidence_hash");
        try jw.write(node.evidence_hash);
        try jw.objectField("prune_reason");
        try jw.write(node.prune_reason);
        try jw.endObject();
        try self.appendJsonlLine(buf.items);
    }

    fn isAncestryPruned(self: *const TreeBoard, node_id: u32) bool {
        var cur = node_id;
        var guard: usize = 0;
        while (cur < self.nodes.items.len and guard < 1024) : (guard += 1) {
            const n = self.nodes.items[cur];
            if (n.status == .pruned) return true;
            if (cur == 0 or n.parent_id == cur) break;
            cur = n.parent_id;
        }
        return false;
    }

    pub fn boardAdd(
        self: *TreeBoard,
        parent_id: u32,
        author: []const u8,
        node_type: NodeType,
        scope: []const u8,
        dsl_payload: []const u8,
        score: f64,
        evidence_hash_opt: ?[]const u8,
    ) !TreeNode {
        if (self.nodes.items.len == 0) {
            _ = try self.boardInit("<GOAL><TYPE=MATH_WORLD_ROOT>");
        }
        if (parent_id >= self.nodes.items.len) return error.ParentNotFound;
        if (self.isAncestryPruned(parent_id)) return error.ParentPruned;

        const aa = self.arena.allocator();
        const new_id: u32 = @intCast(self.nodes.items.len);
        const depth: u16 = self.nodes.items[parent_id].depth + 1;
        const ev = if (evidence_hash_opt) |eh|
            try aa.dupe(u8, eh)
        else
            try self.sha256Hex(dsl_payload);

        const node = TreeNode{
            .id = new_id,
            .parent_id = parent_id,
            .depth = depth,
            .author = try aa.dupe(u8, author),
            .node_type = node_type,
            .status = if (node_type == .dead_end) .pruned else .open,
            .score = score,
            .timestamp_ms = std.time.milliTimestamp(),
            .scope = try aa.dupe(u8, scope),
            .dsl_payload = try aa.dupe(u8, dsl_payload),
            .evidence_hash = ev,
            .prune_reason = try aa.dupe(u8, ""),
        };
        try self.nodes.append(node);
        try self.persistNodeLine(node);
        return node;
    }

    pub fn boardPrune(self: *TreeBoard, node_id: u32, reason: []const u8) !TreeNode {
        if (node_id == 0 or node_id >= self.nodes.items.len) return error.NodeNotFound;
        const aa = self.arena.allocator();
        self.nodes.items[node_id].status = .pruned;
        self.nodes.items[node_id].prune_reason = try aa.dupe(u8, reason);
        try self.persistStatusLine(self.nodes.items[node_id]);
        return self.nodes.items[node_id];
    }

    pub fn boardPromote(self: *TreeBoard, node_id: u32, new_status: NodeStatus, score: f64) !TreeNode {
        if (node_id >= self.nodes.items.len) return error.NodeNotFound;
        self.nodes.items[node_id].status = new_status;
        self.nodes.items[node_id].score = score;
        try self.persistStatusLine(self.nodes.items[node_id]);
        return self.nodes.items[node_id];
    }

    pub fn boardFrontier(self: *const TreeBoard, alloc: std.mem.Allocator, top_k: usize) ![]TreeNode {
        var list = std.ArrayList(TreeNode).init(alloc);
        errdefer list.deinit();
        for (self.nodes.items) |n| {
            if (n.status != .pruned and !self.isAncestryPruned(n.id)) {
                try list.append(n);
            }
        }
        std.mem.sort(TreeNode, list.items, {}, struct {
            fn less(_: void, a: TreeNode, b: TreeNode) bool {
                return a.score > b.score;
            }
        }.less);
        if (list.items.len > top_k) list.shrinkRetainingCapacity(top_k);
        return try list.toOwnedSlice();
    }

    fn renderSubtreeRec(
        self: *const TreeBoard,
        node_id: u32,
        prefix: []const u8,
        is_last: bool,
        is_root: bool,
        out: *std.ArrayList(u8),
        alloc: std.mem.Allocator,
    ) !void {
        const n = self.nodes.items[node_id];
        const w = out.writer();
        if (!is_root) {
            try w.writeAll(prefix);
            try w.writeAll(if (is_last) "`-- " else "|-- ");
        }
        const status_tag: []const u8 = switch (n.status) {
            .open => "OPEN",
            .verified => "VERIFIED",
            .pruned => "PRUNED",
            .promoted => "PROMOTED",
        };
        const pay_slice = if (n.dsl_payload.len > 68) n.dsl_payload[0..68] else n.dsl_payload;
        try std.fmt.format(w, "[#{d} {s}|{s} {s} score={d:.2}] {s} :: {s}\n", .{
            n.id, n.node_type.badge(), status_tag, n.author, n.score, n.scope, pay_slice,
        });

        var children = std.ArrayList(u32).init(alloc);
        defer children.deinit();
        for (self.nodes.items) |cand| {
            if (cand.id != 0 and cand.parent_id == node_id) try children.append(cand.id);
        }
        const next_prefix = if (is_root)
            try alloc.dupe(u8, "")
        else
            try std.fmt.allocPrint(alloc, "{s}{s}", .{ prefix, if (is_last) "    " else "|   " });
        defer alloc.free(next_prefix);

        for (children.items, 0..) |cid, idx| {
            try self.renderSubtreeRec(cid, next_prefix, idx + 1 == children.items.len, false, out, alloc);
        }
    }

    pub fn renderTreeAscii(self: *const TreeBoard, alloc: std.mem.Allocator) ![]u8 {
        var out = std.ArrayList(u8).init(alloc);
        errdefer out.deinit();
        if (self.nodes.items.len == 0) {
            try out.appendSlice("(empty blackboard)\n");
            return try out.toOwnedSlice();
        }
        try self.renderSubtreeRec(0, "", true, true, &out, alloc);
        return try out.toOwnedSlice();
    }
};

test "TreeBoard cross-platform add/prune/promote" {
    const tmp = "test_mw_tree_board.jsonl";
    std.fs.cwd().deleteFile(tmp) catch {};
    defer std.fs.cwd().deleteFile(tmp) catch {};

    var tb = try TreeBoard.init(std.testing.allocator, tmp);
    defer tb.deinit();
    _ = try tb.boardInit("<GOAL><TYPE=MATH>");
    const n1 = try tb.boardAdd(0, "Model-0", .hypothesis, "NT", "<HYP>chain>=5</HYP>", 0.85, null);
    _ = try tb.boardPromote(n1.id, .verified, 0.95);
    const frontier = try tb.boardFrontier(std.testing.allocator, 4);
    defer std.testing.allocator.free(frontier);
    try std.testing.expectEqual(@as(usize, 2), frontier.len);
}
