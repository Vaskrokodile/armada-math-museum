//! Cross-Platform Telemetry & Armada 4-Key RL Exporter (`anomalies.jsonl`, `rl_exports/math_world_rl.jsonl`).

const std = @import("std");

pub const WorldTraceRecord = struct {
    zone: u8 = 0,
    world: []const u8 = "",
    param: i64 = 0,
    witness_val: i64 = 0,
    reward: f64 = 0.0,
    is_anomaly: bool = false,
    tag_buf: [32]u8 = [_]u8{0} ** 32,
    tag_len: u8 = 0,

    pub fn setTag(self: *WorldTraceRecord, tag: []const u8) void {
        const n = @min(tag.len, self.tag_buf.len);
        @memcpy(self.tag_buf[0..n], tag[0..n]);
        self.tag_len = @intCast(n);
    }

    pub fn tagSlice(self: *const WorldTraceRecord) []const u8 {
        return self.tag_buf[0..self.tag_len];
    }
};

pub const TelemetryLogger = struct {
    alloc: std.mem.Allocator,
    root_dir: []u8,
    anomalies_path: []u8,
    rl_path: []u8,

    pub fn init(alloc: std.mem.Allocator, root_dir: []const u8) !TelemetryLogger {
        const rl_dir = try std.fs.path.join(alloc, &[_][]const u8{ root_dir, "rl_exports" });
        defer alloc.free(rl_dir);
        try std.fs.cwd().makePath(root_dir);
        try std.fs.cwd().makePath(rl_dir);

        return .{
            .alloc = alloc,
            .root_dir = try alloc.dupe(u8, root_dir),
            .anomalies_path = try std.fs.path.join(alloc, &[_][]const u8{ root_dir, "anomalies.jsonl" }),
            .rl_path = try std.fs.path.join(alloc, &[_][]const u8{ root_dir, "rl_exports", "math_world_rl.jsonl" }),
        };
    }

    pub fn deinit(self: *TelemetryLogger) void {
        self.alloc.free(self.root_dir);
        self.alloc.free(self.anomalies_path);
        self.alloc.free(self.rl_path);
    }

    pub fn writeTraces(self: *TelemetryLogger, traces: []const WorldTraceRecord) !void {
        if (traces.len == 0) return;

        const anom_file = try std.fs.cwd().createFile(self.anomalies_path, .{ .truncate = false, .read = true });
        defer anom_file.close();
        try anom_file.seekFromEnd(0);
        const aw = anom_file.writer();

        const rl_file = try std.fs.cwd().createFile(self.rl_path, .{ .truncate = false, .read = true });
        defer rl_file.close();
        try rl_file.seekFromEnd(0);
        const rw = rl_file.writer();

        var line_buf = std.ArrayList(u8).init(self.alloc);
        defer line_buf.deinit();

        for (traces) |tr| {
            if (tr.is_anomaly) {
                line_buf.clearRetainingCapacity();
                var jw = std.json.writeStream(line_buf.writer(), .{});
                try jw.beginObject();
                try jw.objectField("timestamp_ms");
                try jw.write(std.time.milliTimestamp());
                try jw.objectField("world");
                try jw.write(tr.world);
                try jw.objectField("tag");
                try jw.write(tr.tagSlice());
                try jw.objectField("param");
                try jw.write(tr.param);
                try jw.objectField("witness_val");
                try jw.write(tr.witness_val);
                try jw.objectField("reward");
                try jw.write(tr.reward);
                try jw.endObject();
                try aw.writeAll(line_buf.items);
                try aw.writeByte('\n');
            }

            // Armada 4-key RL format: {"zone", "prompt", "witness", "reward"}
            line_buf.clearRetainingCapacity();
            const prompt_str = try std.fmt.allocPrint(self.alloc, "<GOAL><TYPE={s}><PARAM={d}>", .{ tr.world, tr.param });
            defer self.alloc.free(prompt_str);
            const wit_str = try std.fmt.allocPrint(self.alloc, "<ANS>{d}</ANS>", .{tr.witness_val});
            defer self.alloc.free(wit_str);

            var rjw = std.json.writeStream(line_buf.writer(), .{});
            try rjw.beginObject();
            try rjw.objectField("zone");
            try rjw.write(tr.zone);
            try rjw.objectField("prompt");
            try rjw.write(prompt_str);
            try rjw.objectField("witness");
            try rjw.write(wit_str);
            try rjw.objectField("reward");
            try rjw.write(tr.reward);
            try rjw.endObject();
            try rw.writeAll(line_buf.items);
            try rw.writeByte('\n');
        }
    }
};

test "TelemetryLogger writes anomalies and 4-key RL JSONL" {
    const tmp_dir = "test_mw_tel_out";
    defer std.fs.cwd().deleteTree(tmp_dir) catch {};

    var tl = try TelemetryLogger.init(std.testing.allocator, tmp_dir);
    defer tl.deinit();

    var tr = WorldTraceRecord{
        .zone = 0,
        .world = "cunningham_world",
        .param = 2,
        .witness_val = 5,
        .reward = 1.0,
        .is_anomaly = true,
    };
    tr.setTag("CUNNINGHAM_LONG_CHAIN");
    try tl.writeTraces(&[_]WorldTraceRecord{tr});

    const rl_raw = try std.fs.cwd().readFileAlloc(std.testing.allocator, tl.rl_path, 4096);
    defer std.testing.allocator.free(rl_raw);
    try std.testing.expect(std.mem.indexOf(u8, rl_raw, "\"zone\":0") != null);
    try std.testing.expect(std.mem.indexOf(u8, rl_raw, "\"witness\"") != null);
}
