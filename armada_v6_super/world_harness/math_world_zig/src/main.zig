//! Multi-Core Math-World Zig 0.14.1 CLI & Verifier (`math_world_harness`).
//!
//! Cross-platform (Linux x86_64 & Windows x86_64).
//! Subcommands:
//!   sim --world <nt_cunningham|nt_diophantine|nt_oeis|comb_weighing|comb_turan|comb_ramsey|comb_sidon> ...
//!   verify --dsl <payload>
//!   board-init | board-add | board-frontier | board-ascii

const std = @import("std");
const nt_world = @import("nt_world.zig");
const comb_world = @import("comb_graph_world.zig");
const tree_board = @import("tree_board.zig");
const telemetry = @import("telemetry.zig");

fn argVal(args: []const []const u8, flag: []const u8) ?[]const u8 {
    for (args, 0..) |a, i| {
        if (std.mem.eql(u8, a, flag) and i + 1 < args.len) return args[i + 1];
    }
    return null;
}

fn parseI64(s: ?[]const u8, def: i64) i64 {
    if (s) |v| return std.fmt.parseInt(i64, v, 10) catch def;
    return def;
}

fn parseUsize(s: ?[]const u8, def: usize) usize {
    if (s) |v| return std.fmt.parseInt(usize, v, 10) catch def;
    return def;
}

fn parseF64(s: ?[]const u8, def: f64) f64 {
    if (s) |v| return std.fmt.parseFloat(f64, v) catch def;
    return def;
}

/// Deterministic verifier for Math-World DSL payloads (`P=...`, `LIST=...`, `K=...`).
pub fn verifyMathDsl(dsl: []const u8) struct { reward: f64, verified: bool, kind: []const u8 } {
    if (std.mem.indexOf(u8, dsl, "PRIME=") != null or std.mem.indexOf(u8, dsl, "CUNNINGHAM") != null) {
        var it = std.mem.tokenizeAny(u8, dsl, " ,;=<>/[]()\n\r\t");
        var primes: usize = 0;
        var nums: usize = 0;
        while (it.next()) |tok| {
            const val = std.fmt.parseInt(u64, tok, 10) catch continue;
            nums += 1;
            if (nt_world.isPrimeU64(val)) primes += 1;
        }
        if (nums > 0 and primes == nums) return .{ .reward = 1.0, .verified = true, .kind = "PRIME_CHAIN" };
        if (primes > 0) return .{ .reward = 0.5, .verified = false, .kind = "PRIME_PARTIAL" };
        return .{ .reward = 0.05, .verified = false, .kind = "PRIME_FAIL" };
    }

    if (std.mem.indexOf(u8, dsl, "SIDON") != null) {
        var vals: [32]i64 = undefined;
        var n: usize = 0;
        var it = std.mem.tokenizeAny(u8, dsl, " ,;=<>/[]()\n\r\t");
        while (it.next()) |tok| {
            const v = std.fmt.parseInt(i64, tok, 10) catch continue;
            if (n < 32 and v >= 0) {
                vals[n] = v;
                n += 1;
            }
        }
        if (n < 3) return .{ .reward = 0.1, .verified = false, .kind = "SIDON_SHORT" };
        var sums: [1024]i64 = undefined;
        var sn: usize = 0;
        var dup = false;
        for (0..n) |i| {
            for (i..n) |j| {
                const s = vals[i] + vals[j];
                for (sums[0..sn]) |prev| {
                    if (prev == s) {
                        dup = true;
                        break;
                    }
                }
                if (dup) break;
                if (sn < 1024) {
                    sums[sn] = s;
                    sn += 1;
                }
            }
            if (dup) break;
        }
        return .{
            .reward = if (!dup) 1.0 else 0.15,
            .verified = !dup,
            .kind = if (!dup) "SIDON_EXACT" else "SIDON_COLLISION",
        };
    }

    return .{ .reward = 0.2, .verified = false, .kind = "GENERIC_DSL" };
}

pub fn main() !void {
    var gpa = std.heap.GeneralPurposeAllocator(.{}){};
    defer _ = gpa.deinit();
    const alloc = gpa.allocator();

    const args = try std.process.argsAlloc(alloc);
    defer std.process.argsFree(alloc, args);

    const out = std.io.getStdOut().writer();
    if (args.len < 2) {
        try out.writeAll("usage: math_world_harness <sim|verify|board-init|board-add|board-frontier|board-ascii> [flags]\n");
        return;
    }

    const sub = args[1];
    const root_dir = argVal(args[2..], "--root") orelse "math_world_state";

    if (std.mem.eql(u8, sub, "sim")) {
        const world_name = argVal(args[2..], "--world") orelse "nt_cunningham";
        const n_threads = parseUsize(argVal(args[2..], "--threads"), 0);
        var tel = try telemetry.TelemetryLogger.init(alloc, root_dir);
        defer tel.deinit();

        if (nt_world.NtWorldKind.fromStr(world_name)) |ntk| {
            const res = try nt_world.runNtSimulation(alloc, .{
                .kind = ntk,
                .lo = parseI64(argVal(args[2..], "--lo"), 2),
                .hi = parseI64(argVal(args[2..], "--hi"), 5000),
                .n_threads = n_threads,
            });
            defer alloc.free(res.traces);
            try tel.writeTraces(res.traces);
            try std.json.stringify(res.summary, .{}, out);
            try out.writeByte('\n');
        } else if (comb_world.CombWorldKind.fromStr(world_name)) |ck| {
            const res = try comb_world.runCombSimulation(alloc, .{
                .kind = ck,
                .n = parseUsize(argVal(args[2..], "--n"), 8),
                .k_param = parseUsize(argVal(args[2..], "--k"), 4),
                .trials = parseUsize(argVal(args[2..], "--trials"), 32),
                .sa_steps = parseUsize(argVal(args[2..], "--steps"), 300),
                .n_threads = n_threads,
            });
            defer alloc.free(res.traces);
            try tel.writeTraces(res.traces);
            try std.json.stringify(res.summary, .{}, out);
            try out.writeByte('\n');
        } else {
            return error.UnknownWorld;
        }
    } else if (std.mem.eql(u8, sub, "verify")) {
        const dsl = argVal(args[2..], "--dsl") orelse "";
        const v = verifyMathDsl(dsl);
        try std.json.stringify(v, .{}, out);
        try out.writeByte('\n');
    } else if (std.mem.startsWith(u8, sub, "board-")) {
        const bpath = try std.fs.path.join(alloc, &[_][]const u8{ root_dir, "tree_blackboard.jsonl" });
        defer alloc.free(bpath);
        var tb = try tree_board.TreeBoard.init(alloc, bpath);
        defer tb.deinit();

        if (std.mem.eql(u8, sub, "board-init")) {
            const goal = argVal(args[2..], "--goal") orelse "<GOAL><TYPE=MATH_WORLD_ROOT>";
            const n = try tb.boardInit(goal);
            try std.json.stringify(n, .{}, out);
            try out.writeByte('\n');
        } else if (std.mem.eql(u8, sub, "board-add")) {
            const pid: u32 = @intCast(parseUsize(argVal(args[2..], "--parent"), 0));
            const author = argVal(args[2..], "--author") orelse "ArmadaV6";
            const scope = argVal(args[2..], "--scope") orelse "GENERAL";
            const dsl = argVal(args[2..], "--dsl") orelse "";
            const score = parseF64(argVal(args[2..], "--score"), 0.5);
            const n = try tb.boardAdd(pid, author, .observation, scope, dsl, score, null);
            try std.json.stringify(n, .{}, out);
            try out.writeByte('\n');
        } else if (std.mem.eql(u8, sub, "board-frontier")) {
            const topk = parseUsize(argVal(args[2..], "--k"), 10);
            const fr = try tb.boardFrontier(alloc, topk);
            defer alloc.free(fr);
            try std.json.stringify(fr, .{}, out);
            try out.writeByte('\n');
        } else if (std.mem.eql(u8, sub, "board-ascii")) {
            const txt = try tb.renderTreeAscii(alloc);
            defer alloc.free(txt);
            try out.writeAll(txt);
        }
    } else {
        return error.UnknownSubcommand;
    }
}

test "verifyMathDsl prime chain and Sidon checks" {
    const p = verifyMathDsl("<ACT>CUNNINGHAM PRIME=2,5,11,23,47</ACT>");
    try std.testing.expect(p.verified);
    try std.testing.expect(p.reward > 0.99);

    const s = verifyMathDsl("<ACT>SIDON 0,1,4,6</ACT>");
    try std.testing.expect(s.verified);
    const sb = verifyMathDsl("<ACT>SIDON 0,1,2,3</ACT>");
    try std.testing.expect(!sb.verified);
}
