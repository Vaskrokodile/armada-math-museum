//! Number Theory Multi-Threaded Simulation & Exact Verifier World.
//!
//! Covers:
//!   - Prime constellations & Cunningham chains (1st and 2nd kind)
//!   - Diophantine residue & CRT / 4th-power / cubic sum-of-powers witnesses
//!   - OEIS polynomial prime-density & floor-mod recurrence cycle finder
//!
//! Designed for Zig 0.14.1 across 1..128 vCPUs with lock-free per-worker traces.

const std = @import("std");
const telemetry = @import("telemetry.zig");

pub const MAX_WORKERS: usize = 128;

pub const NtWorldKind = enum {
    cunningham_world,
    diophantine_residue_world,
    oeis_poly_floor_world,

    pub fn fromStr(s: []const u8) ?NtWorldKind {
        if (std.mem.eql(u8, s, "nt_cunningham") or std.mem.eql(u8, s, "cunningham_world")) return .cunningham_world;
        if (std.mem.eql(u8, s, "nt_diophantine") or std.mem.eql(u8, s, "diophantine_residue_world")) return .diophantine_residue_world;
        if (std.mem.eql(u8, s, "nt_oeis") or std.mem.eql(u8, s, "oeis_poly_floor_world")) return .oeis_poly_floor_world;
        return null;
    }
};

pub const NtConfig = struct {
    kind: NtWorldKind = .cunningham_world,
    lo: i64 = 3,
    hi: i64 = 5000,
    n_threads: usize = 0, // 0 => auto-detect up to MAX_WORKERS
    collect_traces: bool = true,
    poly_a: i64 = 1,
    poly_b: i64 = 1,
    poly_c: i64 = 41,
    modulus: u64 = 997,
};

pub const NtSummary = struct {
    kind: NtWorldKind,
    threads_used: usize,
    items_evaluated: usize,
    elapsed_ns: u64,
    hits: usize,
    anomalies: usize,
    best_param: i64,
    best_score: f64,
};

pub const NtRunResult = struct {
    summary: NtSummary,
    traces: []telemetry.WorldTraceRecord,
};

pub fn gcdU64(a_in: u64, b_in: u64) u64 {
    var a = a_in;
    var b = b_in;
    while (b != 0) {
        const t = a % b;
        a = b;
        b = t;
    }
    return a;
}

pub fn modMulU64(a: u64, b: u64, m: u64) u64 {
    return @intCast((@as(u128, a) * @as(u128, b)) % @as(u128, m));
}

pub fn modPowU64(base_in: u64, exp_in: u64, m: u64) u64 {
    if (m == 1) return 0;
    var res: u64 = 1;
    var base = base_in % m;
    var exp = exp_in;
    while (exp > 0) {
        if ((exp & 1) == 1) res = modMulU64(res, base, m);
        base = modMulU64(base, base, m);
        exp >>= 1;
    }
    return res;
}

/// Deterministic 12-base Miller-Rabin primality test (exact for all 64-bit unsigned ints).
pub fn isPrimeU64(n: u64) bool {
    if (n < 2) return false;
    const small = [_]u64{ 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 };
    for (small) |p| {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    if (n < 37 * 37) return true;

    var d = n - 1;
    var s: u6 = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        s += 1;
    }

    for (small) |a| {
        if (a >= n) break;
        var x = modPowU64(a, d, n);
        if (x == 1 or x == n - 1) continue;
        var comp = true;
        var r: u6 = 1;
        while (r < s) : (r += 1) {
            x = modMulU64(x, x, n);
            if (x == n - 1) {
                comp = false;
                break;
            }
        }
        if (comp) return false;
    }
    return true;
}

fn cunninghamChainLen(p0: u64, first_kind: bool) usize {
    if (!isPrimeU64(p0)) return 0;
    var len: usize = 1;
    var cur = p0;
    while (len < 32) {
        if (cur > (std.math.maxInt(u64) - 2) / 2) break;
        const nxt = if (first_kind) 2 * cur + 1 else 2 * cur - 1;
        if (!isPrimeU64(nxt)) break;
        len += 1;
        cur = nxt;
    }
    return len;
}

fn evalFloorModCycle(seed_val: u64, modulus: u64) struct { mu: usize, lam: usize } {
    if (modulus <= 1) return .{ .mu = 0, .lam = 1 };
    const step = struct {
        fn next(x: u64, m: u64) u64 {
            return (x *% 3 +% (x / 2) +% 1) % m;
        }
    }.next;
    var tort = step(seed_val % modulus, modulus);
    var hare = step(step(seed_val % modulus, modulus), modulus);
    var guard: usize = 0;
    while (tort != hare and guard < 8192) : (guard += 1) {
        tort = step(tort, modulus);
        hare = step(step(hare, modulus), modulus);
    }
    var mu: usize = 0;
    tort = seed_val % modulus;
    while (tort != hare and mu < 8192) : (mu += 1) {
        tort = step(tort, modulus);
        hare = step(hare, modulus);
    }
    var lam: usize = 1;
    hare = step(tort, modulus);
    while (tort != hare and lam < 8192) : (lam += 1) {
        hare = step(hare, modulus);
    }
    return .{ .mu = mu, .lam = lam };
}

const WorkerAcc = struct {
    evaluated: usize = 0,
    hits: usize = 0,
    anomalies: usize = 0,
    best_param: i64 = 0,
    best_score: f64 = -1.0,
};

const WorkerCtx = struct {
    cfg: NtConfig,
    total_items: usize,
    cursor: std.atomic.Value(usize),
    results: [MAX_WORKERS]WorkerAcc,
    trace_lists: [MAX_WORKERS]std.ArrayList(telemetry.WorldTraceRecord),
};

fn workerFn(ctx: *WorkerCtx, slot: usize) void {
    var acc = WorkerAcc{};
    var traces = &ctx.trace_lists[slot];
    const cfg = ctx.cfg;

    while (true) {
        const start = ctx.cursor.fetchAdd(32, .monotonic);
        if (start >= ctx.total_items) break;
        const end = @min(ctx.total_items, start + 32);

        var idx = start;
        while (idx < end) : (idx += 1) {
            const param: i64 = cfg.lo + @as(i64, @intCast(idx));
            acc.evaluated += 1;
            var score: f64 = 0.0;
            var hit = false;
            var anom = false;
            var tag: []const u8 = "";
            var witness_val: i64 = param;

            switch (cfg.kind) {
                .cunningham_world => {
                    if (param >= 2) {
                        const u: u64 = @intCast(param);
                        if (isPrimeU64(u)) {
                            const l1 = cunninghamChainLen(u, true);
                            const l2 = cunninghamChainLen(u, false);
                            const best_l = @max(l1, l2);
                            const has_twin = isPrimeU64(u + 2);
                            score = @as(f64, @floatFromInt(best_l)) + (if (has_twin) @as(f64, 0.5) else 0.0);
                            witness_val = @intCast(best_l);
                            if (best_l >= 3 or has_twin) hit = true;
                            if (best_l >= 5) {
                                anom = true;
                                tag = "CUNNINGHAM_LONG_CHAIN";
                            }
                        }
                    }
                },
                .diophantine_residue_world => {
                    // Search small x, y for x^4 + y^4 mod M or near-equality x^3 + y^3 - z^3 = param
                    const u_abs: u64 = @intCast(if (param < 0) -param else param);
                    const p4: u64 = modPowU64(u_abs + 1, 4, 16);
                    const q4: u64 = modPowU64(u_abs + 3, 4, 16);
                    const sum16 = (p4 + q4) % 16;
                    // Also check small cubic witness z^3 + param = x^3 + y^3
                    var found_cubic: i64 = -1;
                    var x: i64 = 1;
                    while (x <= 18 and found_cubic < 0) : (x += 1) {
                        var y: i64 = x;
                        while (y <= 18) : (y += 1) {
                            const rhs = x * x * x + y * y * y - param;
                            if (rhs > 0) {
                                const z: i64 = @intFromFloat(@round(std.math.cbrt(@as(f64, @floatFromInt(rhs)))));
                                if (z * z * z == rhs) {
                                    found_cubic = z;
                                    break;
                                }
                            }
                        }
                    }
                    if (found_cubic > 0) {
                        hit = true;
                        anom = true;
                        tag = "DIOPHANTINE_HIT";
                        score = 1.0 + 0.1 * @as(f64, @floatFromInt(@min(found_cubic, 20)));
                        witness_val = found_cubic;
                    } else if (sum16 == 2) {
                        hit = true;
                        score = 0.45;
                        witness_val = @intCast(sum16);
                    }
                },
                .oeis_poly_floor_world => {
                    const fval: i64 = cfg.poly_a * param * param + cfg.poly_b * param + cfg.poly_c;
                    const is_p = fval >= 2 and isPrimeU64(@intCast(fval));
                    const cyc = evalFloorModCycle(@intCast(if (param < 0) -param else param), cfg.modulus);
                    score = (if (is_p) @as(f64, 0.6) else 0.0) + @min(0.4, @as(f64, @floatFromInt(cyc.lam)) / 100.0);
                    witness_val = @intCast(cyc.lam);
                    if (is_p) hit = true;
                    if (cyc.lam >= 120 and is_p) {
                        anom = true;
                        tag = "OEIS_CYCLE_ANOMALY";
                    }
                },
            }

            if (hit) acc.hits += 1;
            if (anom) acc.anomalies += 1;
            if (score > acc.best_score) {
                acc.best_score = score;
                acc.best_param = param;
            }
            if (cfg.collect_traces and (hit or anom)) {
                var tr = telemetry.WorldTraceRecord{
                    .zone = 0,
                    .world = @tagName(cfg.kind),
                    .param = param,
                    .witness_val = witness_val,
                    .reward = @min(1.0, score / 5.0),
                    .is_anomaly = anom,
                };
                tr.setTag(tag);
                traces.append(tr) catch {};
            }
        }
    }

    ctx.results[slot] = acc;
}

pub fn runNtSimulation(alloc: std.mem.Allocator, cfg: NtConfig) !NtRunResult {
    var timer = try std.time.Timer.start();
    const cpu_cnt = std.Thread.getCpuCount() catch 4;
    const n_threads: usize = if (cfg.n_threads == 0) @min(MAX_WORKERS, cpu_cnt) else @min(MAX_WORKERS, cfg.n_threads);
    const total_items: usize = if (cfg.hi >= cfg.lo) @intCast(cfg.hi - cfg.lo + 1) else 0;

    var ctx = WorkerCtx{
        .cfg = cfg,
        .total_items = total_items,
        .cursor = std.atomic.Value(usize).init(0),
        .results = [_]WorkerAcc{.{}} ** MAX_WORKERS,
        .trace_lists = undefined,
    };
    for (0..MAX_WORKERS) |i| {
        ctx.trace_lists[i] = std.ArrayList(telemetry.WorldTraceRecord).init(alloc);
    }
    errdefer {
        for (0..MAX_WORKERS) |i| ctx.trace_lists[i].deinit();
    }

    if (n_threads <= 1 or total_items < 32) {
        workerFn(&ctx, 0);
    } else {
        var threads: [MAX_WORKERS - 1]std.Thread = undefined;
        var spawned: usize = 0;
        while (spawned < n_threads - 1) : (spawned += 1) {
            threads[spawned] = std.Thread.spawn(.{}, workerFn, .{ &ctx, spawned + 1 }) catch break;
        }
        workerFn(&ctx, 0);
        for (threads[0..spawned]) |th| th.join();
    }

    var sum = NtSummary{
        .kind = cfg.kind,
        .threads_used = n_threads,
        .items_evaluated = 0,
        .elapsed_ns = timer.read(),
        .hits = 0,
        .anomalies = 0,
        .best_param = cfg.lo,
        .best_score = -1.0,
    };
    var total_tr: usize = 0;
    for (0..n_threads) |slot| {
        const w = ctx.results[slot];
        sum.items_evaluated += w.evaluated;
        sum.hits += w.hits;
        sum.anomalies += w.anomalies;
        if (w.best_score > sum.best_score) {
            sum.best_score = w.best_score;
            sum.best_param = w.best_param;
        }
        total_tr += ctx.trace_lists[slot].items.len;
    }

    const flat = try alloc.alloc(telemetry.WorldTraceRecord, total_tr);
    var pos: usize = 0;
    for (0..MAX_WORKERS) |slot| {
        const items = ctx.trace_lists[slot].items;
        if (items.len > 0) {
            @memcpy(flat[pos .. pos + items.len], items);
            pos += items.len;
        }
        ctx.trace_lists[slot].deinit();
    }

    return .{ .summary = sum, .traces = flat };
}

test "Miller-Rabin & Cunningham & Diophantine NT world" {
    try std.testing.expect(isPrimeU64(2));
    try std.testing.expect(isPrimeU64(104729));
    try std.testing.expect(!isPrimeU64(561)); // Carmichael
    try std.testing.expect(cunninghamChainLen(2, true) >= 5); // 2,5,11,23,47

    const res = try runNtSimulation(std.testing.allocator, .{
        .kind = .cunningham_world,
        .lo = 2,
        .hi = 200,
        .n_threads = 2,
    });
    defer std.testing.allocator.free(res.traces);
    try std.testing.expect(res.summary.hits >= 5);
    try std.testing.expect(res.summary.anomalies >= 1);
}
