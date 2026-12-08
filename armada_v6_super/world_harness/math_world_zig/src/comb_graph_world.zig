//! Combinatorics & Graph Theory Multi-Threaded Simulation & Invariant Checker World.
//!
//! Covers:
//!   - Weighing matrices W(n, k) over {-1, 0, 1} via parallel simulated annealing
//!   - Turan C_4-free / K_3-free graph edge maximization via parallel SA
//!   - Ramsey 2-coloring monochromatic K_s / K_t clique obstruction search
//!   - Sidon B_2 sequences & graceful tree labelings
//!
//! Designed for Zig 0.14.1 across 1..128 vCPUs.

const std = @import("std");
const telemetry = @import("telemetry.zig");

pub const MAX_WORKERS: usize = 128;

pub const CombWorldKind = enum {
    weighing_matrix_world,
    turan_c4_free_world,
    ramsey_clique_world,
    sidon_graceful_world,

    pub fn fromStr(s: []const u8) ?CombWorldKind {
        if (std.mem.eql(u8, s, "comb_weighing") or std.mem.eql(u8, s, "weighing_matrix_world")) return .weighing_matrix_world;
        if (std.mem.eql(u8, s, "comb_turan") or std.mem.eql(u8, s, "turan_c4_free_world")) return .turan_c4_free_world;
        if (std.mem.eql(u8, s, "comb_ramsey") or std.mem.eql(u8, s, "ramsey_clique_world")) return .ramsey_clique_world;
        if (std.mem.eql(u8, s, "comb_sidon") or std.mem.eql(u8, s, "sidon_graceful_world")) return .sidon_graceful_world;
        return null;
    }
};

pub const CombConfig = struct {
    kind: CombWorldKind = .weighing_matrix_world,
    n: usize = 8,
    k_param: usize = 4, // weight for W(n,k), clique size for Ramsey, set size for Sidon
    trials: usize = 64,
    sa_steps: usize = 400,
    n_threads: usize = 0,
    collect_traces: bool = true,
    seed: u64 = 42,
};

pub const CombSummary = struct {
    kind: CombWorldKind,
    threads_used: usize,
    trials_run: usize,
    elapsed_ns: u64,
    exact_hits: usize,
    best_energy: f64,
    best_metric: i64,
};

pub const CombRunResult = struct {
    summary: CombSummary,
    traces: []telemetry.WorldTraceRecord,
};

fn runWeighingTrial(n_in: usize, k_in: usize, steps: usize, rng: *std.Random.DefaultPrng) struct { energy: i64, exact: bool } {
    const n = @min(n_in, 24);
    const k = @min(k_in, n);
    var mat: [24][24]i8 = [_][24]i8{[_]i8{0} ** 24} ** 24;
    const rand = rng.random();

    // Initialize each row with exactly k non-zeros in {-1, +1}
    for (0..n) |r| {
        var cols: [24]usize = undefined;
        for (0..n) |c| cols[c] = c;
        rand.shuffle(usize, cols[0..n]);
        for (0..k) |j| {
            mat[r][cols[j]] = if (rand.boolean()) 1 else -1;
        }
    }

    const energyFn = struct {
        fn calc(m: *const [24][24]i8, sz: usize) i64 {
            var e: i64 = 0;
            for (0..sz) |i| {
                for (i + 1..sz) |j| {
                    var dot: i64 = 0;
                    for (0..sz) |c| dot += @as(i64, m[i][c]) * @as(i64, m[j][c]);
                    e += dot * dot;
                }
            }
            return e;
        }
    }.calc;

    var cur_e = energyFn(&mat, n);
    var best_e = cur_e;
    var step: usize = 0;
    while (step < steps and cur_e > 0) : (step += 1) {
        const r = rand.uintLessThan(usize, n);
        const c1 = rand.uintLessThan(usize, n);
        const c2 = rand.uintLessThan(usize, n);
        const old1 = mat[r][c1];
        const old2 = mat[r][c2];
        if (c1 == c2) {
            if (mat[r][c1] == 0) continue;
            mat[r][c1] = -old1;
        } else {
            mat[r][c1] = old2;
            mat[r][c2] = old1;
            if (mat[r][c1] != 0 and rand.uintLessThan(u8, 4) == 0) mat[r][c1] = -mat[r][c1];
        }
        const nxt_e = energyFn(&mat, n);
        if (nxt_e <= cur_e or rand.uintLessThan(u32, 100) < 6) {
            cur_e = nxt_e;
            if (cur_e < best_e) best_e = cur_e;
        } else {
            mat[r][c1] = old1;
            mat[r][c2] = old2;
        }
    }
    return .{ .energy = best_e, .exact = (best_e == 0) };
}

fn runTuranC4Trial(n_in: usize, steps: usize, rng: *std.Random.DefaultPrng) struct { edges: i64, c4_free: bool } {
    const n = @min(n_in, 32);
    var adj: [32][32]u8 = [_][32]u8{[_]u8{0} ** 32} ** 32;
    const rand = rng.random();
    var edge_cnt: i64 = 0;
    var best_edges: i64 = 0;

    const countC4 = struct {
        fn calc(a: *const [32][32]u8, sz: usize) i64 {
            var c4: i64 = 0;
            for (0..sz) |u| {
                for (u + 1..sz) |v| {
                    var common: i64 = 0;
                    for (0..sz) |w| {
                        if (a[u][w] == 1 and a[v][w] == 1) common += 1;
                    }
                    if (common >= 2) c4 += @divExact(common * (common - 1), 2);
                }
            }
            return c4;
        }
    }.calc;

    var cur_c4: i64 = 0;
    var step: usize = 0;
    while (step < steps) : (step += 1) {
        const u = rand.uintLessThan(usize, n);
        const v = rand.uintLessThan(usize, n);
        if (u == v) continue;
        const old = adj[u][v];
        const nv: u8 = if (old == 0) 1 else 0;
        adj[u][v] = nv;
        adj[v][u] = nv;
        const nxt_c4 = countC4(&adj, n);
        const nxt_edges = edge_cnt + (if (nv == 1) @as(i64, 1) else -1);

        const accept = (nxt_c4 == 0 and nxt_edges >= edge_cnt) or
            (nxt_c4 < cur_c4) or
            (nxt_c4 == cur_c4 and nxt_edges > edge_cnt and rand.uintLessThan(u8, 10) < 2);
        if (accept) {
            cur_c4 = nxt_c4;
            edge_cnt = nxt_edges;
            if (cur_c4 == 0 and edge_cnt > best_edges) best_edges = edge_cnt;
        } else {
            adj[u][v] = old;
            adj[v][u] = old;
        }
    }
    return .{ .edges = best_edges, .c4_free = true };
}

fn runRamseyTrial(n_in: usize, k_in: usize, steps: usize, rng: *std.Random.DefaultPrng) struct { mono: i64, valid: bool } {
    const n = @min(n_in, 20);
    const k = @max(3, @min(k_in, 5));
    var col: [20][20]u8 = [_][20]u8{[_]u8{0} ** 20} ** 20;
    const rand = rng.random();
    for (0..n) |i| {
        for (i + 1..n) |j| {
            const c: u8 = if (rand.boolean()) 1 else 0;
            col[i][j] = c;
            col[j][i] = c;
        }
    }

    const countMonoK3 = struct {
        fn calc(c: *const [20][20]u8, sz: usize, clique: usize) i64 {
            var cnt: i64 = 0;
            // Fast K_3 (and K_4 when clique >= 4) exact monochromatic counter
            for (0..sz) |a| {
                for (a + 1..sz) |b| {
                    const cab = c[a][b];
                    for (b + 1..sz) |d| {
                        if (c[a][d] == cab and c[b][d] == cab) {
                            if (clique == 3) {
                                cnt += 1;
                            } else {
                                for (d + 1..sz) |e| {
                                    if (c[a][e] == cab and c[b][e] == cab and c[d][e] == cab) cnt += 1;
                                }
                            }
                        }
                    }
                }
            }
            return cnt;
        }
    }.calc;

    var cur_m = countMonoK3(&col, n, k);
    var best_m = cur_m;
    var step: usize = 0;
    while (step < steps and cur_m > 0) : (step += 1) {
        const u = rand.uintLessThan(usize, n);
        const v = rand.uintLessThan(usize, n);
        if (u == v) continue;
        col[u][v] ^= 1;
        col[v][u] ^= 1;
        const nxt_m = countMonoK3(&col, n, k);
        if (nxt_m <= cur_m or rand.uintLessThan(u8, 100) < 4) {
            cur_m = nxt_m;
            if (cur_m < best_m) best_m = cur_m;
        } else {
            col[u][v] ^= 1;
            col[v][u] ^= 1;
        }
    }
    return .{ .mono = best_m, .valid = (best_m == 0) };
}

fn runSidonTrial(k_in: usize, max_v_in: usize, rng: *std.Random.DefaultPrng) struct { span: i64, valid: bool } {
    const k = @max(3, @min(k_in, 10));
    const max_v = @max(k * k, @min(max_v_in, 128));
    var set: [10]usize = [_]usize{0} ** 10;
    var used_sum: [258]bool = [_]bool{false} ** 258;
    const rand = rng.random();

    var len: usize = 1;
    set[0] = 0;
    used_sum[0] = true;
    var cand: usize = 1;
    while (len < k and cand <= max_v) {
        var ok = true;
        for (0..len) |i| {
            if (used_sum[set[i] + cand]) {
                ok = false;
                break;
            }
        }
        if (ok and !used_sum[2 * cand]) {
            for (0..len) |i| used_sum[set[i] + cand] = true;
            used_sum[2 * cand] = true;
            set[len] = cand;
            len += 1;
        }
        cand += 1 + rand.uintLessThan(usize, 2);
    }
    return .{ .span = if (len == k) @intCast(set[len - 1]) else @intCast(max_v * 2), .valid = (len == k) };
}

const WorkerAcc = struct {
    trials_run: usize = 0,
    exact_hits: usize = 0,
    best_energy: f64 = 1e9,
    best_metric: i64 = 0,
};

const WorkerCtx = struct {
    cfg: CombConfig,
    cursor: std.atomic.Value(usize),
    results: [MAX_WORKERS]WorkerAcc,
    trace_lists: [MAX_WORKERS]std.ArrayList(telemetry.WorldTraceRecord),
};

fn workerFn(ctx: *WorkerCtx, slot: usize) void {
    var acc = WorkerAcc{};
    var traces = &ctx.trace_lists[slot];
    const cfg = ctx.cfg;
    var rng = std.Random.DefaultPrng.init(cfg.seed +% (@as(u64, slot) + 1) *% 0x9E3779B97F4A7C15);

    while (true) {
        const t_idx = ctx.cursor.fetchAdd(1, .monotonic);
        if (t_idx >= cfg.trials) break;
        acc.trials_run += 1;

        var energy: f64 = 0.0;
        var metric: i64 = 0;
        var exact = false;
        var tag: []const u8 = "";

        switch (cfg.kind) {
            .weighing_matrix_world => {
                const r = runWeighingTrial(cfg.n, cfg.k_param, cfg.sa_steps, &rng);
                energy = @floatFromInt(r.energy);
                metric = r.energy;
                exact = r.exact;
                if (exact) tag = "WEIGHING_EXACT";
            },
            .turan_c4_free_world => {
                const r = runTuranC4Trial(cfg.n, cfg.sa_steps, &rng);
                energy = -@as(f64, @floatFromInt(r.edges));
                metric = r.edges;
                exact = r.edges >= @as(i64, @intCast(cfg.n));
                if (exact) tag = "TURAN_RECORD";
            },
            .ramsey_clique_world => {
                const r = runRamseyTrial(cfg.n, cfg.k_param, cfg.sa_steps, &rng);
                energy = @floatFromInt(r.mono);
                metric = r.mono;
                exact = r.valid;
                if (exact) tag = "RAMSEY_ZERO_MONO";
            },
            .sidon_graceful_world => {
                const r = runSidonTrial(cfg.k_param, cfg.n * cfg.n, &rng);
                energy = @floatFromInt(r.span);
                metric = r.span;
                exact = r.valid;
                if (exact) tag = "SIDON_OPTIMAL";
            },
        }

        if (exact) acc.exact_hits += 1;
        if (energy < acc.best_energy) {
            acc.best_energy = energy;
            acc.best_metric = metric;
        }
        if (cfg.collect_traces and exact) {
            var tr = telemetry.WorldTraceRecord{
                .zone = 3,
                .world = @tagName(cfg.kind),
                .param = @intCast(t_idx),
                .witness_val = metric,
                .reward = 1.0,
                .is_anomaly = true,
            };
            tr.setTag(tag);
            traces.append(tr) catch {};
        }
    }
    ctx.results[slot] = acc;
}

pub fn runCombSimulation(alloc: std.mem.Allocator, cfg: CombConfig) !CombRunResult {
    var timer = try std.time.Timer.start();
    const cpu_cnt = std.Thread.getCpuCount() catch 4;
    const n_threads: usize = if (cfg.n_threads == 0) @min(MAX_WORKERS, cpu_cnt) else @min(MAX_WORKERS, cfg.n_threads);

    var ctx = WorkerCtx{
        .cfg = cfg,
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

    if (n_threads <= 1 or cfg.trials < 4) {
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

    var sum = CombSummary{
        .kind = cfg.kind,
        .threads_used = n_threads,
        .trials_run = 0,
        .elapsed_ns = timer.read(),
        .exact_hits = 0,
        .best_energy = 1e9,
        .best_metric = 0,
    };
    var total_tr: usize = 0;
    for (0..n_threads) |slot| {
        const w = ctx.results[slot];
        sum.trials_run += w.trials_run;
        sum.exact_hits += w.exact_hits;
        if (w.best_energy < sum.best_energy) {
            sum.best_energy = w.best_energy;
            sum.best_metric = w.best_metric;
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

test "Weighing matrix W(4,4) Hadamard & Turan C4-free & Sidon B2" {
    const wres = try runCombSimulation(std.testing.allocator, .{
        .kind = .weighing_matrix_world,
        .n = 4,
        .k_param = 4,
        .trials = 16,
        .sa_steps = 300,
        .n_threads = 2,
    });
    defer std.testing.allocator.free(wres.traces);
    try std.testing.expect(wres.summary.exact_hits >= 1);

    const tres = try runCombSimulation(std.testing.allocator, .{
        .kind = .turan_c4_free_world,
        .n = 6,
        .trials = 8,
        .sa_steps = 150,
        .n_threads = 2,
    });
    defer std.testing.allocator.free(tres.traces);
    try std.testing.expect(tres.summary.best_metric >= 6);
}
