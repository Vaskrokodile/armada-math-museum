const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});

    const exe = b.addExecutable(.{
        .name = "math_world_harness",
        .root_source_file = b.path("src/main.zig"),
        .target = target,
        .optimize = optimize,
    });
    b.installArtifact(exe);

    const run_cmd = b.addRunArtifact(exe);
    run_cmd.step.dependOn(b.getInstallStep());
    if (b.args) |args| {
        run_cmd.addArgs(args);
    }
    const run_step = b.step("run", "Run math_world_harness");
    run_step.dependOn(&run_cmd.step);

    const test_files = [_][]const u8{
        "src/nt_world.zig",
        "src/comb_graph_world.zig",
        "src/tree_board.zig",
        "src/telemetry.zig",
        "src/main.zig",
    };

    const test_step = b.step("test", "Run all Math-World Zig unit tests");
    for (test_files) |tf| {
        const t = b.addTest(.{
            .root_source_file = b.path(tf),
            .target = target,
            .optimize = optimize,
        });
        const run_t = b.addRunArtifact(t);
        test_step.dependOn(&run_t.step);
    }
}
