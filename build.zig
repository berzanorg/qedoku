const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});

    const mod = b.addModule("qedoku", .{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = optimize,
    });

    const exe = b.addExecutable(.{
        .name = "qedoku",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{
                .{ .name = "qedoku", .module = mod },
            },
        }),
    });

    b.installArtifact(exe);

    const run_cmd = b.addRunArtifact(exe);
    run_cmd.step.dependOn(b.getInstallStep());
    run_cmd.addPassthruArgs();

    const run_step = b.step("run", "Run the solver");
    run_step.dependOn(&run_cmd.step);

    const mod_tests = b.addTest(.{
        .root_module = mod,
    });
    const run_mod_tests = b.addRunArtifact(mod_tests);

    const exe_tests = b.addTest(.{
        .root_module = exe.root_module,
    });
    const run_exe_tests = b.addRunArtifact(exe_tests);

    const test_step = b.step("test", "Run tests");
    test_step.dependOn(&run_mod_tests.step);
    test_step.dependOn(&run_exe_tests.step);

    const bitcode = addBitcodeObject(b, target, optimize);
    const install_bitcode = b.addInstallFile(bitcode.getEmittedLlvmBc(), "bitcode/qedoku.bc");
    const bitcode_step = b.step("bitcode", "Emit LLVM bitcode");
    bitcode_step.dependOn(&install_bitcode.step);

    const debug_bitcode = addBitcodeObject(b, target, .Debug);
    const release_fast_bitcode = addBitcodeObject(b, target, .ReleaseFast);
    const validate_cmd = b.addSystemCommand(&.{
        "alive-tv",
        // Treat function arguments as defined so Alive2 does not time out.
        "--disable-undef-input",
    });
    validate_cmd.addFileArg(debug_bitcode.getEmittedLlvmBc());
    validate_cmd.addFileArg(release_fast_bitcode.getEmittedLlvmBc());
    const validate_step = b.step("validate", "Validate LLVM bitcode optimizations");
    validate_step.dependOn(&validate_cmd.step);
}

fn addBitcodeObject(
    b: *std.Build,
    target: std.Build.ResolvedTarget,
    optimize: std.builtin.OptimizeMode,
) *std.Build.Step.Compile {
    // Strip debug metadata so SAW 1.5 parses LLVM 21 bitcode without warnings.
    return b.addObject(.{
        .name = "qedoku",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/root.zig"),
            .target = target,
            .optimize = optimize,
            .strip = true,
        }),
    });
}
