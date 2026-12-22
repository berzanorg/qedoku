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

    // Emit unoptimized ReleaseFast IR of the full library for SAW.
    const emit_bitcode_ir_cmd = b.addSystemCommand(&.{
        b.graph.zig_exe,
        "build-obj",
        "-OReleaseFast",
        // Strip debug metadata so SAW 1.5 parses the bitcode without warnings.
        "-fstrip",
    });
    if (!target.query.isNative()) {
        emit_bitcode_ir_cmd.addArg("-target");
        emit_bitcode_ir_cmd.addArg(target.query.zigTriple(b.allocator) catch @panic("OOM"));
    }
    emit_bitcode_ir_cmd.addFileArg(b.path("src/root.zig"));
    emit_bitcode_ir_cmd.addFileInput(b.path("src/kernels.zig"));
    // Emit the object file into the cache so Zig runs the full ReleaseFast LLVM pipeline.
    _ = emit_bitcode_ir_cmd.addPrefixedOutputFileArg("-femit-bin=", "qedoku.o");
    const bitcode_unoptimized_ir = emit_bitcode_ir_cmd.addPrefixedOutputFileArg(
        "--verbose-llvm-ir=",
        "qedoku-unoptimized.ll",
    );

    // Assemble with LLVM 21 because SAW 1.5 cannot read LLVM 22 binary bitcode.
    const assemble_bitcode_cmd = b.addSystemCommand(&.{ "llvm-as", "-o" });
    const bitcode = assemble_bitcode_cmd.addOutputFileArg("qedoku.bc");
    assemble_bitcode_cmd.addFileArg(bitcode_unoptimized_ir);

    const install_bitcode = b.addInstallFile(bitcode, "bitcode/qedoku.bc");
    const bitcode_step = b.step("bitcode", "Emit LLVM bitcode");
    bitcode_step.dependOn(&install_bitcode.step);

    // Emit unoptimized and optimized IR for leaf kernels only, since Alive2 is intraprocedural.
    const emit_kernels_ir_cmd = b.addSystemCommand(&.{
        b.graph.zig_exe,
        "build-obj",
        "-OReleaseFast",
        "-fstrip",
    });
    if (!target.query.isNative()) {
        emit_kernels_ir_cmd.addArg("-target");
        emit_kernels_ir_cmd.addArg(target.query.zigTriple(b.allocator) catch @panic("OOM"));
    }
    emit_kernels_ir_cmd.addFileArg(b.path("src/kernels.zig"));
    _ = emit_kernels_ir_cmd.addPrefixedOutputFileArg("-femit-bin=", "kernels.o");
    const kernels_unoptimized_ir = emit_kernels_ir_cmd.addPrefixedOutputFileArg(
        "--verbose-llvm-ir=",
        "kernels-unoptimized.ll",
    );
    const kernels_optimized_ir = emit_kernels_ir_cmd.addPrefixedOutputFileArg(
        "-femit-llvm-ir=",
        "kernels-optimized.ll",
    );

    // Strip LLVM 22 attributes that Alive2 21 does not parse yet.
    const strip_attrs_cmd = b.addSystemCommand(&.{ "sed", "s/ nocreateundeforpoison//g" });
    strip_attrs_cmd.addFileArg(kernels_optimized_ir);
    const kernels_optimized_compat_ir = strip_attrs_cmd.captureStdOut(.{});

    const validate_cmd = b.addSystemCommand(&.{
        "alive-tv",
        // Assume valid arguments and unroll 9-cell loops so Alive2 finishes cleanly.
        "--disable-undef-input",
        "--disable-poison-input",
        "--src-unroll=9",
        "--tgt-unroll=9",
    });
    validate_cmd.addFileArg(kernels_unoptimized_ir);
    validate_cmd.addFileArg(kernels_optimized_compat_ir);
    const validate_step = b.step("validate", "Validate LLVM IR optimizations");
    validate_step.dependOn(&validate_cmd.step);
}
