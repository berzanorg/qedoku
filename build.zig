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
    emit_bitcode_ir_cmd.addFileInput(b.path("src/state.zig"));
    emit_bitcode_ir_cmd.addFileInput(b.path("src/propagate.zig"));
    emit_bitcode_ir_cmd.addFileInput(b.path("src/search.zig"));
    // Emit the object file into the cache so Zig runs the full ReleaseFast LLVM pipeline.
    _ = emit_bitcode_ir_cmd.addPrefixedOutputFileArg("-femit-bin=", "qedoku.o");
    const bitcode_unoptimized_ir = emit_bitcode_ir_cmd.addPrefixedOutputFileArg(
        "--verbose-llvm-ir=",
        "qedoku-unoptimized.ll",
    );

    // Strip LLVM 22 attributes that LLVM 21 llvm-as does not parse yet.
    const strip_bitcode_attrs_cmd = b.addSystemCommand(&.{ "sed", "s/ nocreateundeforpoison//g" });
    strip_bitcode_attrs_cmd.addFileArg(bitcode_unoptimized_ir);
    const bitcode_compat_ir = strip_bitcode_attrs_cmd.captureStdOut(.{});

    // Assemble with LLVM 21 because SAW 1.5 cannot read LLVM 22 binary bitcode.
    const assemble_bitcode_cmd = b.addSystemCommand(&.{ "llvm-as", "-o" });
    const bitcode = assemble_bitcode_cmd.addOutputFileArg("qedoku.bc");
    assemble_bitcode_cmd.addFileArg(bitcode_compat_ir);

    const install_bitcode = b.addInstallFile(bitcode, "bitcode/qedoku.bc");
    const verify_cmd = b.addSystemCommand(&.{"saw"});
    verify_cmd.addFileArg(b.path("saw/verify.saw"));
    verify_cmd.addFileInput(b.path("saw/Qedoku.cry"));
    verify_cmd.step.dependOn(&install_bitcode.step);
    const verify_step = b.step("verify", "Verify LLVM bitcode against Cryptol specs");
    verify_step.dependOn(&verify_cmd.step);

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

    const compare = b.option(bool, "compare", "Include other solvers in benchmarks") orelse false;
    const is_x86_64 = target.result.cpu.arch == .x86_64;
    const bench_opts = b.addOptions();
    bench_opts.addOption(bool, "compare", compare);
    bench_opts.addOption(bool, "compare_x86", compare and is_x86_64);

    const bench_mod = b.createModule(.{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = .ReleaseFast,
    });

    const bench_exe = b.addExecutable(.{
        .name = "qedoku-bench",
        .root_module = b.createModule(.{
            .root_source_file = b.path("bench/bench.zig"),
            .target = target,
            .optimize = .ReleaseFast,
            .imports = &.{
                .{ .name = "qedoku", .module = bench_mod },
                .{ .name = "bench_options", .module = bench_opts.createModule() },
            },
        }),
    });

    var bench_data_dir: ?std.Build.LazyPath = null;
    if (compare) {
        if (b.lazyDependency("tdoku", .{})) |tdoku| {
            const extract_data_cmd = b.addSystemCommand(&.{ "unzip", "-q", "-o" });
            extract_data_cmd.addFileArg(tdoku.path("tdoku-master/data.zip"));
            extract_data_cmd.addArgs(&.{
                "data/puzzles0_kaggle",
                "data/puzzles2_17_clue",
                "data/puzzles7_serg_benchmark",
                "data/puzzles3_magictour_top1465",
                "data/puzzles5_forum_hardest_1905_11+",
                "data/puzzles6_forum_hardest_1106",
                "-d",
            });
            bench_data_dir = extract_data_cmd.addOutputDirectoryArg("tdoku-data");

            bench_exe.root_module.link_libc = true;
            bench_exe.root_module.link_libcpp = true;
            bench_exe.root_module.addIncludePath(tdoku.path("tdoku-master/other/jsolve"));
            bench_exe.root_module.addCSourceFile(.{
                .file = tdoku.path("tdoku-master/other/jsolve/JSolve.c"),
                .flags = &.{"-O3"},
            });
            bench_exe.root_module.addCSourceFile(.{
                .file = tdoku.path("tdoku-master/other/kudoku/kudoku.c"),
                .flags = &.{"-O3"},
            });
            bench_exe.root_module.addIncludePath(tdoku.path("tdoku-master/other/fsss"));
            if (is_x86_64) {
                bench_exe.root_module.addCSourceFiles(.{
                    .root = tdoku.path("tdoku-master/src"),
                    .files = &.{ "solver_dpll_triad_simd.cc", "util.cc" },
                    .flags = &.{ "-O3", "-std=c++17", "-mavx2", "-mpopcnt" },
                });
                if (b.lazyDependency("fsss2", .{})) |fsss2| {
                    bench_exe.root_module.addIncludePath(fsss2.path("fsss2-master"));
                    bench_exe.root_module.addCSourceFiles(.{
                        .root = fsss2.path("fsss2-master"),
                        .files = &.{ "fsss2.cpp", "t_128.cpp" },
                        .flags = &.{ "-O3", "-std=c++14", "-msse4.2", "-mavx" },
                    });
                    bench_exe.root_module.addCSourceFile(.{
                        .file = b.path("bench/shims.cpp"),
                        .flags = &.{ "-O3", "-std=c++14", "-DBENCH_HAS_FSSS2" },
                    });
                }
            } else {
                bench_exe.root_module.addCSourceFile(.{
                    .file = b.path("bench/shims.cpp"),
                    .flags = &.{ "-O3", "-std=c++14" },
                });
            }
        }
    }

    const bench_step = b.step("bench", "Run or install solver benchmarks");
    if (target.query.isNative()) {
        const run_bench_cmd = b.addRunArtifact(bench_exe);
        if (bench_data_dir) |data_dir| {
            run_bench_cmd.addPrefixedDirectoryArg("--default-dir=", data_dir);
        }
        run_bench_cmd.addPassthruArgs();
        bench_step.dependOn(&run_bench_cmd.step);
    } else {
        const install_bench = b.addInstallArtifact(bench_exe, .{});
        bench_step.dependOn(&install_bench.step);
    }
}
