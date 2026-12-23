const std = @import("std");
const qedoku = @import("qedoku");
const bench_options = @import("bench_options");

export var JSolve_guesses: usize = 0;

extern fn JSolve(clues: [*:0]const u8, result: ?[*]u8, max_solutions: c_int) c_int;
extern fn fsss_solve(puzzle: [*]const u8, out: [*]u8, num_guesses: *usize, mode: c_int) c_int;
extern fn OtherSolverKudoku(
    puzzle: [*:0]const u8,
    limit: usize,
    configuration: u32,
    solution: [*]u8,
    num_guesses: *usize,
) usize;
extern fn TdokuSolverDpllTriadSimd(
    puzzle: [*:0]const u8,
    limit: usize,
    configuration: u32,
    solution: [*]u8,
    num_guesses: *usize,
) usize;
extern fn bench_solve_fsss2(zero_based_puzzle: [*]const u8, limit: usize, out: [*]u8) usize;

const Puzzle = struct {
    grid: qedoku.Grid,
    text: [qedoku.cell_count + 1]u8,
};

const builtin_puzzles = [_][]const u8{
    "530070000600195000098000060800060003400803001700020006060000280000419005000080079",
    "8..........36......7..9.2...5...7.......457.....1...3...1....68..85...1..9....4..",
    "..3.2.6..9..3.5..1..18.64....81.29..7.......8..67.82....26.95..8..2.3..9..5.1.3..",
    "4.....8.5.3..........7......2.....6.....8.4......1.......6.3.7.5..2.....1.4......",
    ".................................................................................",
    "55...............................................................................",
};

const Solver = struct {
    name: []const u8,
    run: *const fn (puzzles: []const Puzzle, limit: u8) u64,
};

const BenchResult = struct {
    name: []const u8,
    us_per_puzzle: f64,
    puzzles_per_sec: f64,
    iters: usize,
    checksum: u64,
};

fn runQedoku(puzzles: []const Puzzle, limit: u8) u64 {
    var total: u64 = 0;
    var solution: qedoku.Grid = undefined;
    for (puzzles) |*p| {
        total += qedoku.solve(&p.grid, limit, &solution);
    }
    return total;
}

fn runJsolve(puzzles: []const Puzzle, limit: u8) u64 {
    var total: u64 = 0;
    var solution: [qedoku.cell_count + 1]u8 = undefined;
    for (puzzles) |*p| {
        JSolve_guesses = 0;
        total += @intCast(JSolve(@ptrCast(&p.text), &solution, limit));
    }
    return total;
}

fn runFsss(puzzles: []const Puzzle, limit: u8) u64 {
    var total: u64 = 0;
    var solution: [qedoku.cell_count + 1]u8 = undefined;
    const mode: c_int = if (limit > 1) 1 else 0;
    for (puzzles) |*p| {
        var guesses: usize = 0;
        total += @intCast(fsss_solve(&p.grid, &solution, &guesses, mode));
    }
    return total;
}

fn runKudoku(puzzles: []const Puzzle, limit: u8) u64 {
    var total: u64 = 0;
    var solution: [qedoku.cell_count + 1]u8 = undefined;
    for (puzzles) |*p| {
        var guesses: usize = 0;
        total += OtherSolverKudoku(@ptrCast(&p.text), limit, 0, &solution, &guesses);
    }
    return total;
}

fn runTdoku(puzzles: []const Puzzle, limit: u8) u64 {
    var total: u64 = 0;
    var solution: [qedoku.cell_count + 1]u8 = undefined;
    for (puzzles) |*p| {
        var guesses: usize = 0;
        total += TdokuSolverDpllTriadSimd(@ptrCast(&p.text), limit, 0, &solution, &guesses);
    }
    return total;
}

fn runFsss2(puzzles: []const Puzzle, limit: u8) u64 {
    var total: u64 = 0;
    var solution: [qedoku.cell_count + 1]u8 = undefined;
    for (puzzles) |*p| {
        total += bench_solve_fsss2(&p.grid, limit, &solution);
    }
    return total;
}

fn parsePuzzle(raw_line: []const u8) ?Puzzle {
    const line = std.mem.trim(u8, raw_line, " \t\r\n");
    if (line.len == 0 or line[0] == '#') return null;
    if (line.len != qedoku.cell_count) return null;

    var p: Puzzle = undefined;
    for (line, 0..) |ch, i| {
        p.grid[i] = switch (ch) {
            '.', '0' => 0,
            '1'...'9' => ch - '0',
            else => return null,
        };
        p.text[i] = if (p.grid[i] == 0) '.' else '0' + p.grid[i];
    }
    p.text[qedoku.cell_count] = 0;
    return p;
}

fn loadSuite(allocator: std.mem.Allocator, io: std.Io, path: []const u8) ![]Puzzle {
    const content = try std.Io.Dir.cwd().readFileAlloc(io, path, allocator, .unlimited);
    defer allocator.free(content);

    var list: std.ArrayList(Puzzle) = .empty;
    errdefer list.deinit(allocator);

    var lines = std.mem.splitScalar(u8, content, '\n');
    while (lines.next()) |line| {
        if (parsePuzzle(line)) |p| {
            try list.append(allocator, p);
        }
    }
    return list.toOwnedSlice(allocator);
}

fn loadBuiltinSuite(allocator: std.mem.Allocator) ![]Puzzle {
    var list: std.ArrayList(Puzzle) = .empty;
    errdefer list.deinit(allocator);
    for (builtin_puzzles) |line| {
        if (parsePuzzle(line)) |p| {
            try list.append(allocator, p);
        }
    }
    return list.toOwnedSlice(allocator);
}

fn measureSolver(
    io: std.Io,
    solver: Solver,
    puzzles: []const Puzzle,
    limit: u8,
    warmup: usize,
    fixed_iters: usize,
) BenchResult {
    var checksum: u64 = 0;
    for (0..warmup) |_| {
        checksum = solver.run(puzzles, limit);
    }

    const start = std.Io.Timestamp.now(io, .awake);
    var iters: usize = 0;
    if (fixed_iters > 0) {
        while (iters < fixed_iters) : (iters += 1) {
            checksum = solver.run(puzzles, limit);
        }
    } else {
        const target_ns: i96 = 300 * std.time.ns_per_ms;
        while (iters == 0 or start.untilNow(io, .awake).toNanoseconds() < target_ns) : (iters += 1) {
            checksum = solver.run(puzzles, limit);
        }
    }
    const elapsed_ns = start.untilNow(io, .awake).toNanoseconds();
    const total_puzzles: f64 = @floatFromInt(puzzles.len * iters);
    const elapsed_s: f64 = @as(f64, @floatFromInt(elapsed_ns)) / @as(f64, std.time.ns_per_s);

    return .{
        .name = solver.name,
        .us_per_puzzle = (elapsed_s * 1_000_000.0) / total_puzzles,
        .puzzles_per_sec = total_puzzles / elapsed_s,
        .iters = iters,
        .checksum = checksum,
    };
}

fn benchSuite(
    io: std.Io,
    out: *std.Io.Writer,
    suite_name: []const u8,
    solvers: []const Solver,
    puzzles: []const Puzzle,
    limit: u8,
    warmup: usize,
    fixed_iters: usize,
) !void {
    try out.print("{s} (n={d}, limit={d})\n", .{ suite_name, puzzles.len, limit });
    try out.print("  {s:<10} {s:>10} {s:>10} {s:>8} {s:>7} {s:>6}\n", .{
        "solver",
        "us/puzzle",
        "puzzles/s",
        "speedup",
        "iters",
        "sum",
    });

    var base_us: f64 = 0;
    var base_sum: u64 = 0;
    for (solvers, 0..) |solver, i| {
        const r = measureSolver(io, solver, puzzles, limit, warmup, fixed_iters);
        if (i == 0) {
            base_us = r.us_per_puzzle;
            base_sum = r.checksum;
        }
        const speedup = if (r.us_per_puzzle > 0) base_us / r.us_per_puzzle else 0;
        const mismatch = if (r.checksum != base_sum) "  MISMATCH!" else "";
        try out.print("  {s:<10} {d:>10.2} {d:>10.0} {d:>7.2}x {d:>7} {d:>6}{s}\n", .{
            r.name,
            r.us_per_puzzle,
            r.puzzles_per_sec,
            speedup,
            r.iters,
            r.checksum,
            mismatch,
        });
    }
}

pub fn main(init: std.process.Init) !void {
    const allocator = init.gpa;
    var stdout_buf: [4096]u8 = undefined;
    var stdout_writer = std.Io.File.stdout().writerStreaming(init.io, &stdout_buf);
    const stdout = &stdout_writer.interface;

    var limit: u8 = 2;
    var warmup: usize = 1;
    var fixed_iters: usize = 0;
    var paths: std.ArrayList([]const u8) = .empty;
    defer paths.deinit(allocator);

    var args = init.minimal.args.iterate();
    _ = args.skip();
    while (args.next()) |arg| {
        if (std.mem.startsWith(u8, arg, "--limit=")) {
            limit = try std.fmt.parseInt(u8, arg["--limit=".len..], 10);
        } else if (std.mem.startsWith(u8, arg, "--warmup=")) {
            warmup = try std.fmt.parseInt(usize, arg["--warmup=".len..], 10);
        } else if (std.mem.startsWith(u8, arg, "--iters=")) {
            fixed_iters = try std.fmt.parseInt(usize, arg["--iters=".len..], 10);
        } else {
            try paths.append(allocator, arg);
        }
    }

    var solvers_buf: [6]Solver = undefined;
    var solver_count: usize = 0;
    solvers_buf[solver_count] = .{ .name = "qedoku", .run = runQedoku };
    solver_count += 1;
    if (bench_options.compare) {
        solvers_buf[solver_count] = .{ .name = "jsolve", .run = runJsolve };
        solver_count += 1;
        solvers_buf[solver_count] = .{ .name = "fsss", .run = runFsss };
        solver_count += 1;
        solvers_buf[solver_count] = .{ .name = "kudoku", .run = runKudoku };
        solver_count += 1;
        if (bench_options.compare_x86) {
            solvers_buf[solver_count] = .{ .name = "fsss2", .run = runFsss2 };
            solver_count += 1;
            solvers_buf[solver_count] = .{ .name = "tdoku", .run = runTdoku };
            solver_count += 1;
        }
    }
    const solvers = solvers_buf[0..solver_count];

    if (paths.items.len == 0) {
        const puzzles = try loadBuiltinSuite(allocator);
        defer allocator.free(puzzles);
        try benchSuite(init.io, stdout, "builtin", solvers, puzzles, limit, warmup, fixed_iters);
    } else {
        for (paths.items, 0..) |path, i| {
            if (i > 0) try stdout.writeByte('\n');
            const puzzles = try loadSuite(allocator, init.io, path);
            defer allocator.free(puzzles);
            if (puzzles.len == 0) {
                try stdout.print("{s} (no valid puzzles)\n", .{path});
                continue;
            }
            const name = std.fs.path.basename(path);
            try benchSuite(init.io, stdout, name, solvers, puzzles, limit, warmup, fixed_iters);
        }
    }

    try stdout.flush();
}
