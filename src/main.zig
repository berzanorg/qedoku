const std = @import("std");
const qedoku = @import("qedoku");

fn parsePuzzle(line: []const u8) ?qedoku.Grid {
    if (line.len != qedoku.cell_count) return null;
    var puzzle: qedoku.Grid = undefined;
    for (line, 0..) |ch, i| {
        puzzle[i] = switch (ch) {
            '.', '0' => 0,
            '1'...'9' => ch - '0',
            else => return null,
        };
    }
    return puzzle;
}

fn formatGrid(grid: *const qedoku.Grid, out: *[qedoku.cell_count + 1]u8) void {
    for (grid, 0..) |digit, i| {
        out[i] = if (digit >= 1 and digit <= qedoku.side_length) '0' + digit else '.';
    }
    out[qedoku.cell_count] = '\n';
}

fn solveLine(raw_line: []const u8, out: *std.Io.Writer) !void {
    const line = std.mem.trim(u8, raw_line, " \t\r\n");
    if (line.len == 0 or line[0] == '#') return;

    const puzzle = parsePuzzle(line) orelse return error.InvalidPuzzle;
    var solution: qedoku.Grid = undefined;
    if (qedoku.solve(&puzzle, 1, &solution) == 0) {
        try out.writeAll("unsolvable\n");
        return;
    }

    var formatted: [qedoku.cell_count + 1]u8 = undefined;
    formatGrid(&solution, &formatted);
    try out.writeAll(&formatted);
}

pub fn main(init: std.process.Init) !void {
    var stdout_buf: [4096]u8 = undefined;
    var stdout_writer = std.Io.File.stdout().writerStreaming(init.io, &stdout_buf);
    const stdout = &stdout_writer.interface;

    var args = init.minimal.args.iterate();
    _ = args.skip();

    var solved_arg = false;
    while (args.next()) |arg| {
        solved_arg = true;
        try solveLine(arg, stdout);
    }

    if (!solved_arg) {
        var stdin_buf: [4096]u8 = undefined;
        var stdin_reader = std.Io.File.stdin().readerStreaming(init.io, &stdin_buf);
        const stdin = &stdin_reader.interface;
        while (try stdin.takeDelimiter('\n')) |line| {
            try solveLine(line, stdout);
        }
    }

    try stdout.flush();
}

test "parsePuzzle and formatGrid round-trip solved and dotted grids" {
    const line = "8..........36......7..9.2...5...7.......457.....1...3...1....68..85...1..9....4..";
    const puzzle = parsePuzzle(line) orelse return error.TestUnexpectedResult;

    var solution: qedoku.Grid = undefined;
    try std.testing.expectEqual(@as(u8, 1), qedoku.solve(&puzzle, 2, &solution));
    try std.testing.expect(qedoku.isValidSolution(&puzzle, &solution));

    var formatted: [qedoku.cell_count + 1]u8 = undefined;
    formatGrid(&solution, &formatted);
    try std.testing.expectEqual(@as(u8, '\n'), formatted[qedoku.cell_count]);

    const reparsed = parsePuzzle(formatted[0..qedoku.cell_count]) orelse return error.TestUnexpectedResult;
    try std.testing.expectEqual(solution, reparsed);
    try std.testing.expect(parsePuzzle("short") == null);
}

test {
    std.testing.refAllDecls(@This());
}
