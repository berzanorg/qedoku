const std = @import("std");
const kernels = @import("kernels.zig");

pub const side_length = kernels.side_length;
pub const cell_count = kernels.cell_count;
pub const Grid = kernels.Grid;

pub const isValidRow = kernels.isValidRow;
pub const isValidColumn = kernels.isValidColumn;
pub const isValidBox = kernels.isValidBox;
pub const matchesPuzzleRow = kernels.matchesPuzzleRow;

/// Reports whether `solution` is a complete valid Sudoku grid matching every clue in `puzzle`.
pub fn isValidSolution(puzzle: *const Grid, solution: *const Grid) callconv(.c) bool {
    for (0..side_length) |unit| {
        const unit_index: u8 = @intCast(unit);
        if (!isValidRow(solution, unit_index)) return false;
        if (!isValidColumn(solution, unit_index)) return false;
        if (!isValidBox(solution, unit_index)) return false;
        if (!matchesPuzzleRow(puzzle, solution, unit_index)) return false;
    }

    return true;
}

comptime {
    @export(&isValidSolution, .{ .name = "qedoku_is_valid_solution" });
}

test "isValidSolution accepts valid solutions and rejects invalid ones" {
    const empty_puzzle: Grid = @splat(0);
    try std.testing.expect(isValidSolution(&empty_puzzle, &kernels.test_valid_solution));
    try std.testing.expect(isValidSolution(&kernels.test_valid_solution, &kernels.test_valid_solution));

    var mismatched_puzzle = empty_puzzle;
    mismatched_puzzle[0] = kernels.test_valid_solution[1];
    try std.testing.expect(!isValidSolution(&mismatched_puzzle, &kernels.test_valid_solution));

    var out_of_range_clue = empty_puzzle;
    out_of_range_clue[0] = 10;
    try std.testing.expect(!isValidSolution(&out_of_range_clue, &kernels.test_valid_solution));

    var invalid_solution = kernels.test_valid_solution;
    invalid_solution[0] = invalid_solution[1];
    try std.testing.expect(!isValidSolution(&empty_puzzle, &invalid_solution));
}

test {
    std.testing.refAllDecls(@This());
    std.testing.refAllDecls(kernels);
}
