const std = @import("std");
const kernels = @import("kernels.zig");

pub const side_length = kernels.side_length;
pub const cell_count = kernels.cell_count;
pub const band_cell_count = kernels.band_cell_count;
pub const Grid = kernels.Grid;
pub const BandVec = kernels.BandVec;
pub const all_band_cells = kernels.all_band_cells;
pub const all_cells_mask = kernels.all_cells_mask;
pub const State = kernels.State;

pub const isValidRow = kernels.isValidRow;
pub const isValidColumn = kernels.isValidColumn;
pub const isValidBox = kernels.isValidBox;
pub const matchesPuzzleRow = kernels.matchesPuzzleRow;
pub const assignCellMasked = kernels.assignCellMasked;

const cell_masks: [cell_count][4]u32 align(16) = blk: {
    var masks: [cell_count][4]u32 = undefined;
    for (0..cell_count) |cell| {
        var mask: [4]u32 = @splat(0);
        mask[cell / band_cell_count] = @as(u32, 1) << @intCast(cell % band_cell_count);
        masks[cell] = mask;
    }
    break :blk masks;
};

const peer_clear_masks: [cell_count][4]u32 align(16) = blk: {
    @setEvalBranchQuota(10000);
    var masks: [cell_count][4]u32 = undefined;
    for (0..cell_count) |cell| {
        const cell_row = cell / side_length;
        const cell_column = cell % side_length;
        const cell_box = (cell_row / 3) * 3 + (cell_column / 3);
        var peer_mask: BandVec = @splat(0);
        for (0..cell_count) |other| {
            if (other == cell) continue;
            const other_row = other / side_length;
            const other_column = other % side_length;
            const other_box = (other_row / 3) * 3 + (other_column / 3);
            if (other_row == cell_row or other_column == cell_column or other_box == cell_box) {
                const other_vec: BandVec = cell_masks[other];
                peer_mask |= other_vec;
            }
        }
        masks[cell] = ~peer_mask;
    }
    break :blk masks;
};

/// Assigns `digit` (1 through 9) to `cell` (0 through 80), eliminating conflicting candidates.
pub fn assignCell(state: *State, cell: u8, digit: u8) callconv(.c) bool {
    if (cell >= cell_count) return false;
    const cell_mask = cell_masks[cell];
    const peer_clear_mask = peer_clear_masks[cell];
    return assignCellMasked(
        state,
        digit,
        cell_mask[0],
        cell_mask[1],
        cell_mask[2],
        peer_clear_mask[0],
        peer_clear_mask[1],
        peer_clear_mask[2],
    );
}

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
    @export(&assignCell, .{ .name = "qedoku_assign_cell" });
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

test "assignCell eliminates peers and rejects conflicts" {
    var state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };

    try std.testing.expect(!assignCell(&state, cell_count, 1));
    try std.testing.expect(!assignCell(&state, 0, 0));
    try std.testing.expect(!assignCell(&state, 0, 10));

    try std.testing.expect(assignCell(&state, 0, 5));
    try std.testing.expectEqual(@as(u32, 1), state.assigned[0] & 1);
    try std.testing.expectEqual(@as(u32, 1), state.candidates[4][0] & 1);
    try std.testing.expectEqual(@as(u32, 0), state.candidates[0][0] & 1);
    try std.testing.expect(!assignCell(&state, 1, 5));
    try std.testing.expect(!assignCell(&state, side_length, 5));
    try std.testing.expect(!assignCell(&state, side_length + 1, 5));
    try std.testing.expect(!assignCell(&state, 0, 3));
}

test {
    std.testing.refAllDecls(@This());
    std.testing.refAllDecls(kernels);
}
