const std = @import("std");
const kernels = @import("kernels.zig");
const state = @import("state.zig");
const propagate_mod = @import("propagate.zig");
const search = @import("search.zig");

pub const side_length = kernels.side_length;
pub const cell_count = kernels.cell_count;
pub const band_cell_count = kernels.band_cell_count;
pub const Grid = kernels.Grid;
pub const BandVec = kernels.BandVec;
pub const all_band_cells = kernels.all_band_cells;
pub const all_cells_mask = kernels.all_cells_mask;
pub const State = kernels.State;
pub const StepStatus = kernels.StepStatus;
pub const Frame = search.Frame;

pub const isValidRow = kernels.isValidRow;
pub const isValidColumn = kernels.isValidColumn;
pub const isValidBox = kernels.isValidBox;
pub const matchesPuzzleRow = kernels.matchesPuzzleRow;
pub const assignCellMasked = kernels.assignCellMasked;
pub const hasContradiction = kernels.hasContradiction;
pub const scanNakedSingles = kernels.scanNakedSingles;
pub const scanBivalue = kernels.scanBivalue;
pub const findFirstCell = kernels.findFirstCell;
pub const cellCandidates = kernels.cellCandidates;
pub const hasDigitHouseContradiction = kernels.hasDigitHouseContradiction;
pub const scanHiddenSinglesForDigit = kernels.scanHiddenSinglesForDigit;
pub const reduceBoxLineForDigit = kernels.reduceBoxLineForDigit;
pub const scanMinCandidates = kernels.scanMinCandidates;

pub const assignCell = state.assignCell;
pub const initState = state.initState;
pub const cellDigit = state.cellDigit;
pub const extractSolution = state.extractSolution;

pub const stepNakedSingle = propagate_mod.stepNakedSingle;
pub const propagateNakedSingles = propagate_mod.propagateNakedSingles;
pub const stepHiddenSingle = propagate_mod.stepHiddenSingle;
pub const propagateHiddenSingles = propagate_mod.propagateHiddenSingles;
pub const stepBoxLine = propagate_mod.stepBoxLine;
pub const stepPropagate = propagate_mod.stepPropagate;
pub const propagate = propagate_mod.propagate;

pub const selectBranchCell = search.selectBranchCell;
pub const initFrame = search.initFrame;
pub const nextBranch = search.nextBranch;
pub const solve = search.solve;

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
    @export(&initState, .{ .name = "qedoku_init_state" });
    @export(&stepNakedSingle, .{ .name = "qedoku_step_naked_single" });
    @export(&propagateNakedSingles, .{ .name = "qedoku_propagate_naked_singles" });
    @export(&stepHiddenSingle, .{ .name = "qedoku_step_hidden_single" });
    @export(&propagateHiddenSingles, .{ .name = "qedoku_propagate_hidden_singles" });
    @export(&stepBoxLine, .{ .name = "qedoku_step_box_line" });
    @export(&stepPropagate, .{ .name = "qedoku_step_propagate" });
    @export(&propagate, .{ .name = "qedoku_propagate" });
    @export(&selectBranchCell, .{ .name = "qedoku_select_branch_cell" });
    @export(&cellDigit, .{ .name = "qedoku_cell_digit" });
    @export(&extractSolution, .{ .name = "qedoku_extract_solution" });
    @export(&initFrame, .{ .name = "qedoku_init_frame" });
    @export(&nextBranch, .{ .name = "qedoku_next_branch" });
    @export(&solve, .{ .name = "qedoku_solve" });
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

test "solve handles unique, hard, multi-solution, empty, and unsolvable puzzles" {
    // Arto Inkala's 2012 puzzle (requires deep search).
    const hard_puzzle: Grid = .{
        8, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 3, 6, 0, 0, 0, 0, 0,
        0, 7, 0, 0, 9, 0, 2, 0, 0,
        0, 5, 0, 0, 0, 7, 0, 0, 0,
        0, 0, 0, 0, 4, 5, 7, 0, 0,
        0, 0, 0, 1, 0, 0, 0, 3, 0,
        0, 0, 1, 0, 0, 0, 0, 6, 8,
        0, 0, 8, 5, 0, 0, 0, 1, 0,
        0, 9, 0, 0, 0, 0, 4, 0, 0,
    };

    var solution: Grid = undefined;
    try std.testing.expectEqual(@as(u8, 0), solve(&hard_puzzle, 0, &solution));
    try std.testing.expectEqual(@as(u8, 1), solve(&hard_puzzle, 2, &solution));
    try std.testing.expect(isValidSolution(&hard_puzzle, &solution));

    // Empty puzzle has multiple solutions and exercises full stack depth.
    const empty_puzzle: Grid = @splat(0);
    try std.testing.expectEqual(@as(u8, 2), solve(&empty_puzzle, 2, &solution));
    try std.testing.expect(isValidSolution(&empty_puzzle, &solution));

    // Unsolvable puzzle with conflicting clues returns 0.
    var unsolvable = empty_puzzle;
    unsolvable[0] = 5;
    unsolvable[1] = 5;
    try std.testing.expectEqual(@as(u8, 0), solve(&unsolvable, 2, &solution));
}

test {
    std.testing.refAllDecls(@This());
    std.testing.refAllDecls(kernels);
    std.testing.refAllDecls(state);
    std.testing.refAllDecls(propagate_mod);
    std.testing.refAllDecls(search);
}
