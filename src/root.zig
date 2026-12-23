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
pub const StepStatus = kernels.StepStatus;

pub const Frame = extern struct {
    state: State,
    remaining: u16,
    cell: u8,
};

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
pub const scanHiddenSinglesForDigit = kernels.scanHiddenSinglesForDigit;
pub const reduceBoxLineForDigit = kernels.reduceBoxLineForDigit;
pub const scanMinCandidates = kernels.scanMinCandidates;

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

fn applyClue(ok: bool, state: *State, cell: u8, clue: u8) callconv(.c) bool {
    if (!ok) return false;
    if (clue == 0) return true;
    return assignCell(state, cell, clue);
}

/// Initializes `out` from `puzzle`, returning `false` on an invalid clue or immediate contradiction.
pub fn initState(puzzle: *const Grid, out: *State) callconv(.c) bool {
    var local: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };

    var ok = true;
    for (0..cell_count) |cell| {
        ok = applyClue(ok, &local, @intCast(cell), puzzle[cell]);
    }

    out.* = local;
    return ok;
}

/// Assigns one unassigned naked single, reporting progress, completion, or contradiction.
pub fn stepNakedSingle(state: *State) callconv(.c) StepStatus {
    if (hasContradiction(state)) return .contradiction;

    const singles = scanNakedSingles(state);
    const cell = findFirstCell(singles);
    if (cell == cell_count) return .done;

    const mask = cellCandidates(state, cell);
    if (mask == 0) return .contradiction;
    const digit: u8 = @as(u8, @intCast(@ctz(mask))) + 1;
    if (!assignCell(state, cell, digit)) return .contradiction;
    return .progress;
}

/// Repeatedly assigns naked singles until none remain or a contradiction is found.
pub fn propagateNakedSingles(state: *State) callconv(.c) bool {
    while (true) {
        switch (stepNakedSingle(state)) {
            .progress => {},
            .done => return true,
            .contradiction => return false,
        }
    }
}

fn tryHiddenSingleDigit(status: StepStatus, state: *State, digit: u8) callconv(.c) StepStatus {
    if (status != .done) return status;
    if (digit < 1 or digit > side_length) return .contradiction;

    const candidates: BandVec = state.candidates[digit - 1];
    const assigned: BandVec = state.assigned;
    const singles = scanHiddenSinglesForDigit(candidates, assigned);
    const cell = findFirstCell(singles);
    if (cell == cell_count) return .done;
    if (!assignCell(state, cell, digit)) return .contradiction;
    return .progress;
}

/// Assigns one unassigned hidden single, reporting progress, completion, or contradiction.
pub fn stepHiddenSingle(state: *State) callconv(.c) StepStatus {
    if (hasContradiction(state)) return .contradiction;

    var status: StepStatus = .done;
    for (0..side_length) |d| {
        status = tryHiddenSingleDigit(status, state, @intCast(d + 1));
    }
    return status;
}

/// Repeatedly assigns hidden singles until none remain or a contradiction is found.
pub fn propagateHiddenSingles(state: *State) callconv(.c) bool {
    while (true) {
        switch (stepHiddenSingle(state)) {
            .progress => {},
            .done => return true,
            .contradiction => return false,
        }
    }
}

fn applyBoxLineDigit(changed: bool, state: *State, digit: u8) callconv(.c) bool {
    if (digit < 1 or digit > side_length) return changed;

    const digit_index: usize = digit - 1;
    const prev: BandVec = state.candidates[digit_index];
    const next = reduceBoxLineForDigit(prev);
    state.candidates[digit_index] = next;

    const diff = (prev ^ next) & all_cells_mask;
    return changed or ((diff[0] | diff[1] | diff[2]) != 0);
}

/// Eliminates locked candidates across all digits, reporting progress, completion, or contradiction.
pub fn stepBoxLine(state: *State) callconv(.c) StepStatus {
    if (hasContradiction(state)) return .contradiction;

    var changed = false;
    for (0..side_length) |d| {
        changed = applyBoxLineDigit(changed, state, @intCast(d + 1));
    }

    if (!changed) return .done;
    if (hasContradiction(state)) return .contradiction;
    return .progress;
}

/// Runs one propagation step (naked single, hidden single, then locked candidates).
pub fn stepPropagate(state: *State) callconv(.c) StepStatus {
    const naked = stepNakedSingle(state);
    if (naked != .done) return naked;

    const hidden = stepHiddenSingle(state);
    if (hidden != .done) return hidden;

    return stepBoxLine(state);
}

const all_digits_mask: u16 = 0x1FF;

// Naked singles already have 0 in every other digit's bitboard, so only digit_index changes.
inline fn assignNakedSingleLocal(
    candidates: *[side_length]BandVec,
    assigned: *BandVec,
    cell: usize,
    digit_index: usize,
) u16 {
    const cell_vec: BandVec = cell_masks[cell];
    const peer_clear_vec: BandVec = peer_clear_masks[cell];
    inline for (0..side_length) |d| {
        if (d == digit_index) {
            candidates[d] = (candidates[d] & peer_clear_vec) | cell_vec;
        }
    }
    assigned.* |= cell_vec;
    return @as(u16, 1) << @intCast(digit_index);
}

inline fn assignCellLocal(
    candidates: *[side_length]BandVec,
    assigned: *BandVec,
    cell: usize,
    digit_index: usize,
) u16 {
    const cell_vec: BandVec = cell_masks[cell];
    const peer_clear_vec: BandVec = peer_clear_masks[cell];
    const clear_cell = ~cell_vec;
    var dirty: u16 = @as(u16, 1) << @intCast(digit_index);
    inline for (0..side_length) |d| {
        if (d == digit_index) {
            candidates[d] = (candidates[d] & peer_clear_vec) | cell_vec;
        } else {
            const prev = candidates[d];
            const next = prev & clear_cell;
            const changed = ((prev[0] ^ next[0]) | (prev[1] ^ next[1]) | (prev[2] ^ next[2])) != 0;
            if (changed) dirty |= @as(u16, 1) << @intCast(d);
            candidates[d] = next;
        }
    }
    assigned.* |= cell_vec;
    return dirty;
}

inline fn drainNakedSingles(
    candidates: *[side_length]BandVec,
    assigned: *BandVec,
    hidden_dirty: *u16,
    box_dirty: *u16,
) StepStatus {
    var one: BandVec = @splat(0);
    var two: BandVec = @splat(0);
    inline for (0..side_length) |d| {
        two |= one & candidates[d];
        one |= candidates[d];
    }
    const empty = all_cells_mask & ~one;
    if ((empty[0] | empty[1] | empty[2]) != 0) return .contradiction;

    const unassigned = ~assigned.* & all_cells_mask;
    const singles = one & ~two & unassigned;
    if ((singles[0] | singles[1] | singles[2]) == 0) return .done;

    var assigned_any = false;
    inline for (0..3) |band| {
        var mask = singles[band] & all_band_cells;
        while (mask != 0) {
            const bit: u5 = @intCast(@ctz(mask));
            mask &= mask - 1;
            const bit_mask = @as(u32, 1) << bit;
            if ((assigned.*[band] & bit_mask) != 0) continue;

            var candidate_mask: u16 = 0;
            inline for (0..side_length) |d| {
                const present: u16 = @intFromBool((candidates[d][band] & bit_mask) != 0);
                candidate_mask |= present << @intCast(d);
            }
            if (candidate_mask == 0) return .contradiction;

            const digit_index: usize = @ctz(candidate_mask);
            const cell: usize = band * band_cell_count + bit;
            const dirty = assignNakedSingleLocal(candidates, assigned, cell, digit_index);
            hidden_dirty.* |= dirty;
            box_dirty.* |= dirty;
            assigned_any = true;
        }
    }
    return if (assigned_any) .progress else .done;
}

inline fn drainHiddenSingles(
    candidates: *[side_length]BandVec,
    assigned: *BandVec,
    hidden_dirty: *u16,
    box_dirty: *u16,
) StepStatus {
    if (hidden_dirty.* == 0) return .done;

    var progress = false;
    inline for (0..side_length) |d| {
        const digit_bit: u16 = @as(u16, 1) << @intCast(d);
        if ((hidden_dirty.* & digit_bit) != 0) {
            hidden_dirty.* &= ~digit_bit;
            const singles = scanHiddenSinglesForDigit(candidates[d], assigned.*);
            if ((singles[0] | singles[1] | singles[2]) != 0) {
                inline for (0..3) |band| {
                    var mask = singles[band] & all_band_cells;
                    while (mask != 0) {
                        const bit: u5 = @intCast(@ctz(mask));
                        mask &= mask - 1;
                        const bit_mask = @as(u32, 1) << bit;
                        if ((candidates[d][band] & bit_mask) == 0) return .contradiction;
                        if ((assigned.*[band] & bit_mask) != 0) continue;
                        const cell: usize = band * band_cell_count + bit;
                        const dirty = assignCellLocal(candidates, assigned, cell, d);
                        hidden_dirty.* |= dirty;
                        box_dirty.* |= dirty;
                        progress = true;
                    }
                }
            }
        }
    }
    return if (progress) .progress else .done;
}

inline fn drainBoxLine(
    candidates: *[side_length]BandVec,
    hidden_dirty: *u16,
    box_dirty: *u16,
) bool {
    if (box_dirty.* == 0) return false;

    var progress = false;
    inline for (0..side_length) |d| {
        const digit_bit: u16 = @as(u16, 1) << @intCast(d);
        if ((box_dirty.* & digit_bit) != 0) {
            box_dirty.* &= ~digit_bit;
            const prev = candidates[d];
            const next = reduceBoxLineForDigit(prev);
            const diff = (prev ^ next) & all_cells_mask;
            if ((diff[0] | diff[1] | diff[2]) != 0) {
                candidates[d] = next;
                hidden_dirty.* |= digit_bit;
                progress = true;
            }
        }
    }
    return progress;
}

/// Repeatedly propagates forced assignments and locked candidates until fixpoint or contradiction.
pub fn propagate(state: *State) callconv(.c) bool {
    return propagateWithDirty(state, all_digits_mask);
}

fn propagateWithDirty(state: *State, initial_dirty: u16) bool {
    var candidates: [side_length]BandVec = undefined;
    inline for (0..side_length) |d| {
        candidates[d] = state.candidates[d];
    }
    var assigned: BandVec = state.assigned;
    var hidden_dirty: u16 = initial_dirty;
    var box_dirty: u16 = initial_dirty;

    while (true) {
        switch (drainNakedSingles(&candidates, &assigned, &hidden_dirty, &box_dirty)) {
            .progress => continue,
            .contradiction => return false,
            .done => {},
        }
        if ((assigned[0] & assigned[1] & assigned[2] & all_band_cells) == all_band_cells) break;

        switch (drainHiddenSingles(&candidates, &assigned, &hidden_dirty, &box_dirty)) {
            .progress => continue,
            .contradiction => return false,
            .done => {},
        }
        if (drainBoxLine(&candidates, &hidden_dirty, &box_dirty)) continue;
        break;
    }

    inline for (0..side_length) |d| {
        state.candidates[d] = candidates[d];
    }
    state.assigned = assigned;
    return true;
}

fn stepSelectBranchCellBand(
    mask: *u32,
    best_cell: *u8,
    best_score: *u8,
    unassigned: BandVec,
    band_start: u8,
) callconv(.c) bool {
    const band_mask = mask.* & all_band_cells;
    if (band_mask == 0 or band_start > cell_count - band_cell_count) return false;

    const bit: u5 = @intCast(@ctz(band_mask));
    mask.* = band_mask & (band_mask - 1);
    const cell: u8 = band_start + bit;

    const peers = unassigned & ~@as(BandVec, peer_clear_masks[cell]);
    const score: u8 = @intCast(@as(u32, @popCount(peers[0])) + @popCount(peers[1]) + @popCount(peers[2]));
    if (score > best_score.*) {
        best_score.* = score;
        best_cell.* = cell;
    }
    return true;
}

/// Selects an unassigned cell with the fewest remaining candidates, tie-breaking by unassigned peers.
pub fn selectBranchCell(state: *const State) callconv(.c) u8 {
    const min_mask = scanMinCandidates(state);
    const first = findFirstCell(min_mask);
    if (first == cell_count) return cell_count;

    const b0 = min_mask[0] & all_band_cells;
    const b1 = min_mask[1] & all_band_cells;
    const b2 = min_mask[2] & all_band_cells;
    if ((@as(u32, @popCount(b0)) + @popCount(b1) + @popCount(b2)) == 1) return first;

    const assigned: BandVec = state.assigned;
    const unassigned = ~assigned & all_cells_mask;
    var best_cell: u8 = first;
    var best_score: u8 = 0;

    inline for (0..3) |band| {
        var mask = min_mask[band] & all_band_cells;
        if (mask != 0) {
            for (0..8) |_| {
                if (!stepSelectBranchCellBand(
                    &mask,
                    &best_cell,
                    &best_score,
                    unassigned,
                    @intCast(band * band_cell_count),
                )) break;
            }
        }
    }
    return best_cell;
}

fn maskToDigit(mask: u16) callconv(.c) u8 {
    if (mask == 0) return 0;
    return @as(u8, @intCast(@ctz(mask))) + 1;
}

/// Returns the lowest candidate digit (1 through 9) at `cell`, or `0` if none remain.
pub fn cellDigit(state: *const State, cell: u8) callconv(.c) u8 {
    return maskToDigit(cellCandidates(state, cell));
}

fn extractBand(state: *const State, band: u8, out: *Grid) callconv(.c) void {
    if (band >= 3) return;
    const band_index: usize = band;
    const band_start: usize = band_index * band_cell_count;
    var band_candidates: [side_length]u32 = undefined;
    inline for (0..side_length) |d| {
        band_candidates[d] = state.candidates[d][band_index];
    }
    for (0..band_cell_count) |bit| {
        var mask: u16 = 0;
        inline for (0..side_length) |d| {
            mask |= @as(u16, @intCast(band_candidates[d] & 1)) << @intCast(d);
            band_candidates[d] >>= 1;
        }
        out[band_start + bit] = maskToDigit(mask);
    }
}

/// Extracts each cell's lowest candidate digit (1 through 9, or `0` if empty) into `out`.
pub fn extractSolution(state: *const State, out: *Grid) callconv(.c) void {
    // Initialize out so SAW's compositional band proofs see a defined buffer.
    out.* = @splat(0);
    extractBand(state, 0, out);
    extractBand(state, 1, out);
    extractBand(state, 2, out);
}

/// Initializes `frame.cell` and `frame.remaining` for `frame.state`, returning `false` if solved.
pub fn initFrame(frame: *Frame) callconv(.c) bool {
    const cell = selectBranchCell(&frame.state);
    if (cell == cell_count) return false;
    frame.cell = cell;
    frame.remaining = cellCandidates(&frame.state, cell);
    return true;
}

/// Pops the lowest untried candidate from `frame`, copies its state to `child`, and assigns it.
pub fn nextBranch(frame: *Frame, child: *State) callconv(.c) bool {
    if (frame.remaining == 0) return false;
    const digit: u8 = @as(u8, @intCast(@ctz(frame.remaining))) + 1;
    frame.remaining &= frame.remaining - 1;
    child.* = frame.state;
    return assignCell(child, frame.cell, digit);
}

/// Solves `puzzle`, storing the first solution in `out` and returning up to `limit` solutions found.
pub fn solve(puzzle: *const Grid, limit: u8, out: *Grid) callconv(.c) u8 {
    if (limit == 0) return 0;

    var stack: [cell_count + 1]Frame = undefined;
    var frame_dirty: [cell_count + 1]u16 = undefined;
    if (!initState(puzzle, &stack[0].state)) return 0;
    if (!propagate(&stack[0].state)) return 0;

    if (!initFrame(&stack[0])) {
        extractSolution(&stack[0].state, out);
        return 1;
    }
    frame_dirty[0] = stack[0].remaining;

    var depth: usize = 1;
    var count: u8 = 0;

    while (depth > 0) {
        if (!nextBranch(&stack[depth - 1], &stack[depth].state)) {
            depth -= 1;
            continue;
        }
        if (!propagateWithDirty(&stack[depth].state, frame_dirty[depth - 1])) continue;
        if (!initFrame(&stack[depth])) {
            if (count == 0) extractSolution(&stack[depth].state, out);
            count += 1;
            if (count >= limit) return count;
            continue;
        }
        frame_dirty[depth] = stack[depth].remaining;
        depth += 1;
    }

    return count;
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

test "initState initializes valid puzzles and rejects conflicting clues" {
    var state: State = undefined;
    try std.testing.expect(initState(&kernels.test_valid_solution, &state));
    try std.testing.expectEqual(@as([4]u32, all_cells_mask), state.assigned);

    var conflicting_puzzle: Grid = @splat(0);
    conflicting_puzzle[0] = 5;
    conflicting_puzzle[1] = 5;
    try std.testing.expect(!initState(&conflicting_puzzle, &state));

    var invalid_clue: Grid = @splat(0);
    invalid_clue[0] = 10;
    try std.testing.expect(!initState(&invalid_clue, &state));
}

test "propagateNakedSingles solves forced cells and detects contradictions" {
    var puzzle = kernels.test_valid_solution;
    puzzle[0] = 0;
    puzzle[1] = 0;

    var state: State = undefined;
    try std.testing.expect(initState(&puzzle, &state));
    try std.testing.expect(propagateNakedSingles(&state));
    try std.testing.expectEqual(@as([4]u32, all_cells_mask), state.assigned);
    try std.testing.expectEqual(@as(u16, 1 << (kernels.test_valid_solution[0] - 1)), cellCandidates(&state, 0));
    try std.testing.expectEqual(@as(u16, 1 << (kernels.test_valid_solution[1] - 1)), cellCandidates(&state, 1));
    try std.testing.expectEqual(StepStatus.done, stepNakedSingle(&state));

    state.candidates[kernels.test_valid_solution[0] - 1][0] &= ~@as(u32, 1);
    try std.testing.expectEqual(StepStatus.contradiction, stepNakedSingle(&state));
    try std.testing.expect(!propagateNakedSingles(&state));
}

test "propagateHiddenSingles assigns hidden singles and detects contradictions" {
    var state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };
    // Leave digit 1 only in cell 0 of row 0 while cell 0 still has all 9 candidates.
    state.candidates[0][0] &= ~@as(u32, 0x1FE);

    try std.testing.expectEqual(StepStatus.done, stepNakedSingle(&state));
    try std.testing.expectEqual(StepStatus.progress, stepHiddenSingle(&state));
    try std.testing.expectEqual(@as(u16, 1 << 0), cellCandidates(&state, 0));
    try std.testing.expect(propagateHiddenSingles(&state));

    state.candidates[0][0] &= ~@as(u32, 1);
    try std.testing.expectEqual(StepStatus.contradiction, stepHiddenSingle(&state));
    try std.testing.expect(!propagateHiddenSingles(&state));
}

test "stepBoxLine eliminates locked candidates and reports completion or contradiction" {
    var state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };
    try std.testing.expectEqual(StepStatus.done, stepBoxLine(&state));

    // Confine digit 1 in box 0 to row 0 (cells 0 and 1); locked candidates clear cells 3..8 of row 0.
    state.candidates[0][0] &= ~@as(u32, (1 << 2) | (7 << 9) | (7 << 18));
    try std.testing.expectEqual(StepStatus.progress, stepBoxLine(&state));
    try std.testing.expectEqual(@as(u32, 0), state.candidates[0][0] & 0x1F8);
    try std.testing.expectEqual(StepStatus.done, stepBoxLine(&state));

    // Clear all candidates of cell 0 to trigger a contradiction.
    for (0..side_length) |d| {
        state.candidates[d][0] &= ~@as(u32, 1);
    }
    try std.testing.expectEqual(StepStatus.contradiction, stepBoxLine(&state));
}

test "propagate cascades locked candidates into singles until fixpoint" {
    const box_0_bits: u32 = 0x001C_0E07;
    const box_1_bits: u32 = box_0_bits << 3;
    var state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };
    // Confining box 0 to row 0 clears cell 3, leaving cell 12 as a hidden single in box 1.
    state.candidates[0][0] = (1 << 0) | (1 << 1) | (1 << 3) | (1 << 12) | (all_band_cells & ~box_0_bits & ~box_1_bits);

    try std.testing.expect(propagate(&state));
    try std.testing.expectEqual(@as(u16, 1 << 0), cellCandidates(&state, 12));
    try std.testing.expectEqual(@as(u32, 1 << 12), state.assigned[0] & (1 << 12));
    try std.testing.expectEqual(StepStatus.done, stepPropagate(&state));

    state.candidates[0][0] &= ~@as(u32, 1 << 12);
    try std.testing.expectEqual(StepStatus.contradiction, stepPropagate(&state));
    try std.testing.expect(!propagate(&state));
}

test "selectBranchCell chooses the minimum candidate unassigned cell or cell_count" {
    var state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };
    try std.testing.expectEqual(@as(u8, 0), selectBranchCell(&state));

    for (3..side_length) |d| {
        state.candidates[d][1] &= ~@as(u32, 1 << 4);
    }
    try std.testing.expectEqual(@as(u8, 31), selectBranchCell(&state));

    // When two cells tie on minimum candidate count, prefer the one with more unassigned peers.
    var tied_state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };
    try std.testing.expect(assignCell(&tied_state, 1, 9));
    for (2..side_length) |d| {
        tied_state.candidates[d][0] &= ~@as(u32, 1 << 0);
        tied_state.candidates[d][1] &= ~@as(u32, 1 << 13);
    }
    try std.testing.expectEqual(@as(u8, 40), selectBranchCell(&tied_state));

    state.assigned = all_cells_mask;
    try std.testing.expectEqual(@as(u8, cell_count), selectBranchCell(&state));
}

test "cellDigit and extractSolution recover solved grids and report empty cells" {
    var state: State = undefined;
    try std.testing.expect(initState(&kernels.test_valid_solution, &state));

    var extracted: Grid = undefined;
    extractSolution(&state, &extracted);
    try std.testing.expectEqual(kernels.test_valid_solution, extracted);
    try std.testing.expect(isValidSolution(&kernels.test_valid_solution, &extracted));
    try std.testing.expectEqual(@as(u8, 0), cellDigit(&state, cell_count));

    // Clearing all candidates of cell 0 yields 0 for that cell.
    for (0..side_length) |d| {
        state.candidates[d][0] &= ~@as(u32, 1);
    }
    try std.testing.expectEqual(@as(u8, 0), cellDigit(&state, 0));
    extractSolution(&state, &extracted);
    try std.testing.expectEqual(@as(u8, 0), extracted[0]);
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
}
