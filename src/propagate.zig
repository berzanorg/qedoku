const std = @import("std");
const kernels = @import("kernels.zig");
const state_mod = @import("state.zig");

const side_length = kernels.side_length;
const cell_count = kernels.cell_count;
const band_cell_count = kernels.band_cell_count;
const BandVec = kernels.BandVec;
const all_band_cells = kernels.all_band_cells;
const all_cells_mask = kernels.all_cells_mask;
const State = kernels.State;
const StepStatus = kernels.StepStatus;

const all_digits_mask: u16 = 0x1FF;

/// Assigns one unassigned naked single, reporting progress, completion, or contradiction.
pub fn stepNakedSingle(state: *State) callconv(.c) StepStatus {
    if (kernels.hasContradiction(state)) return .contradiction;

    const singles = kernels.scanNakedSingles(state);
    const cell = kernels.findFirstCell(singles);
    if (cell == cell_count) return .done;

    const mask = kernels.cellCandidates(state, cell);
    if (mask == 0) return .contradiction;
    const digit: u8 = @as(u8, @intCast(@ctz(mask))) + 1;
    if (!state_mod.assignCell(state, cell, digit)) return .contradiction;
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
    const singles = kernels.scanHiddenSinglesForDigit(candidates, assigned);
    const cell = kernels.findFirstCell(singles);
    if (cell == cell_count) return .done;
    if (!state_mod.assignCell(state, cell, digit)) return .contradiction;
    return .progress;
}

/// Assigns one unassigned hidden single, reporting progress, completion, or contradiction.
pub fn stepHiddenSingle(state: *State) callconv(.c) StepStatus {
    if (kernels.hasContradiction(state)) return .contradiction;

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
    const next = kernels.reduceBoxLineForDigit(prev);
    state.candidates[digit_index] = next;

    const diff = (prev ^ next) & all_cells_mask;
    return changed or ((diff[0] | diff[1] | diff[2]) != 0);
}

/// Eliminates locked candidates across all digits, reporting progress, completion, or contradiction.
pub fn stepBoxLine(state: *State) callconv(.c) StepStatus {
    if (kernels.hasContradiction(state)) return .contradiction;

    var changed = false;
    for (0..side_length) |d| {
        changed = applyBoxLineDigit(changed, state, @intCast(d + 1));
    }

    if (!changed) return .done;
    if (kernels.hasContradiction(state)) return .contradiction;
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

// Naked singles already have 0 in every other digit's bitboard, so only digit_index changes.
inline fn assignNakedSingleLocal(
    candidates: *[side_length]BandVec,
    assigned: *BandVec,
    cell: usize,
    digit_index: usize,
) u16 {
    const cell_vec: BandVec = state_mod.cell_masks[cell];
    const peer_clear_vec: BandVec = state_mod.peer_clear_masks[cell];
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
    const cell_vec: BandVec = state_mod.cell_masks[cell];
    const peer_clear_vec: BandVec = state_mod.peer_clear_masks[cell];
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
            const singles = kernels.scanHiddenSinglesForDigit(candidates[d], assigned.*);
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
            const next = kernels.reduceBoxLineForDigit(prev);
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

/// Propagates forced assignments and locked candidates starting from a 9-bit dirty digit mask.
pub fn propagateWithDirty(state: *State, initial_dirty: u16) bool {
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

test "propagateNakedSingles solves forced cells and detects contradictions" {
    var puzzle = kernels.test_valid_solution;
    puzzle[0] = 0;
    puzzle[1] = 0;

    var state: State = undefined;
    try std.testing.expect(state_mod.initState(&puzzle, &state));
    try std.testing.expect(propagateNakedSingles(&state));
    try std.testing.expectEqual(@as([4]u32, all_cells_mask), state.assigned);
    try std.testing.expectEqual(@as(u16, 1 << (kernels.test_valid_solution[0] - 1)), kernels.cellCandidates(&state, 0));
    try std.testing.expectEqual(@as(u16, 1 << (kernels.test_valid_solution[1] - 1)), kernels.cellCandidates(&state, 1));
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
    try std.testing.expectEqual(@as(u16, 1 << 0), kernels.cellCandidates(&state, 0));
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
    try std.testing.expectEqual(@as(u16, 1 << 0), kernels.cellCandidates(&state, 12));
    try std.testing.expectEqual(@as(u32, 1 << 12), state.assigned[0] & (1 << 12));
    try std.testing.expectEqual(StepStatus.done, stepPropagate(&state));

    state.candidates[0][0] &= ~@as(u32, 1 << 12);
    try std.testing.expectEqual(StepStatus.contradiction, stepPropagate(&state));
    try std.testing.expect(!propagate(&state));
}
