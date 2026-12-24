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
// Skip locked-candidate scans on dense roots and endgame branch states dominated by bivalue search.
pub const root_box_line_max_assigned: u8 = 29;
pub const branch_box_line_min_unassigned: u8 = 32;
pub const propagate_ok: u8 = 0xFF;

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

inline fn hasAnyBit(v: BandVec) bool {
    const words: @Vector(2, u64) = @bitCast(v);
    return (words[0] | words[1]) != 0;
}

inline fn countBits(mask: BandVec) u8 {
    const words: @Vector(2, u64) = @bitCast(mask);
    return @as(u8, @popCount(words[0])) + @popCount(words[1]);
}

inline fn drainNakedSingles(
    candidates: *[side_length]BandVec,
    assigned: *BandVec,
    hidden_dirty: *u16,
    box_dirty: *u16,
    conflict: *u8,
) StepStatus {
    // Pairwise tree reduction halves the critical-path latency of one/two.
    const o01 = candidates[0] | candidates[1];
    const t01 = candidates[0] & candidates[1];
    const o23 = candidates[2] | candidates[3];
    const t23 = candidates[2] & candidates[3];
    const o45 = candidates[4] | candidates[5];
    const t45 = candidates[4] & candidates[5];
    const o67 = candidates[6] | candidates[7];
    const t67 = candidates[6] & candidates[7];

    const o03 = o01 | o23;
    const t03 = t01 | t23 | (o01 & o23);
    const o47 = o45 | o67;
    const t47 = t45 | t67 | (o45 & o67);

    const o07 = o03 | o47;
    const t07 = t03 | t47 | (o03 & o47);

    const one = o07 | candidates[8];
    const two = t07 | (o07 & candidates[8]);

    const empty = all_cells_mask & ~one;
    if (hasAnyBit(empty)) {
        conflict.* = kernels.findFirstCell(empty);
        return .contradiction;
    }

    const unassigned = ~assigned.* & all_cells_mask;
    const singles = one & ~two & unassigned;
    if (!hasAnyBit(singles)) return .done;

    assigned.* |= singles;
    inline for (0..side_length) |d| {
        const digit_singles = singles & candidates[d];
        const words: @Vector(2, u64) = @bitCast(digit_singles);
        var low_bands = words[0];
        var band_2: u32 = @truncate(words[1]);
        if ((low_bands | band_2) != 0) {
            const digit_bit: u16 = @as(u16, 1) << @intCast(d);
            while (low_bands != 0) {
                const bit: u6 = @intCast(@ctz(low_bands));
                low_bands &= low_bands - 1;
                const digit_words: @Vector(2, u64) = @bitCast(candidates[d]);
                if ((digit_words[0] & (@as(u64, 1) << bit)) == 0) {
                    conflict.* = @intCast(@as(usize, bit) - (@as(usize, bit >> 5) * 5));
                    return .contradiction;
                }
                // Band 0 occupies bits 0..26 and band 1 occupies bits 32..58 (5-bit gap).
                const cell: usize = @as(usize, bit) - (@as(usize, bit >> 5) * 5);
                candidates[d] &= state_mod.peer_clear_masks[cell];
            }
            while (band_2 != 0) {
                const bit: u5 = @intCast(@ctz(band_2));
                band_2 &= band_2 - 1;
                if ((candidates[d][2] & (@as(u32, 1) << bit)) == 0) {
                    conflict.* = @intCast(2 * band_cell_count + @as(usize, bit));
                    return .contradiction;
                }
                candidates[d] &= state_mod.peer_clear_masks[2 * band_cell_count + @as(usize, bit)];
            }
            hidden_dirty.* |= digit_bit;
            box_dirty.* |= digit_bit;
        }
    }
    return .progress;
}

// Constant-index switches keep all nine candidate vectors in registers without a stack array.
inline fn digitCandidates(candidates: *const [side_length]BandVec, digit_index: usize) BandVec {
    return switch (digit_index) {
        0 => candidates[0],
        1 => candidates[1],
        2 => candidates[2],
        3 => candidates[3],
        4 => candidates[4],
        5 => candidates[5],
        6 => candidates[6],
        7 => candidates[7],
        else => candidates[8],
    };
}

inline fn setDigitCandidates(
    candidates: *[side_length]BandVec,
    digit_index: usize,
    value: BandVec,
) void {
    switch (digit_index) {
        0 => candidates[0] = value,
        1 => candidates[1] = value,
        2 => candidates[2] = value,
        3 => candidates[3] = value,
        4 => candidates[4] = value,
        5 => candidates[5] = value,
        6 => candidates[6] = value,
        7 => candidates[7] = value,
        else => candidates[8] = value,
    }
}

inline fn assignHiddenSingle(
    candidates: *[side_length]BandVec,
    assigned: *BandVec,
    hidden_dirty: *u16,
    box_dirty: *u16,
    cell: usize,
    digit_index: usize,
    bit_mask: anytype,
) void {
    const cell_vec: BandVec = state_mod.cell_masks[cell];
    const peer_clear_vec: BandVec = state_mod.peer_clear_masks[cell];
    const clear_cell = ~cell_vec;
    var dirty: u16 = @as(u16, 1) << @intCast(digit_index);
    inline for (0..side_length) |other_digit| {
        const is_target: @Vector(4, bool) = @splat(other_digit == digit_index);
        if (other_digit != digit_index) {
            const had_candidate = if (@TypeOf(bit_mask) == u64) blk: {
                const other_words: @Vector(2, u64) = @bitCast(candidates[other_digit]);
                break :blk (other_words[0] & bit_mask) != 0;
            } else (candidates[other_digit][2] & bit_mask) != 0;
            dirty |= @as(u16, @intFromBool(had_candidate)) << @intCast(other_digit);
        }
        candidates[other_digit] &= @select(u32, is_target, peer_clear_vec, clear_cell);
    }
    assigned.* |= cell_vec;
    hidden_dirty.* |= dirty;
    box_dirty.* |= dirty;
}

inline fn drainHiddenSingles(
    candidates: *[side_length]BandVec,
    assigned: *BandVec,
    hidden_dirty: *u16,
    box_dirty: *u16,
    conflict: *u8,
) StepStatus {
    var progress = false;
    while (hidden_dirty.* != 0) {
        const d: usize = @ctz(hidden_dirty.*);
        hidden_dirty.* &= hidden_dirty.* - 1;
        const cand_d = digitCandidates(candidates, d);
        if (kernels.hasDigitHouseContradiction(cand_d)) {
            conflict.* = @intCast(cell_count + d);
            return .contradiction;
        }
        const singles = kernels.scanHiddenSinglesForDigit(cand_d, assigned.*);
        const words: @Vector(2, u64) = @bitCast(singles);
        var low_bands = words[0];
        var band_2: u32 = @truncate(words[1]);
        if ((low_bands | band_2) != 0) {
            while (low_bands != 0) {
                const bit: u6 = @intCast(@ctz(low_bands));
                low_bands &= low_bands - 1;
                const bit_mask: u64 = @as(u64, 1) << bit;
                const digit_words: @Vector(2, u64) = @bitCast(digitCandidates(candidates, d));
                if ((digit_words[0] & bit_mask) == 0) {
                    conflict.* = @intCast(cell_count + d);
                    return .contradiction;
                }
                const assigned_words: @Vector(2, u64) = @bitCast(assigned.*);
                if ((assigned_words[0] & bit_mask) != 0) continue;
                const cell: usize = @as(usize, bit) - (@as(usize, bit >> 5) * 5);
                assignHiddenSingle(candidates, assigned, hidden_dirty, box_dirty, cell, d, bit_mask);
                progress = true;
            }
            while (band_2 != 0) {
                const bit: u5 = @intCast(@ctz(band_2));
                band_2 &= band_2 - 1;
                const bit_mask: u32 = @as(u32, 1) << bit;
                if ((digitCandidates(candidates, d)[2] & bit_mask) == 0) {
                    conflict.* = @intCast(cell_count + d);
                    return .contradiction;
                }
                if ((assigned.*[2] & bit_mask) != 0) continue;
                const cell: usize = 2 * band_cell_count + @as(usize, bit);
                assignHiddenSingle(candidates, assigned, hidden_dirty, box_dirty, cell, d, bit_mask);
                progress = true;
            }
            if (progress) break;
        }
    }
    return if (progress) .progress else .done;
}

inline fn drainBoxLine(
    candidates: *[side_length]BandVec,
    hidden_dirty: *u16,
    box_dirty: *u16,
) bool {
    var progress = false;
    while (box_dirty.* != 0) {
        const d: usize = @ctz(box_dirty.*);
        box_dirty.* &= box_dirty.* - 1;
        const prev = digitCandidates(candidates, d);
        const next = kernels.reduceBoxLineForDigit(prev);
        if (hasAnyBit((prev ^ next) & all_cells_mask)) {
            setDigitCandidates(candidates, d, next);
            hidden_dirty.* |= @as(u16, 1) << @intCast(d);
            progress = true;
        }
    }
    return progress;
}

fn propagateState(
    initial_candidates: [side_length]BandVec,
    initial_assigned: BandVec,
    destination: *State,
    initial_dirty: u16,
    min_box_unassigned: u8,
) u8 {
    var candidates = initial_candidates;
    var assigned = initial_assigned;
    var hidden_dirty: u16 = initial_dirty;
    var box_dirty: u16 = initial_dirty;
    var conflict: u8 = propagate_ok;

    while (true) {
        switch (drainNakedSingles(&candidates, &assigned, &hidden_dirty, &box_dirty, &conflict)) {
            .progress => continue,
            .contradiction => return conflict,
            .done => {},
        }
        if ((assigned[0] & assigned[1] & assigned[2] & all_band_cells) == all_band_cells) break;

        switch (drainHiddenSingles(&candidates, &assigned, &hidden_dirty, &box_dirty, &conflict)) {
            .progress => continue,
            .contradiction => return conflict,
            .done => {},
        }
        if (box_dirty == 0) break;
        if (min_box_unassigned > 0 and countBits(assigned) > cell_count - min_box_unassigned) break;
        if (drainBoxLine(&candidates, &hidden_dirty, &box_dirty)) continue;
        break;
    }

    inline for (0..side_length) |d| {
        destination.candidates[d] = candidates[d];
    }
    destination.assigned = assigned;
    return propagate_ok;
}

/// Repeatedly propagates forced assignments and locked candidates until fixpoint or contradiction.
pub fn propagate(state: *State) callconv(.c) bool {
    return propagateWithDirty(state, all_digits_mask);
}

/// Propagates forced assignments and locked candidates starting from a 9-bit dirty digit mask.
pub fn propagateWithDirty(state: *State, initial_dirty: u16) bool {
    const min_box: u8 = if (countBits(state.assigned) > root_box_line_max_assigned) cell_count else 0;
    return propagateWithDirtyMin(state, initial_dirty, min_box);
}

/// Propagates from a 9-bit dirty digit mask with an explicit locked-candidate unassigned cutoff.
pub fn propagateWithDirtyMin(state: *State, initial_dirty: u16, min_box_unassigned: u8) bool {
    return propagateWithDirtyConflict(state, initial_dirty, min_box_unassigned) == propagate_ok;
}

/// Propagates from a 9-bit dirty digit mask, returning `propagate_ok` or the contradicting cell or digit.
pub fn propagateWithDirtyConflict(state: *State, initial_dirty: u16, min_box_unassigned: u8) u8 {
    var candidates: [side_length]BandVec = undefined;
    inline for (0..side_length) |d| {
        candidates[d] = state.candidates[d];
    }
    return propagateState(candidates, state.assigned, state, initial_dirty, min_box_unassigned);
}

/// Assigns `digit_index` at `cell` from `source` in registers and propagates, writing `destination` only on success.
pub fn propagateAfterAssign(
    source: *const State,
    destination: *State,
    cell: usize,
    digit_index: usize,
    initial_dirty: u16,
    min_box_unassigned: u8,
) bool {
    return propagateAfterAssignConflict(source, destination, cell, digit_index, initial_dirty, min_box_unassigned) == propagate_ok;
}

/// Assigns `digit_index` at `cell` and propagates, returning `propagate_ok` or the contradicting cell or digit.
pub fn propagateAfterAssignConflict(
    source: *const State,
    destination: *State,
    cell: usize,
    digit_index: usize,
    initial_dirty: u16,
    min_box_unassigned: u8,
) u8 {
    const cell_vec: BandVec = state_mod.cell_masks[cell];
    const peer_clear_vec: BandVec = state_mod.peer_clear_masks[cell];
    const clear_cell = ~cell_vec;

    var candidates: [side_length]BandVec = undefined;
    inline for (0..side_length) |d| {
        const current: BandVec = source.candidates[d];
        if (d == digit_index) {
            if (!hasAnyBit(current & cell_vec)) return @intCast(cell);
            candidates[d] = current & peer_clear_vec;
        } else {
            candidates[d] = current & clear_cell;
        }
    }
    const assigned: BandVec = @as(BandVec, source.assigned) | cell_vec;
    return propagateState(candidates, assigned, destination, initial_dirty, min_box_unassigned);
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

test "propagateAfterAssign propagates into destination and leaves it unchanged on contradiction" {
    var puzzle = kernels.test_valid_solution;
    puzzle[0] = 0;
    puzzle[1] = 0;

    var source: State = undefined;
    try std.testing.expect(state_mod.initState(&puzzle, &source));

    const wrong_digit_index: usize = if (kernels.test_valid_solution[0] == 1) 1 else 0;
    const sentinel: State = .{
        .candidates = @splat(@as([4]u32, .{ 0xDEAD, 0, 0, 0 })),
        .assigned = @splat(0xBEEF),
    };
    var destination = sentinel;
    try std.testing.expect(!propagateAfterAssign(&source, &destination, 0, wrong_digit_index, all_digits_mask, branch_box_line_min_unassigned));
    try std.testing.expectEqual(sentinel, destination);

    const right_digit_index: usize = kernels.test_valid_solution[0] - 1;
    try std.testing.expect(propagateAfterAssign(&source, &destination, 0, right_digit_index, all_digits_mask, branch_box_line_min_unassigned));
    try std.testing.expectEqual(@as([4]u32, all_cells_mask), destination.assigned);
    try std.testing.expectEqual(@as(u16, 1 << (kernels.test_valid_solution[1] - 1)), kernels.cellCandidates(&destination, 1));

    // In-place propagation when source and destination alias.
    try std.testing.expect(propagateAfterAssign(&source, &source, 0, right_digit_index, all_digits_mask, branch_box_line_min_unassigned));
    try std.testing.expectEqual(destination, source);
}

test "propagateAfterAssignConflict reports cell and digit contradictions" {
    var puzzle = kernels.test_valid_solution;
    puzzle[0] = 0;
    puzzle[1] = 0;

    var source: State = undefined;
    try std.testing.expect(state_mod.initState(&puzzle, &source));

    const wrong_digit_index: usize = if (kernels.test_valid_solution[0] == 1) 1 else 0;
    var destination: State = undefined;
    const conflict = propagateAfterAssignConflict(&source, &destination, 0, wrong_digit_index, all_digits_mask, branch_box_line_min_unassigned);
    try std.testing.expect(conflict < cell_count + side_length);

    const right_digit_index: usize = kernels.test_valid_solution[0] - 1;
    try std.testing.expectEqual(
        propagate_ok,
        propagateAfterAssignConflict(&source, &destination, 0, right_digit_index, all_digits_mask, branch_box_line_min_unassigned),
    );
}
