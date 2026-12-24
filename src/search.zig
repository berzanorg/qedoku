const std = @import("std");
const kernels = @import("kernels.zig");
const state_mod = @import("state.zig");
const propagate_mod = @import("propagate.zig");

const side_length = kernels.side_length;
const cell_count = kernels.cell_count;
const band_cell_count = kernels.band_cell_count;
const Grid = kernels.Grid;
const BandVec = kernels.BandVec;
const all_band_cells = kernels.all_band_cells;
const all_cells_mask = kernels.all_cells_mask;
const State = kernels.State;

pub const Frame = extern struct {
    state: State,
    remaining: u16,
    cell: u8,
};

inline fn hasAnyBit(mask: BandVec) bool {
    const words: @Vector(2, u64) = @bitCast(mask);
    return (words[0] | words[1]) != 0;
}

fn countBandBits(mask: BandVec) callconv(.c) u8 {
    const words: @Vector(2, u64) = @bitCast(mask & all_cells_mask);
    return @as(u8, @popCount(words[0])) + @popCount(words[1]);
}

inline fn allCellsAssigned(state: *const State) bool {
    return (state.assigned[0] & state.assigned[1] & state.assigned[2] & all_band_cells) == all_band_cells;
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

    const peers = unassigned & ~@as(BandVec, state_mod.peer_clear_masks[cell]);
    const score = countBandBits(peers);
    if (score > best_score.*) {
        best_score.* = score;
        best_cell.* = cell;
    }
    return true;
}

fn bandCellCandidates(state: *const State, band: u8, bit: u8) callconv(.c) u16 {
    if (band >= 3 or bit >= band_cell_count) return 0;
    const band_index: usize = band;
    const bit_mask: u32 = @as(u32, 1) << @intCast(bit);
    var cands: u16 = 0;
    inline for (0..side_length) |d| {
        const present: u16 = @intFromBool((state.candidates[d][band_index] & bit_mask) != 0);
        cands |= present << @intCast(d);
    }
    return cands;
}

fn scoreBivaluePeers(c01: BandVec, bivalue: BandVec, cell: u8) callconv(.c) u8 {
    if (cell >= cell_count) return 0;
    const peers = c01 & ~@as(BandVec, state_mod.peer_clear_masks[cell]);
    return countBandBits(peers & bivalue) *% 3 +% countBandBits(peers);
}

fn stepSelectBivalueBand(
    mask: *u32,
    best_cell: *u8,
    best_score: *u8,
    state: *const State,
    bivalue: BandVec,
    band: u8,
) callconv(.c) bool {
    const band_mask = mask.* & all_band_cells;
    if (band_mask == 0 or band >= 3) return false;

    const bit: u5 = @intCast(@ctz(band_mask));
    mask.* = band_mask & (band_mask - 1);
    const cell: u8 = band * band_cell_count + bit;

    const cands = bandCellCandidates(state, band, bit);
    const rem = cands & (cands -% 1);
    if (cands == 0 or rem == 0) return true;
    const d0: usize = @ctz(cands);
    const d1: usize = @ctz(rem);
    if (d0 >= side_length or d1 >= side_length) return true;

    const c01: BandVec = @as(BandVec, state.candidates[d0]) | @as(BandVec, state.candidates[d1]);
    const score = scoreBivaluePeers(c01, bivalue, cell);
    if (score > best_score.*) {
        best_score.* = score;
        best_cell.* = cell;
    }
    return true;
}

/// Selects an unassigned cell with the fewest remaining candidates, scoring bivalue cells by naked-single triggers.
pub fn selectBranchCell(state: *const State) callconv(.c) u8 {
    const bivalue = kernels.scanBivalue(state);
    const has_bivalue = hasAnyBit(bivalue & all_cells_mask);
    const min_mask = if (has_bivalue)
        bivalue
    else
        kernels.scanMinCandidates(state);
    const first = kernels.findFirstCell(min_mask);
    if (first == cell_count) return cell_count;

    if (countBandBits(min_mask) == 1) return first;

    var best_cell: u8 = first;
    var best_score: u8 = 0;

    if (has_bivalue) {
        inline for (0..3) |band| {
            var mask = min_mask[band] & all_band_cells;
            if (mask != 0) {
                for (0..3) |_| {
                    if (!stepSelectBivalueBand(
                        &mask,
                        &best_cell,
                        &best_score,
                        state,
                        bivalue,
                        @intCast(band),
                    )) break;
                }
            }
        }
        return best_cell;
    }

    const assigned: BandVec = state.assigned;
    const unassigned = ~assigned & all_cells_mask;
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

/// Initializes `frame.cell` and `frame.remaining` for `frame.state`, returning `false` if solved.
pub fn initFrame(frame: *Frame) callconv(.c) bool {
    const cell = selectBranchCell(&frame.state);
    if (cell == cell_count) return false;
    frame.cell = cell;
    frame.remaining = kernels.cellCandidates(&frame.state, cell);
    return true;
}

// Fast frame initialization for dense puzzles skips peer scoring when a bivalue cell exists.
fn initFrameFast(frame: *Frame) callconv(.c) bool {
    const bivalue = kernels.scanBivalue(&frame.state);
    const cell = if (hasAnyBit(bivalue & all_cells_mask))
        kernels.findFirstCell(bivalue)
    else
        selectBranchCell(&frame.state);
    if (cell == cell_count) return false;
    frame.cell = cell;
    frame.remaining = kernels.cellCandidates(&frame.state, cell);
    return true;
}

/// Pops the lowest untried candidate from `frame`, copies its state to `child`, and assigns it.
pub fn nextBranch(frame: *Frame, child: *State) callconv(.c) bool {
    if (frame.remaining == 0) return false;
    const digit: u8 = @as(u8, @intCast(@ctz(frame.remaining))) + 1;
    frame.remaining &= frame.remaining - 1;
    child.* = frame.state;
    return state_mod.assignCell(child, frame.cell, digit);
}

/// Solves `puzzle`, storing the first solution in `out` and returning up to `limit` solutions found.
pub fn solve(puzzle: *const Grid, limit: u8, out: *Grid) callconv(.c) u8 {
    if (limit == 0) return 0;

    var stack: [cell_count + 1]Frame = undefined;
    var frame_dirty: [cell_count + 1]u16 = undefined;
    if (!state_mod.initState(puzzle, &stack[0].state)) return 0;
    const is_dense = countBandBits(stack[0].state.assigned) > propagate_mod.root_box_line_max_assigned;
    const branch_min_box: u8 = if (is_dense)
        cell_count
    else
        propagate_mod.branch_box_line_min_unassigned;
    if (!propagate_mod.propagate(&stack[0].state)) return 0;

    const root_has_frame = if (allCellsAssigned(&stack[0].state))
        false
    else if (is_dense)
        initFrameFast(&stack[0])
    else
        initFrame(&stack[0]);
    if (!root_has_frame) {
        state_mod.extractSolution(&stack[0].state, out);
        return 1;
    }
    frame_dirty[0] = stack[0].remaining;

    var depth: usize = 1;
    var count: u8 = 0;

    while (depth > 0) {
        const parent = &stack[depth - 1];
        const remaining = parent.remaining;
        if (remaining == 0) {
            depth -= 1;
            continue;
        }
        const digit_index: usize = @ctz(remaining);
        const next_remaining = remaining & (remaining - 1);
        parent.remaining = next_remaining;
        const cell: usize = parent.cell;
        const dirty = frame_dirty[depth - 1];

        // Overwrite the parent frame in place on its final branch to avoid extra copies.
        const is_last_branch = next_remaining == 0;
        const target_index = if (is_last_branch) depth - 1 else depth;
        const target = &stack[target_index];
        if (!propagate_mod.propagateAfterAssign(
            &parent.state,
            &target.state,
            cell,
            digit_index,
            dirty,
            branch_min_box,
        )) {
            if (is_last_branch) depth -= 1;
            continue;
        }
        const target_has_frame = if (allCellsAssigned(&target.state))
            false
        else if (is_dense)
            initFrameFast(target)
        else
            initFrame(target);
        if (!target_has_frame) {
            if (count == 0) state_mod.extractSolution(&target.state, out);
            count += 1;
            if (count >= limit) return count;
            if (is_last_branch) depth -= 1;
            continue;
        }
        frame_dirty[target_index] = target.remaining;
        depth = target_index + 1;
    }

    return count;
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
    try std.testing.expect(state_mod.assignCell(&tied_state, 1, 9));
    for (2..side_length) |d| {
        tied_state.candidates[d][0] &= ~@as(u32, 1 << 0);
        tied_state.candidates[d][1] &= ~@as(u32, 1 << 13);
    }
    try std.testing.expectEqual(@as(u8, 40), selectBranchCell(&tied_state));

    // A bivalue cell sharing a candidate with a bivalue peer beats one without.
    var trigger_state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };
    for (2..side_length) |d| {
        trigger_state.candidates[d][0] &= ~@as(u32, (1 << 0) | (1 << 1));
        trigger_state.candidates[d][1] &= ~@as(u32, 1 << 13);
    }
    try std.testing.expectEqual(@as(u8, 0), selectBranchCell(&trigger_state));

    state.assigned = all_cells_mask;
    try std.testing.expectEqual(@as(u8, cell_count), selectBranchCell(&state));
}
