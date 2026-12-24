const std = @import("std");
const kernels = @import("kernels.zig");

const side_length = kernels.side_length;
const cell_count = kernels.cell_count;
const band_cell_count = kernels.band_cell_count;
const Grid = kernels.Grid;
const BandVec = kernels.BandVec;
const all_cells_mask = kernels.all_cells_mask;
const State = kernels.State;

pub const cell_masks: [cell_count][4]u32 align(16) = blk: {
    var masks: [cell_count][4]u32 = undefined;
    for (0..cell_count) |cell| {
        var mask: [4]u32 = @splat(0);
        mask[cell / band_cell_count] = @as(u32, 1) << @intCast(cell % band_cell_count);
        masks[cell] = mask;
    }
    break :blk masks;
};

pub const peer_clear_masks: [cell_count][4]u32 align(16) = blk: {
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
    return kernels.assignCellMasked(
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

fn applyClueBatch(
    ok: bool,
    candidates: *[side_length][4]u32,
    placed: *[side_length][4]u32,
    cell: u8,
    clue: u8,
) callconv(.c) bool {
    if (!ok) return false;
    if (clue == 0) return true;
    if (clue > side_length or cell >= cell_count) return false;
    const d: usize = clue - 1;
    const cell_vec: BandVec = cell_masks[cell];
    const cur: BandVec = candidates[d];
    const masked = cur & cell_vec;
    if ((masked[0] | masked[1] | masked[2]) == 0) return false;
    candidates[d] = cur & @as(BandVec, peer_clear_masks[cell]);
    placed[d] = @as(BandVec, placed[d]) | cell_vec;
    return true;
}

fn stepInitMask4(
    mask_ptr: *u8,
    ok: *u8,
    candidates: *[side_length][4]u32,
    placed: *[side_length][4]u32,
    puzzle: *const Grid,
    base: u8,
) callconv(.c) bool {
    const mask = mask_ptr.* & 0x0F;
    if (mask == 0 or ok.* == 0 or base > cell_count - 4) return false;
    const offset: u3 = @intCast(@ctz(mask));
    mask_ptr.* = mask & (mask - 1);
    const cell: u8 = base + offset;
    if (!applyClueBatch(true, candidates, placed, cell, puzzle[cell])) {
        ok.* = 0;
        return false;
    }
    return true;
}

fn nonZeroMask16(puzzle: *const Grid, base: u8) callconv(.c) u16 {
    if (base > cell_count - 16) return 0;
    const zero16: @Vector(16, u8) = @splat(0);
    const v: @Vector(16, u8) = puzzle[base..][0..16].*;
    return @bitCast(v != zero16);
}

fn initMask4(
    ok: bool,
    candidates: *[side_length][4]u32,
    placed: *[side_length][4]u32,
    puzzle: *const Grid,
    base: u8,
    mask: u8,
) callconv(.c) bool {
    var active = mask & 0x0F;
    if (!ok or active == 0 or base > cell_count - 4) return ok;
    var ok_byte: u8 = 1;
    for (0..4) |_| {
        if (!stepInitMask4(&active, &ok_byte, candidates, placed, puzzle, base)) break;
    }
    return ok_byte != 0;
}

fn initChunk(
    ok: bool,
    candidates: *[side_length][4]u32,
    placed: *[side_length][4]u32,
    puzzle: *const Grid,
    base: u8,
) callconv(.c) bool {
    if (!ok or base > cell_count - 16) return ok;
    const active = nonZeroMask16(puzzle, base);
    if (active == 0) return true;
    var cur_ok = true;
    if ((active & 0x000F) != 0) {
        cur_ok = initMask4(cur_ok, candidates, placed, puzzle, base, @truncate(active));
    }
    if ((active & 0x00F0) != 0) {
        cur_ok = initMask4(cur_ok, candidates, placed, puzzle, base + 4, @truncate(active >> 4));
    }
    if ((active & 0x0F00) != 0) {
        cur_ok = initMask4(cur_ok, candidates, placed, puzzle, base + 8, @truncate(active >> 8));
    }
    if ((active & 0xF000) != 0) {
        cur_ok = initMask4(cur_ok, candidates, placed, puzzle, base + 12, @truncate(active >> 12));
    }
    return cur_ok;
}

/// Initializes `out` from `puzzle`, returning `false` on an invalid clue or immediate contradiction.
pub fn initState(puzzle: *const Grid, out: *State) callconv(.c) bool {
    var candidates: [side_length][4]u32 align(16) = @splat(@as([4]u32, all_cells_mask));
    var placed: [side_length][4]u32 align(16) = @splat(@splat(0));
    var ok = true;

    ok = initChunk(ok, &candidates, &placed, puzzle, 0);
    ok = initChunk(ok, &candidates, &placed, puzzle, 16);
    ok = initChunk(ok, &candidates, &placed, puzzle, 32);
    ok = initChunk(ok, &candidates, &placed, puzzle, 48);
    ok = initChunk(ok, &candidates, &placed, puzzle, 64);
    ok = applyClueBatch(ok, &candidates, &placed, 80, puzzle[80]);

    var assigned: BandVec = @splat(0);
    inline for (0..side_length) |d| {
        assigned |= @as(BandVec, placed[d]);
    }
    const unassigned = ~assigned;
    var local: State = .{
        .candidates = undefined,
        .assigned = assigned,
    };
    inline for (0..side_length) |d| {
        local.candidates[d] = (@as(BandVec, candidates[d]) & unassigned) | @as(BandVec, placed[d]);
    }
    out.* = local;
    return ok;
}

fn maskToDigit(mask: u16) callconv(.c) u8 {
    if (mask == 0) return 0;
    return @as(u8, @intCast(@ctz(mask))) + 1;
}

/// Returns the lowest candidate digit (1 through 9) at `cell`, or `0` if none remain.
pub fn cellDigit(state: *const State, cell: u8) callconv(.c) u8 {
    return maskToDigit(kernels.cellCandidates(state, cell));
}

fn extractBand(state: *const State, band: u8, out: *Grid) callconv(.c) void {
    if (band >= 3) return;
    const band_index: usize = band;
    const band_start: usize = band_index * band_cell_count;
    // Expand each mask byte via SIMD shuffle instead of scalar u16-to-bool-vector bitcasts.
    const bit_pos: @Vector(16, u8) = .{ 1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128 };
    const zero16: @Vector(16, u8) = @splat(0);
    const lo_shuf: [16]i32 = .{ 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1 };
    const hi_shuf: [16]i32 = .{ 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3 };
    var lo: @Vector(16, u8) = @splat(0);
    var hi: @Vector(16, u8) = @splat(0);
    var d: usize = side_length;
    while (d > 0) {
        d -= 1;
        const bytes: @Vector(4, u8) = @bitCast(state.candidates[d][band_index]);
        const lo_bytes = @shuffle(u8, bytes, bytes, lo_shuf);
        const hi_bytes = @shuffle(u8, bytes, bytes, hi_shuf);
        const digit_vec: @Vector(16, u8) = @splat(@intCast(d + 1));
        lo = @select(u8, (lo_bytes & bit_pos) != zero16, digit_vec, lo);
        hi = @select(u8, (hi_bytes & bit_pos) != zero16, digit_vec, hi);
    }
    const lo_arr: [16]u8 = lo;
    const hi_arr: [16]u8 = hi;
    out[band_start..][0..16].* = lo_arr;
    out[band_start + 16 ..][0..11].* = hi_arr[0..11].*;
}

/// Extracts each cell's lowest candidate digit (1 through 9, or `0` if empty) into `out`.
pub fn extractSolution(state: *const State, out: *Grid) callconv(.c) void {
    // Initialize out so SAW's compositional band proofs see a defined buffer.
    out.* = @splat(0);
    extractBand(state, 0, out);
    extractBand(state, 1, out);
    extractBand(state, 2, out);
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

test "cellDigit and extractSolution recover solved grids and report empty cells" {
    var state: State = undefined;
    try std.testing.expect(initState(&kernels.test_valid_solution, &state));

    var extracted: Grid = undefined;
    extractSolution(&state, &extracted);
    try std.testing.expectEqual(kernels.test_valid_solution, extracted);
    try std.testing.expectEqual(@as(u8, 0), cellDigit(&state, cell_count));

    // Clearing all candidates of cell 0 yields 0 for that cell.
    for (0..side_length) |d| {
        state.candidates[d][0] &= ~@as(u32, 1);
    }
    try std.testing.expectEqual(@as(u8, 0), cellDigit(&state, 0));
    extractSolution(&state, &extracted);
    try std.testing.expectEqual(@as(u8, 0), extracted[0]);
}
