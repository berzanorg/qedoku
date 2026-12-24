const std = @import("std");

pub const side_length = 9;
pub const cell_count = side_length * side_length;
pub const band_cell_count = side_length * 3;

pub const Grid = [cell_count]u8;

// Lanes 0 through 2 hold 27 cells per horizontal band; lane 3 is always zero.
pub const BandVec = @Vector(4, u32);

pub const all_band_cells: u32 = 0x07FF_FFFF;
pub const all_cells_mask: BandVec = .{ all_band_cells, all_band_cells, all_band_cells, 0 };

pub const State = extern struct {
    candidates: [side_length][4]u32 align(16),
    assigned: [4]u32 align(16),
};

pub const StepStatus = enum(u8) {
    progress = 0,
    done = 1,
    contradiction = 2,
};

// Bits 1 through 9 set, representing a complete set of Sudoku digits.
const full_digit_mask: u16 = 0x3FE;

const row_bits: u32 = 0x0000_01FF;
const triad_bits: u32 = 0x0000_0049;
const box_col_0_bits: u32 = 0x0000_0007;
const box_col_1_bits: u32 = 0x0000_0038;
const box_col_2_bits: u32 = 0x0000_01C0;
const box_0_bits: u32 = 0x001C_0E07;
const box_1_bits: u32 = box_0_bits << 3;
const box_2_bits: u32 = box_0_bits << 6;

// Lookup tables avoid runtime division and modulo in the box validator.
const box_starts: [side_length]u8 = .{ 0, 3, 6, 27, 30, 33, 54, 57, 60 };
const box_offsets: [side_length]u8 = .{ 0, 1, 2, 9, 10, 11, 18, 19, 20 };

/// Reports whether `row` of `solution` contains each digit 1 through 9 exactly once.
pub fn isValidRow(solution: *const Grid, row: u8) callconv(.c) bool {
    if (row >= side_length) return false;

    var seen_mask: u16 = 0;
    const row_start: usize = @as(usize, row) * side_length;

    for (0..side_length) |column| {
        const digit = solution[row_start + column];
        if (digit < 1 or digit > side_length) return false;
        seen_mask |= @as(u16, 1) << @truncate(digit);
    }

    return seen_mask == full_digit_mask;
}

/// Reports whether `column` of `solution` contains each digit 1 through 9 exactly once.
pub fn isValidColumn(solution: *const Grid, column: u8) callconv(.c) bool {
    if (column >= side_length) return false;

    var seen_mask: u16 = 0;
    const column_offset: usize = column;

    for (0..side_length) |row| {
        const digit = solution[row * side_length + column_offset];
        if (digit < 1 or digit > side_length) return false;
        seen_mask |= @as(u16, 1) << @truncate(digit);
    }

    return seen_mask == full_digit_mask;
}

/// Reports whether 3x3 `box` of `solution` contains each digit 1 through 9 exactly once.
pub fn isValidBox(solution: *const Grid, box: u8) callconv(.c) bool {
    if (box >= side_length) return false;

    var seen_mask: u16 = 0;
    const box_start: usize = box_starts[box];

    // Unroll constant offsets so unoptimized IR avoids global loads that time out Alive2.
    inline for (box_offsets) |offset| {
        const digit = solution[box_start + offset];
        if (digit < 1 or digit > side_length) return false;
        seen_mask |= @as(u16, 1) << @truncate(digit);
    }

    return seen_mask == full_digit_mask;
}

/// Reports whether `row` of `solution` preserves every nonzero clue in `puzzle`.
pub fn matchesPuzzleRow(puzzle: *const Grid, solution: *const Grid, row: u8) callconv(.c) bool {
    if (row >= side_length) return false;

    const row_start: usize = @as(usize, row) * side_length;

    for (0..side_length) |column| {
        const clue = puzzle[row_start + column];
        if (clue != 0 and solution[row_start + column] != clue) return false;
    }

    return true;
}

/// Assigns `digit` (1 through 9) using precomputed 3-band cell and peer-clear masks.
pub fn assignCellMasked(
    state: *State,
    digit: u8,
    cell_band_0: u32,
    cell_band_1: u32,
    cell_band_2: u32,
    peer_band_0: u32,
    peer_band_1: u32,
    peer_band_2: u32,
) callconv(.c) bool {
    if (digit < 1 or digit > side_length) return false;

    const digit_index: usize = digit - 1;
    // Initialize vectors via @splat before lane writes so unoptimized IR has no undef stack loads.
    var cell_vec: BandVec = @splat(0);
    cell_vec[0] = cell_band_0;
    cell_vec[1] = cell_band_1;
    cell_vec[2] = cell_band_2;

    var peer_clear_vec: BandVec = @splat(~@as(u32, 0));
    peer_clear_vec[0] = peer_band_0;
    peer_clear_vec[1] = peer_band_1;
    peer_clear_vec[2] = peer_band_2;

    const candidates: *[side_length]BandVec = @ptrCast(&state.candidates);
    const assigned: *BandVec = @ptrCast(&state.assigned);

    const masked = candidates[digit_index] & cell_vec;
    if ((masked[0] | masked[1] | masked[2]) == 0) return false;

    const clear_cell = ~cell_vec;
    inline for (0..side_length) |d| {
        const is_target: @Vector(4, bool) = @splat(d == digit_index);
        const mask = @select(u32, is_target, peer_clear_vec, clear_cell);
        candidates[d] &= mask;
    }
    assigned.* |= cell_vec;

    return true;
}

/// Reports whether any of the 81 cells has zero remaining candidates.
pub fn hasContradiction(state: *const State) callconv(.c) bool {
    const candidates: *const [side_length]BandVec = @ptrCast(&state.candidates);

    var one: BandVec = @splat(0);
    inline for (0..side_length) |d| {
        one |= candidates[d];
    }

    const empty = all_cells_mask & ~one;
    return (empty[0] | empty[1] | empty[2]) != 0;
}

/// Returns the bitmask of unassigned cells with exactly one remaining candidate.
pub fn scanNakedSingles(state: *const State) callconv(.c) BandVec {
    const candidates: *const [side_length]BandVec = @ptrCast(&state.candidates);
    const assigned: *const BandVec = @ptrCast(&state.assigned);

    var one: BandVec = @splat(0);
    var two: BandVec = @splat(0);
    inline for (0..side_length) |d| {
        const c = candidates[d];
        two |= one & c;
        one |= c;
    }

    const unassigned = ~assigned.* & all_cells_mask;
    return one & ~two & unassigned;
}

/// Returns the bitmask of unassigned cells with exactly two remaining candidates.
pub fn scanBivalue(state: *const State) callconv(.c) BandVec {
    const candidates: *const [side_length]BandVec = @ptrCast(&state.candidates);
    const assigned: *const BandVec = @ptrCast(&state.assigned);

    // Pairwise tree reduction shortens the dependency chain for (two, three).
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
    const h03 = (t01 & o23) | (o01 & t23);

    const o47 = o45 | o67;
    const t47 = t45 | t67 | (o45 & o67);
    const h47 = (t45 & o67) | (o45 & t67);

    const o07 = o03 | o47;
    const t07 = t03 | t47 | (o03 & o47);
    const h07 = h03 | h47 | (t03 & o47) | (o03 & t47);

    const two = t07 | (o07 & candidates[8]);
    const three = h07 | (t07 & candidates[8]);

    const unassigned = ~assigned.* & all_cells_mask;
    return two & ~three & unassigned;
}

/// Returns the lowest set cell index (0 through 80) in `mask`, or `cell_count` if none are set.
pub fn findFirstCell(mask: BandVec) callconv(.c) u8 {
    const b0 = mask[0] & all_band_cells;
    if (b0 != 0) return @intCast(@ctz(b0));
    const b1 = mask[1] & all_band_cells;
    if (b1 != 0) return band_cell_count + @as(u8, @intCast(@ctz(b1)));
    const b2 = mask[2] & all_band_cells;
    if (b2 != 0) return 2 * band_cell_count + @as(u8, @intCast(@ctz(b2)));
    return cell_count;
}

/// Returns a 9-bit mask of candidate digits (bit `d` for digit `d + 1`) at `cell`.
pub fn cellCandidates(state: *const State, cell: u8) callconv(.c) u16 {
    if (cell >= cell_count) return 0;

    const band: usize = cell / band_cell_count;
    const bit_mask: u32 = @as(u32, 1) << @intCast(cell % band_cell_count);
    var mask: u16 = 0;
    inline for (0..side_length) |d| {
        const present: u16 = @intFromBool((state.candidates[d][band] & bit_mask) != 0);
        mask |= present << @intCast(d);
    }
    return mask;
}

inline fn keepSingleBit(v: BandVec) BandVec {
    const zero: BandVec = @splat(0);
    const one: BandVec = @splat(1);
    return @select(u32, (v & (v -% one)) == zero, v, zero);
}

const band_row_mask: BandVec = .{ row_bits, row_bits, row_bits, 0 };
const band_triad_mask: BandVec = .{ triad_bits, triad_bits, triad_bits, 0 };
const band_box_col_0_mask: BandVec = .{ box_col_0_bits, box_col_0_bits, box_col_0_bits, 0 };
const band_box_col_1_mask: BandVec = .{ box_col_1_bits, box_col_1_bits, box_col_1_bits, 0 };
const band_box_col_2_mask: BandVec = .{ box_col_2_bits, box_col_2_bits, box_col_2_bits, 0 };

// Cyclic 4-lane rotations emit ext.16b on ARM64 and vpshufd on x86_64; lane 3 must be zero.
inline fn otherBands(v: BandVec) BandVec {
    const r1 = @shuffle(u32, v, v, [4]i32{ 1, 2, 3, 0 });
    const r2 = @shuffle(u32, v, v, [4]i32{ 2, 3, 0, 1 });
    const r3 = @shuffle(u32, v, v, [4]i32{ 3, 0, 1, 2 });
    return r1 | r2 | r3;
}

/// Reports whether any row, column, or 3x3 box has zero remaining candidates for one digit.
pub fn hasDigitHouseContradiction(candidates: BandVec) callconv(.c) bool {
    const r0 = candidates & band_row_mask;
    const r1 = (candidates >> @splat(9)) & band_row_mask;
    const r2 = (candidates >> @splat(18)) & band_row_mask;

    const band_one = r0 | r1 | r2;
    const col_missing = band_row_mask & ~(band_one | otherBands(band_one));
    const box_missing = band_triad_mask & ~(band_one | (band_one >> @splat(1)) | (band_one >> @splat(2)));
    const zero: BandVec = @splat(0);
    const ones: BandVec = @splat(~@as(u32, 0));
    const row_missing = @select(u32, r0 == zero, ones, zero) |
        @select(u32, r1 == zero, ones, zero) |
        @select(u32, r2 == zero, ones, zero);
    const missing = (col_missing | box_missing | row_missing) & all_cells_mask;
    const words: @Vector(2, u64) = @bitCast(missing);
    return (words[0] | words[1]) != 0;
}

/// Returns the bitmask of unassigned hidden singles for one digit across all rows, boxes, and columns.
pub fn scanHiddenSinglesForDigit(candidates: BandVec, assigned: BandVec) callconv(.c) BandVec {
    const r0 = candidates & band_row_mask;
    const r1 = (candidates >> @splat(9)) & band_row_mask;
    const r2 = (candidates >> @splat(18)) & band_row_mask;

    const row_singles = keepSingleBit(r0) |
        (keepSingleBit(r1) << @splat(9)) |
        (keepSingleBit(r2) << @splat(18));

    const box_singles = keepSingleBit(candidates & @as(BandVec, @splat(box_0_bits))) |
        keepSingleBit(candidates & @as(BandVec, @splat(box_1_bits))) |
        keepSingleBit(candidates & @as(BandVec, @splat(box_2_bits)));

    const band_one = r0 | r1 | r2;
    const band_two = (r0 & r1) | ((r0 | r1) & r2);
    const col_unique = band_one & ~band_two & ~otherBands(band_one);
    const col_band = col_unique | (col_unique << @splat(9)) | (col_unique << @splat(18));
    const col_singles = candidates & col_band;

    const unassigned = ~assigned & all_cells_mask;
    return (row_singles | box_singles | col_singles) & unassigned;
}

inline fn expandTriads(t: BandVec) BandVec {
    return (t << @splat(3)) -% t;
}

inline fn otherTriads(t: BandVec) BandVec {
    return ((t << @splat(3)) | (t << @splat(6)) | (t >> @splat(3)) | (t >> @splat(6))) &
        @as(BandVec, @splat(triad_bits));
}

inline fn otherColsInBox(cols: BandVec) BandVec {
    const left = cols & @as(BandVec, @splat(0x049));
    const mid = cols & @as(BandVec, @splat(0x092));
    const right = cols & @as(BandVec, @splat(0x124));
    return (left << @splat(1)) | (left << @splat(2)) |
        (mid >> @splat(1)) | (mid << @splat(1)) |
        (right >> @splat(2)) | (right >> @splat(1));
}

/// Eliminates locked candidates (pointing and claiming) for one digit across all bands.
pub fn reduceBoxLineForDigit(candidates: BandVec) callconv(.c) BandVec {
    const row_mask: BandVec = @splat(row_bits);
    const r0 = candidates & row_mask;
    const r1 = (candidates >> @splat(9)) & row_mask;
    const r2 = (candidates >> @splat(18)) & row_mask;

    const triad_mask: BandVec = @splat(triad_bits);
    const m0 = (r0 | (r0 >> @splat(1)) | (r0 >> @splat(2))) & triad_mask;
    const m1 = (r1 | (r1 >> @splat(1)) | (r1 >> @splat(2))) & triad_mask;
    const m2 = (r2 | (r2 >> @splat(1)) | (r2 >> @splat(2))) & triad_mask;

    const c0 = keepSingleBit(m0);
    const c1 = keepSingleBit(m1);
    const c2 = keepSingleBit(m2);
    const clear_r0 = expandTriads(otherTriads(m0 & ~(m1 | m2)) | c1 | c2);
    const clear_r1 = expandTriads(otherTriads(m1 & ~(m0 | m2)) | c0 | c2);
    const clear_r2 = expandTriads(otherTriads(m2 & ~(m0 | m1)) | c0 | c1);

    const row_clear = clear_r0 |
        (clear_r1 << @splat(9)) |
        (clear_r2 << @splat(18));

    const band_one = (r0 | r1 | r2) & band_row_mask;
    const box_col_point = keepSingleBit(band_one & band_box_col_0_mask) |
        keepSingleBit(band_one & band_box_col_1_mask) |
        keepSingleBit(band_one & band_box_col_2_mask);
    const bp_other = otherBands(box_col_point) & band_row_mask;
    const col_only = band_one & ~otherBands(band_one);

    const col_row_clear = bp_other | otherColsInBox(col_only);
    const col_clear = col_row_clear | (col_row_clear << @splat(9)) | (col_row_clear << @splat(18));

    return candidates & ~(row_clear | col_clear);
}

inline fn fullAdderSum(a: BandVec, b: BandVec, c: BandVec) BandVec {
    return a ^ b ^ c;
}

inline fn fullAdderCarry(a: BandVec, b: BandVec, c: BandVec) BandVec {
    return (a & b) | ((a ^ b) & c);
}

inline fn bandNonZero(v: BandVec) bool {
    return (v[0] | v[1] | v[2]) != 0;
}

/// Returns the bitmask of unassigned cells with the fewest remaining candidates.
pub fn scanMinCandidates(state: *const State) callconv(.c) BandVec {
    const candidates: *const [side_length]BandVec = @ptrCast(&state.candidates);
    const assigned: *const BandVec = @ptrCast(&state.assigned);
    const unassigned = ~assigned.* & all_cells_mask;

    const s0 = fullAdderSum(candidates[0], candidates[1], candidates[2]);
    const k0 = fullAdderCarry(candidates[0], candidates[1], candidates[2]);
    const s1 = fullAdderSum(candidates[3], candidates[4], candidates[5]);
    const k1 = fullAdderCarry(candidates[3], candidates[4], candidates[5]);
    const s2 = fullAdderSum(candidates[6], candidates[7], candidates[8]);
    const k2 = fullAdderCarry(candidates[6], candidates[7], candidates[8]);

    const b0 = fullAdderSum(s0, s1, s2);
    const ka = fullAdderCarry(s0, s1, s2);
    const t1 = fullAdderSum(k0, k1, k2);
    const kb = fullAdderCarry(k0, k1, k2);

    const b1 = t1 ^ ka;
    const kc = t1 & ka;
    const b2 = kb ^ kc;
    const b3 = kb & kc;

    const nb0 = ~b0;
    const nb1 = ~b1;
    const nb2 = ~b2;
    const nb3 = ~b3;

    const m2 = nb3 & nb2 & b1 & nb0 & unassigned;
    if (bandNonZero(m2)) return m2;
    const m3 = nb3 & nb2 & b1 & b0 & unassigned;
    if (bandNonZero(m3)) return m3;
    const m4 = nb3 & b2 & nb1 & nb0 & unassigned;
    if (bandNonZero(m4)) return m4;
    const m5 = nb3 & b2 & nb1 & b0 & unassigned;
    if (bandNonZero(m5)) return m5;
    const m6 = nb3 & b2 & b1 & nb0 & unassigned;
    if (bandNonZero(m6)) return m6;
    const m7 = nb3 & b2 & b1 & b0 & unassigned;
    if (bandNonZero(m7)) return m7;
    const m8 = b3 & nb2 & nb1 & nb0 & unassigned;
    if (bandNonZero(m8)) return m8;
    const m9 = b3 & nb2 & nb1 & b0 & unassigned;
    if (bandNonZero(m9)) return m9;

    return unassigned;
}

comptime {
    @export(&isValidRow, .{ .name = "qedoku_is_valid_row" });
    @export(&isValidColumn, .{ .name = "qedoku_is_valid_column" });
    @export(&isValidBox, .{ .name = "qedoku_is_valid_box" });
    @export(&matchesPuzzleRow, .{ .name = "qedoku_matches_puzzle_row" });
    @export(&assignCellMasked, .{ .name = "qedoku_assign_cell_masked" });
    @export(&hasContradiction, .{ .name = "qedoku_has_contradiction" });
    @export(&scanNakedSingles, .{ .name = "qedoku_scan_naked_singles" });
    @export(&scanBivalue, .{ .name = "qedoku_scan_bivalue" });
    @export(&findFirstCell, .{ .name = "qedoku_find_first_cell" });
    @export(&cellCandidates, .{ .name = "qedoku_cell_candidates" });
    @export(&hasDigitHouseContradiction, .{ .name = "qedoku_has_digit_house_contradiction" });
    @export(&scanHiddenSinglesForDigit, .{ .name = "qedoku_scan_hidden_singles_for_digit" });
    @export(&reduceBoxLineForDigit, .{ .name = "qedoku_reduce_box_line_for_digit" });
    @export(&scanMinCandidates, .{ .name = "qedoku_scan_min_candidates" });
}

pub const test_valid_solution: Grid = .{
    5, 3, 4, 6, 7, 8, 9, 1, 2,
    6, 7, 2, 1, 9, 5, 3, 4, 8,
    1, 9, 8, 3, 4, 2, 5, 6, 7,
    8, 5, 9, 7, 6, 1, 4, 2, 3,
    4, 2, 6, 8, 5, 3, 7, 9, 1,
    7, 1, 3, 9, 2, 4, 8, 5, 6,
    9, 6, 1, 5, 3, 7, 2, 8, 4,
    2, 8, 7, 4, 1, 9, 6, 3, 5,
    3, 4, 5, 2, 8, 6, 1, 7, 9,
};

test "isValidRow accepts valid rows and rejects invalid rows" {
    for (0..side_length) |row| {
        try std.testing.expect(isValidRow(&test_valid_solution, @intCast(row)));
    }
    try std.testing.expect(!isValidRow(&test_valid_solution, side_length));

    var duplicate_digit = test_valid_solution;
    duplicate_digit[0] = duplicate_digit[1];
    try std.testing.expect(!isValidRow(&duplicate_digit, 0));

    var zero_digit = test_valid_solution;
    zero_digit[0] = 0;
    try std.testing.expect(!isValidRow(&zero_digit, 0));

    var out_of_range_digit = test_valid_solution;
    out_of_range_digit[0] = 10;
    try std.testing.expect(!isValidRow(&out_of_range_digit, 0));
}

test "isValidColumn accepts valid columns and rejects invalid columns" {
    for (0..side_length) |column| {
        try std.testing.expect(isValidColumn(&test_valid_solution, @intCast(column)));
    }
    try std.testing.expect(!isValidColumn(&test_valid_solution, side_length));

    var duplicate_digit = test_valid_solution;
    duplicate_digit[0] = duplicate_digit[side_length];
    try std.testing.expect(!isValidColumn(&duplicate_digit, 0));

    var zero_digit = test_valid_solution;
    zero_digit[0] = 0;
    try std.testing.expect(!isValidColumn(&zero_digit, 0));

    var out_of_range_digit = test_valid_solution;
    out_of_range_digit[0] = 10;
    try std.testing.expect(!isValidColumn(&out_of_range_digit, 0));
}

test "isValidBox accepts valid boxes and rejects invalid boxes" {
    for (0..side_length) |box| {
        try std.testing.expect(isValidBox(&test_valid_solution, @intCast(box)));
    }
    try std.testing.expect(!isValidBox(&test_valid_solution, side_length));

    var duplicate_digit = test_valid_solution;
    duplicate_digit[0] = duplicate_digit[side_length + 1];
    try std.testing.expect(!isValidBox(&duplicate_digit, 0));

    var zero_digit = test_valid_solution;
    zero_digit[0] = 0;
    try std.testing.expect(!isValidBox(&zero_digit, 0));

    var out_of_range_digit = test_valid_solution;
    out_of_range_digit[0] = 10;
    try std.testing.expect(!isValidBox(&out_of_range_digit, 0));
}

test "matchesPuzzleRow checks clues and bounds" {
    const empty_puzzle: Grid = @splat(0);
    for (0..side_length) |row| {
        try std.testing.expect(matchesPuzzleRow(&empty_puzzle, &test_valid_solution, @intCast(row)));
        try std.testing.expect(matchesPuzzleRow(&test_valid_solution, &test_valid_solution, @intCast(row)));
    }
    try std.testing.expect(!matchesPuzzleRow(&empty_puzzle, &test_valid_solution, side_length));

    var mismatched_puzzle = empty_puzzle;
    mismatched_puzzle[0] = test_valid_solution[1];
    try std.testing.expect(!matchesPuzzleRow(&mismatched_puzzle, &test_valid_solution, 0));
}

test "candidate scans detect contradictions, naked singles, and bivalue cells" {
    var state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };

    try std.testing.expect(!hasContradiction(&state));
    try std.testing.expectEqual(@as(BandVec, @splat(0)), scanNakedSingles(&state));
    try std.testing.expectEqual(@as(BandVec, @splat(0)), scanBivalue(&state));

    // Leave cell 0 with 1 candidate, cell 1 with 2 candidates, and cell 2 assigned with 1.
    for (1..side_length) |d| {
        state.candidates[d][0] &= ~@as(u32, 1 << 0);
        state.candidates[d][0] &= ~@as(u32, 1 << 2);
    }
    for (2..side_length) |d| {
        state.candidates[d][0] &= ~@as(u32, 1 << 1);
    }
    state.assigned[0] |= 1 << 2;

    try std.testing.expect(!hasContradiction(&state));
    try std.testing.expectEqual(@as(BandVec, .{ 1 << 0, 0, 0, 0 }), scanNakedSingles(&state));
    try std.testing.expectEqual(@as(BandVec, .{ 1 << 1, 0, 0, 0 }), scanBivalue(&state));

    // Clearing the last candidate of cell 0 triggers a contradiction.
    state.candidates[0][0] &= ~@as(u32, 1 << 0);
    try std.testing.expect(hasContradiction(&state));
}

test "findFirstCell and cellCandidates extract cell indices and candidate masks" {
    try std.testing.expectEqual(@as(u8, cell_count), findFirstCell(@splat(0)));
    try std.testing.expectEqual(@as(u8, 0), findFirstCell(.{ 1, 0, 0, 0 }));
    try std.testing.expectEqual(@as(u8, 27), findFirstCell(.{ 0, 1, 0, 0 }));
    try std.testing.expectEqual(@as(u8, 80), findFirstCell(.{ 0, 0, 1 << 26, 0 }));
    try std.testing.expectEqual(@as(u8, cell_count), findFirstCell(.{ 0xF800_0000, 0, 0, 0xFFFF_FFFF }));

    var state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };
    try std.testing.expectEqual(@as(u16, 0x1FF), cellCandidates(&state, 0));
    try std.testing.expectEqual(@as(u16, 0), cellCandidates(&state, cell_count));

    for (0..side_length) |d| {
        if (d != 4) state.candidates[d][1] &= ~@as(u32, 1 << 3);
    }
    try std.testing.expectEqual(@as(u16, 1 << 4), cellCandidates(&state, 30));
}

test "scanHiddenSinglesForDigit finds row, box, and column hidden singles" {
    const empty: BandVec = @splat(0);
    try std.testing.expectEqual(empty, scanHiddenSinglesForDigit(all_cells_mask, empty));

    // Only cell 0 in row 0, while rows 1 and 2 have two candidates each.
    const row_only: BandVec = .{ (1 << 0) | (1 << 9) | (1 << 10) | (1 << 18) | (1 << 19), 0, 0, 0 };
    try std.testing.expectEqual(@as(BandVec, .{ 1 << 0, 0, 0, 0 }), scanHiddenSinglesForDigit(row_only, empty));

    // Only cell 0 in box 0, while cell 3 shares row 0 and cell 27 shares column 0.
    const box_only: BandVec = .{ (1 << 0) | (1 << 3), (1 << 0) | (1 << 3), 0, 0 };
    try std.testing.expectEqual(@as(BandVec, .{ (1 << 0) | (1 << 3), (1 << 0) | (1 << 3), 0, 0 }), scanHiddenSinglesForDigit(box_only, empty));

    // Only cell 54 in column 0, while row 6 and box 6 have multiple candidates.
    const col_only: BandVec = .{ 0, 0, (1 << 0) | (1 << 1) | (1 << 2), 0 };
    try std.testing.expectEqual(@as(BandVec, .{ 0, 0, (1 << 0) | (1 << 1) | (1 << 2), 0 }), scanHiddenSinglesForDigit(col_only, empty));

    try std.testing.expectEqual(empty, scanHiddenSinglesForDigit(row_only, .{ 1 << 0, 0, 0, 0 }));

    try std.testing.expect(!hasDigitHouseContradiction(all_cells_mask));
    try std.testing.expect(hasDigitHouseContradiction(.{ all_band_cells & ~row_bits, all_band_cells, all_band_cells, 0 }));
    try std.testing.expect(hasDigitHouseContradiction(.{ all_band_cells & ~box_0_bits, all_band_cells, all_band_cells, 0 }));
    const col0_mask: u32 = (1 << 0) | (1 << 9) | (1 << 18);
    try std.testing.expect(hasDigitHouseContradiction(.{
        all_band_cells & ~col0_mask,
        all_band_cells & ~col0_mask,
        all_band_cells & ~col0_mask,
        0,
    }));
}

test "reduceBoxLineForDigit applies pointing and claiming eliminations" {
    try std.testing.expectEqual(all_cells_mask, reduceBoxLineForDigit(all_cells_mask));

    // Box 0 confined to row 0 (cells 0, 1) eliminates cells 3..8 in row 0.
    const box_to_row: BandVec = .{ (1 << 0) | (1 << 1) | (1 << 3) | (1 << 12) | (1 << 21), all_band_cells, all_band_cells, 0 };
    const after_b2r = reduceBoxLineForDigit(box_to_row);
    try std.testing.expectEqual(@as(u32, 0), after_b2r[0] & (1 << 3));
    try std.testing.expectEqual(@as(u32, (1 << 0) | (1 << 1)), after_b2r[0] & 0x1FF);

    // Row 0 confined to box 0 (cells 0, 1) eliminates cells 9, 10, 18, 19 in box 0.
    const row_to_box: BandVec = .{ (1 << 0) | (1 << 1) | (1 << 9) | (1 << 12) | (1 << 21), all_band_cells, all_band_cells, 0 };
    const after_r2b = reduceBoxLineForDigit(row_to_box);
    try std.testing.expectEqual(@as(u32, 0), after_r2b[0] & (1 << 9));
    try std.testing.expectEqual(@as(u32, (1 << 0) | (1 << 1)), after_r2b[0] & 0x1FF);

    // Box 0 confined to column 0 (cells 0, 9) eliminates column 0 in bands 1 and 2.
    const box_to_col: BandVec = .{ (1 << 0) | (1 << 9) | (all_band_cells & ~box_0_bits), all_band_cells, all_band_cells, 0 };
    const after_b2c = reduceBoxLineForDigit(box_to_col);
    try std.testing.expectEqual(@as(u32, 0), after_b2c[1] & ((1 << 0) | (1 << 9) | (1 << 18)));
    try std.testing.expectEqual(@as(u32, 0), after_b2c[2] & ((1 << 0) | (1 << 9) | (1 << 18)));
    try std.testing.expectEqual(@as(u32, (1 << 0) | (1 << 9)), after_b2c[0] & box_0_bits);

    // Column 0 confined to band 0 (cells 0, 9) eliminates columns 1 and 2 in box 0.
    const col0_mask: u32 = (1 << 0) | (1 << 9) | (1 << 18);
    const col_to_box: BandVec = .{ all_band_cells, all_band_cells & ~col0_mask, all_band_cells & ~col0_mask, 0 };
    const after_c2b = reduceBoxLineForDigit(col_to_box);
    try std.testing.expectEqual(@as(u32, 0), after_c2b[0] & (box_0_bits & ~col0_mask));
    try std.testing.expectEqual(col0_mask, after_c2b[0] & col0_mask);
}

test "scanMinCandidates prefers the fewest remaining candidates among unassigned cells" {
    var state: State = .{
        .candidates = @splat(@as([4]u32, all_cells_mask)),
        .assigned = @splat(0),
    };
    try std.testing.expectEqual(all_cells_mask, scanMinCandidates(&state));

    // Give cell 5 four candidates and cell 30 three candidates; scanMinCandidates selects cell 30.
    for (4..side_length) |d| {
        state.candidates[d][0] &= ~@as(u32, 1 << 5);
    }
    for (3..side_length) |d| {
        state.candidates[d][1] &= ~@as(u32, 1 << 3);
    }
    try std.testing.expectEqual(@as(BandVec, .{ 0, 1 << 3, 0, 0 }), scanMinCandidates(&state));

    // Give cell 10 two candidates; bivalue takes priority over 3 candidates.
    for (2..side_length) |d| {
        state.candidates[d][0] &= ~@as(u32, 1 << 10);
    }
    try std.testing.expectEqual(@as(BandVec, .{ 1 << 10, 0, 0, 0 }), scanMinCandidates(&state));

    // Assigning cell 10 falls back to cell 30 (3 candidates).
    state.assigned[0] |= 1 << 10;
    try std.testing.expectEqual(@as(BandVec, .{ 0, 1 << 3, 0, 0 }), scanMinCandidates(&state));

    // All cells assigned returns zero.
    state.assigned = all_cells_mask;
    try std.testing.expectEqual(@as(BandVec, @splat(0)), scanMinCandidates(&state));
}
