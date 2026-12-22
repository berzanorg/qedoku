const std = @import("std");

pub const side_length = 9;
pub const cell_count = side_length * side_length;

pub const Grid = [cell_count]u8;

// Bits 1 through 9 set, representing a complete set of Sudoku digits.
const full_digit_mask: u16 = 0x3FE;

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

comptime {
    @export(&isValidRow, .{ .name = "qedoku_is_valid_row" });
    @export(&isValidColumn, .{ .name = "qedoku_is_valid_column" });
    @export(&isValidBox, .{ .name = "qedoku_is_valid_box" });
    @export(&matchesPuzzleRow, .{ .name = "qedoku_matches_puzzle_row" });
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
