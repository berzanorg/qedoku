const std = @import("std");

pub const side_length = 9;
pub const cell_count = side_length * side_length;

pub const Grid = [cell_count]u8;

// Bits 1 through 9 set, representing a complete set of Sudoku digits.
const full_digit_mask: u16 = 0x3FE;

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

comptime {
    @export(&isValidRow, .{ .name = "qedoku_is_valid_row" });
}

test "isValidRow accepts valid rows and rejects invalid rows" {
    const valid_solution: Grid = .{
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

    for (0..side_length) |row| {
        try std.testing.expect(isValidRow(&valid_solution, @intCast(row)));
    }
    try std.testing.expect(!isValidRow(&valid_solution, side_length));

    var duplicate_digit = valid_solution;
    duplicate_digit[0] = duplicate_digit[1];
    try std.testing.expect(!isValidRow(&duplicate_digit, 0));

    var zero_digit = valid_solution;
    zero_digit[0] = 0;
    try std.testing.expect(!isValidRow(&zero_digit, 0));

    var out_of_range_digit = valid_solution;
    out_of_range_digit[0] = 10;
    try std.testing.expect(!isValidRow(&out_of_range_digit, 0));
}

test {
    std.testing.refAllDecls(@This());
}
