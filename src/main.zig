const std = @import("std");
const qedoku = @import("qedoku");

pub fn main(init: std.process.Init) !void {
    _ = init;
    _ = qedoku;
}

test {
    std.testing.refAllDecls(@This());
}
