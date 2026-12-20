// Source: https://github.com/anthropics/rattle/issues/245
// Reported: 'error: expected an expression' at 'as'. File must be .rs per the report.
fn main() { loop { let _x = break as u8; } }      // refused: expected an expression (at `as`)
