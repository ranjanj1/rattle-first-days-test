// Source: https://github.com/anthropics/rattle/issues/246
// Reported: refused at '=='. File must be .rs per the report.
fn main() { let mut x = 0..; let _ = &x; x = 1.. == (); }      // refused: expected an expression (at `==`)
