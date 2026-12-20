// Source: https://github.com/anthropics/rattle/issues/347
// Reported: refused with 'expected a name'; rustc accepts.
pub fn f(g: &dyn Fn::(u8) -> u8) -> u8 { g(1) }   // refused: expected a name
