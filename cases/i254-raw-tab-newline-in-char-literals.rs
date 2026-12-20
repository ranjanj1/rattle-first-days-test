// Source: https://github.com/anthropics/rattle/issues/254
// Reported: Rattle compiles this and the program prints '9 10 9 10'; rustc rejects all four literals. The quotes hold REAL tab and newline bytes (see cat -A in the log).
fn main() { let c = '	'; let n = '
'; let b = b'	'; let m = b'
'; println!("{} {} {} {}", c as u32, n as u32, b, m); }
