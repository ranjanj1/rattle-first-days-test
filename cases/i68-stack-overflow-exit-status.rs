// Source: https://github.com/anthropics/rattle/issues/68
// Reported: prints 'before', then exit 133 (SIGTRAP) with nothing on stderr; rustc prints 'thread main has overflowed its stack'.
fn depth(n: u64, pad: [u64; 16]) -> u64 {
    if n == u64::MAX { pad[0] } else { depth(n + 1, pad) + pad[1] }
}
fn main() { println!("before"); println!("{}", depth(0, [1; 16])); }
