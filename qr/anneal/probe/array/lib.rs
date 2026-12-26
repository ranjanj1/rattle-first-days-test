pub fn put(at: usize, x: u8) -> [u8; 19] {
    let mut out = [0u8; 19];
    if at < 18 {
        out[at] = x;
        out[at + 1] |= x;
    }
    out
}
