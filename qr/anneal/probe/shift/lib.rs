pub fn split(x: u8) -> u8 {
    let high = x >> 4;
    let low = x << 4;
    high << 4 | low >> 4
}
