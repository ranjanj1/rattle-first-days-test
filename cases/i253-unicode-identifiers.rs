// Source: https://github.com/anthropics/rattle/issues/253
// Reported: 'error: no token starts with this character'; rustc accepts. Line 4 of the report (a + combining accent written as \u{0301}) is left out here because it is not valid Rust as printed.
fn main() {
    let π = 3u8;
    let привет = 4u8;
    let 𝑥 = 5u8;
    println!("{} {} {}", π, привет, 𝑥);
}
