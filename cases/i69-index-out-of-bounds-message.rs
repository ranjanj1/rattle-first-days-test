// Source: https://github.com/anthropics/rattle/issues/69
// Reported: panics with 'index out of bounds' and the source line, without the length and index (rustc: 'the len is 3 but the index is 5').
fn main() {
    let v = vec![1, 2, 3];
    let i = std::env::args().count() + 4;
    println!("before");
    println!("{}", v[i]);
}
