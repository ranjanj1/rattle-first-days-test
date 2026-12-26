
// Not part of the proof: prints the bytes, to compare with the original code.
fn main() {
    for t in ["", "hello", "example.com", "shop.example.com", "store.example.com"] {
        let code = write(t.as_bytes());
        let (n, b) = read(&code);
        println!("{t:?} {code:02X?} -> {n} {:?}", String::from_utf8_lossy(&b[..n]));
    }
}
