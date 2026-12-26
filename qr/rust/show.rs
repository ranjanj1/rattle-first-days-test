// Prints the bytes and what comes back, for the four texts of tests.rs and for store.example.com.
include!(concat!("./", env!("QR")));
fn main() {
    for t in ["", "hello", "example.com", "shop.example.com", "store.example.com"] {
        let code = write(t.as_bytes());
        let (n, b) = read(&code);
        println!("{:2} letters {:?} -> {:02x?} -> {:2} letters {:?}", t.len(), t, code, n, String::from_utf8_lossy(&b[..n]));
    }
}
