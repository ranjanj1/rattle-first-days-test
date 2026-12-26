// Prints the bytes that write makes, and what read gives back, for the four texts in the tests and one more.
#[allow(dead_code, unused_variables)]
mod qr { include!(concat!("../../", env!("QR"))); }
fn main() {
    for t in ["", "hello", "example.com", "shop.example.com", "store.example.com"] {
        let code = qr::write(t.as_bytes());
        let (n, b) = qr::read(&code);
        println!("{t:?} {code:02X?} -> {n} {:?}", String::from_utf8_lossy(&b[..n]));
    }
}
