include!(concat!("./", env!("QR")));
fn back(t: &str) -> String { let (n, b) = read(&write(t.as_bytes())); String::from_utf8_lossy(&b[..n]).into() }
#[test] fn empty() { assert_eq!(back(""), ""); }
#[test] fn hello() { assert_eq!(back("hello"), "hello"); }
#[test] fn web_address() { assert_eq!(back("example.com"), "example.com"); }
#[test] fn longer_address() { assert_eq!(back("shop.example.com"), "shop.example.com"); }
