// Prints, for many texts, the bytes that `write` makes and what `read` gives back.
fn show(text: &[u8]) {
    let code = write(text);
    let (n, back) = read(&code);
    println!("{:?} -> {:?} -> {} {:?}", text, code, n, back);
}

fn main() {
    for text in ["", "hello", "example.com", "shop.example.com", "store.example.com"] {
        show(text.as_bytes());
    }
    // 4,100 made-up texts, 100 of each length from 0 to 40, with every kind of byte in them.
    let mut seed: u32 = 1;
    let mut round: usize = 0;
    while round < 4100 {
        let mut text: Vec<u8> = Vec::new();
        while text.len() < round % 41 {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            text.push((seed >> 24) as u8);
        }
        show(&text);
        round += 1;
    }
}
