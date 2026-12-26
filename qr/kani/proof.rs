
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(18)]
fn the_same_text_comes_back() {
    let letters: [u8; 17] = kani::any();
    let len: usize = kani::any();
    if len <= 17 {
        let text = &letters[..len];
        let (n, buffer) = read(&write(text));
        assert!(n == text.len(), "not the same length");
        assert!(&buffer[..n] == text, "not the same letters");
    }
}
