pub fn last(text: &[u8]) -> u8 {
    let mut x = 0;
    let mut i = 0;
    while i < text.len() {
        x = text[i];
        i += 1;
    }
    x
}
