// The part of a QR code that stores your text: the smallest code, size 1-L.
pub const SIZE: usize = 19; // bytes of storage
pub const ROOM: usize = SIZE - 2; // the header and the end mark take 2 bytes

// Text in, QR bytes out. Longer text is cut to fit.
pub fn write(text: &[u8]) -> [u8; SIZE] {
    let n = if text.len() < ROOM { text.len() } else { ROOM };
    let mut out = [0u8; SIZE];
    out[0] = 0x40 | (n as u8 >> 4); // 4 = "plain bytes", then the length
    out[1] = (n as u8) << 4;
    let mut i = 0;
    while i < n {
        out[i + 1] |= text[i] >> 4;
        out[i + 2] = text[i] << 4;
        i += 1;
    }
    let mut pad = 0xEC;
    let mut k = n + 2;
    while k < SIZE {
        out[k] = pad;
        pad ^= 0xFD; // 0xEC, 0x11, 0xEC, ...
        k += 1;
    }
    out
}

// What a scanner does with those bytes: the length, and the letters.
pub fn read(code: &[u8; SIZE]) -> (usize, [u8; ROOM]) {
    let mut text = [0u8; ROOM];
    let mut n = ((code[0] & 0x0F) << 4 | code[1] >> 4) as usize;
    if n > ROOM {
        n = ROOM;
    }
    let mut i = 0;
    while i < n {
        text[i] = code[i + 1] << 4 | code[i + 2] >> 4;
        i += 1;
    }
    (n, text)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(18)]
fn the_same_text_comes_back() {
    let letters: [u8; 17] = kani::any();
    let len: usize = kani::any();
    if len <= 17 {
        kani::cover!(len == 0, "the empty text is included");
        kani::cover!(len == 17, "a text of 17 bytes is included");
        let text = &letters[..len];
        let (n, buffer) = read(&write(text));
        assert!(n == text.len(), "not the same length");
        assert!(&buffer[..n] == text, "not the same letters");
    }
}
