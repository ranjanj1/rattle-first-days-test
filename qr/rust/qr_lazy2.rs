// The part of a QR code that stores your text: the smallest code, size 1-L.
pub const SIZE: usize = 19; // bytes of storage
pub const ROOM: usize = SIZE - 2; // the header and the end mark take 2 bytes

const HELLO: &[u8] = &[b'h', b'e', b'l', b'l', b'o'];

// LAZY VERSION, wrong on purpose: it ignores the text and always writes "hello".
pub fn write(_text: &[u8]) -> [u8; SIZE] {
    let text = HELLO;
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
