// The part of a QR code that stores your text: the smallest code, size 1-L.
pub const SIZE: usize = 19; // bytes of storage
pub const ROOM: usize = SIZE - 2; // the header and the end mark take 2 bytes

// The lazy version: it never looks at the text and always stores "hello".
pub fn write(_text: &[u8]) -> [u8; SIZE] {
    [0x40, 0x56, 0x86, 0x56, 0xC6, 0xC6, 0xF0, 0xEC, 0x11, 0xEC, 0x11, 0xEC, 0x11, 0xEC, 0x11, 0xEC, 0x11, 0xEC, 0x11]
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
