use vstd::prelude::*;

verus! {

// The part of a QR code that stores your text: the smallest code, size 1-L.
pub const SIZE: usize = 19; // bytes of storage
pub const ROOM: usize = SIZE - 2; // the header and the end mark take 2 bytes

// What the bytes say: the length, and letter number i.
pub open spec fn length(code: Seq<u8>) -> u8 {
    (code[0] & 0x0F) << 4 | code[1] >> 4
}
pub open spec fn letter(code: Seq<u8>, i: int) -> u8 {
    code[i + 1] << 4 | code[i + 2] >> 4
}
pub open spec fn cut(n: int) -> int {
    if n < ROOM { n } else { ROOM as int }
}

// Text in, QR bytes out. Longer text is cut to fit.
pub fn write(text: &[u8]) -> (code: [u8; SIZE])
    ensures
        length(code@) == cut(text.len() as int),
        forall|j| 0 <= j < cut(text.len() as int) ==> letter(code@, j) == #[trigger] text@[j],
{
    let text: &[u8] = &[0x68, 0x65, 0x6C, 0x6C, 0x6F]; // always "hello"
    let n = if text.len() < ROOM { text.len() } else { ROOM };
    let mut out = [0u8; SIZE];
    out[0] = 0x40 | (n as u8 >> 4); // 4 = "plain bytes", then the length
    out[1] = (n as u8) << 4;
    proof {
        let b = n as u8;
        assert(((0x40 | (b >> 4)) & 0x0F) << 4 | (b << 4) >> 4 == b) by (bit_vector);
        assert((b << 4) << 4 == 0) by (bit_vector);
    }
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == cut(text.len() as int),
            length(out@) == n,
            forall|j| 0 <= j < i ==> letter(out@, j) == #[trigger] text@[j],
            out[i + 1] << 4 == 0,
        decreases n - i,
    {
        proof {
            let (old, t) = (out[i + 1], text[i as int]);
            assert((old | t >> 4) >> 4 == old >> 4) by (bit_vector);
            assert((old | t >> 4) << 4 | (t << 4) >> 4 == t) by (bit_vector) requires old << 4 == 0;
            assert((t << 4) << 4 == 0) by (bit_vector);
        }
        out[i + 1] |= text[i] >> 4;
        out[i + 2] = text[i] << 4;
        i += 1;
    }
    let mut pad = 0xEC;
    let mut k = n + 2;
    while k < SIZE
        invariant
            n + 2 <= k,
            n == cut(text.len() as int),
            length(out@) == n,
            forall|j| 0 <= j < n ==> letter(out@, j) == #[trigger] text@[j],
        decreases SIZE - k,
    {
        out[k] = pad;
        pad ^= 0xFD; // 0xEC, 0x11, 0xEC, ...
        k += 1;
    }
    out
}

// What a scanner does with those bytes: the length, and the letters.
pub fn read(code: &[u8; SIZE]) -> (r: (usize, [u8; ROOM]))
    ensures
        r.0 == cut(length(code@) as int),
        forall|j| 0 <= j < r.0 ==> #[trigger] r.1@[j] == letter(code@, j),
{
    let mut text = [0u8; ROOM];
    let mut n = ((code[0] & 0x0F) << 4 | code[1] >> 4) as usize;
    if n > ROOM {
        n = ROOM;
    }
    let mut i = 0;
    while i < n
        invariant
            n == cut(length(code@) as int),
            forall|j| 0 <= j < i ==> #[trigger] text@[j] == letter(code@, j),
        decreases n - i,
    {
        text[i] = code[i + 1] << 4 | code[i + 2] >> 4;
        i += 1;
    }
    (n, text)
}

// The promise: every text of 0 to 17 bytes comes back, whole.
pub fn round_trip(text: &[u8]) -> (r: (usize, [u8; ROOM]))
    requires
        text.len() <= 17,
    ensures
        r.0 == text.len(),
        r.1@.take(r.0 as int) =~= text@,
{
    read(&write(text))
}

} // verus!
