# The broken and the lazy versions are the correct file with one line changed or added, nothing else.
import pathlib
here = pathlib.Path(__file__).parent
fixed = (here / "qr_fixed.rs").read_text()
def once(s, a, b):
    assert s.count(a) == 1, a
    return s.replace(a, b)
good = next(l for l in (here / "../core/qr_fixed.rs").read_text().splitlines() if "ROOM: usize" in l)
bad = next(l for l in (here / "../core/qr_broken.rs").read_text().splitlines() if "ROOM: usize" in l)
(here / "qr_broken.rs").write_text(once(fixed, good, bad))
start = "    let n = if text.len() < ROOM { text.len() } else { ROOM };\n"
(here / "qr_lazy.rs").write_text(once(fixed, start, '    let text: &[u8] = &[0x68, 0x65, 0x6C, 0x6C, 0x6F]; // always "hello"\n' + start))
# A second lazy version that tells the truth about itself, so that only the promise can refuse it.
lazy = (here / "qr_lazy.rs").read_text()
says = """        length(code@) == cut(text.len() as int),
        forall|j| 0 <= j < cut(text.len() as int) ==> letter(code@, j) == #[trigger] text@[j],
"""
(here / "qr_lazy_honest.rs").write_text(once(lazy, says, "        length(code@) == 5,\n        letter(code@, 0) == 0x68, // h, and so on\n"))
# Extra checks, not part of the result.
broken = (here / "qr_broken.rs").read_text()
(here / "extra/broken_16_letters.rs").write_text(once(broken, "text.len() <= 17,", "text.len() <= 16,"))
(here / "extra/room_too_big.rs").write_text(once(fixed, "SIZE - 2; // the header and the end mark take 2 bytes", "SIZE - 1; // too big on purpose"))
