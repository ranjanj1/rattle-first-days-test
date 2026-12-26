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
