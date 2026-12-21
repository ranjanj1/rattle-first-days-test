pub fn biggest(xs: &[u32]) -> u32 {
    let mut best = 0;
    let mut i = 0;
    while i < xs.len() {
        if xs[i] > best {
            best = xs[i];
        }
        i += 1;
    }
    best
}
