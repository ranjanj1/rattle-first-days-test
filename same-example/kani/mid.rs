#[cfg(kani)]
#[kani::proof]
fn check_mid_gap() {
    let lo: u32 = kani::any();
    let hi: u32 = kani::any();
    kani::assume(lo <= hi);
    let r = lo + (hi - lo) / 2;
    assert!(r as u64 == (lo as u64 + hi as u64) / 2);
}
#[cfg(kani)]
#[kani::proof]
fn check_mid_sum() {
    let lo: u32 = kani::any();
    let hi: u32 = kani::any();
    kani::assume(lo <= hi);
    let r = (lo + hi) / 2;
    assert!(r as u64 == (lo as u64 + hi as u64) / 2);
}
fn main() {}
