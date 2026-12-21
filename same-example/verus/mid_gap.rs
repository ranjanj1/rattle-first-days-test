use vstd::prelude::*;
verus! {
fn mid(lo: u32, hi: u32) -> (r: u32)
    requires lo <= hi,
    ensures r == (lo + hi) / 2,
{
    lo + (hi - lo) / 2
}
fn main() {}
}
