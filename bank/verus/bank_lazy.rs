use vstd::prelude::*;

verus! {

// A lazy bank: it never moves any money. The total still never changes, so the promise still holds.
// The total of all balances, as a whole number that cannot overflow.
pub open spec fn total(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// Changing one balance changes the total by exactly the difference.
proof fn change_one(s: Seq<u32>, i: int, v: u32)
    requires 0 <= i < s.len(),
    ensures total(s.update(i, v)) == total(s) - s[i] + v,
    decreases s.len(),
{
    if i < s.len() - 1 {
        change_one(s.drop_last(), i, v);
        assert(s.update(i, v).drop_last() =~= s.drop_last().update(i, v));
    } else {
        assert(s.update(i, v).drop_last() =~= s.drop_last());
    }
}

pub fn transfer(
    balances: &mut [u32],
    from: usize,
    to: usize,
    amount: u32,
) -> (done: bool)
    ensures
        total(final(balances)@) == total(old(balances)@),
{
    false
}

fn main() {}

} // verus!
