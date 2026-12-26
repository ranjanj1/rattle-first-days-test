use vstd::prelude::*;

verus! {

// The total of all balances, as a whole number that cannot overflow.
pub open spec fn total(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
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
    if from >= balances.len() || to >= balances.len() {
        return false;
    }
    let sender = balances[from];
    let receiver = balances[to];
    if sender < amount || receiver > u32::MAX - amount {
        return false;
    }
    balances[from] = sender - amount;
    balances[to] = balances[to] + amount;
    true
}

fn main() {}

} // verus!
