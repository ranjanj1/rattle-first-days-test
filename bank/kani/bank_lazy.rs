// A lazy bank: it never moves any money. The total still never changes, so the promise still holds.
pub fn transfer(
    balances: &mut [u32],
    from: usize,
    to: usize,
    amount: u32,
) -> bool {
    false
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn total_never_changes() {
    let mut bank: [u32; 3] = kani::any();
    let before = total(&bank);

    let from = kani::any();
    let to = kani::any();
    let amount = kani::any();
    transfer(&mut bank, from, to, amount);

    assert!(total(&bank) == before, "the total changed");
}

#[cfg(kani)]
fn total(bank: &[u32]) -> u64 {
    bank.iter().map(|&b| b as u64).sum()
}
