// A tiny bank. One bug, planted on purpose: send money to yourself and you get richer.
pub fn transfer(
    balances: &mut [u32],
    from: usize,
    to: usize,
    amount: u32,
) -> bool {
    if from >= balances.len() || to >= balances.len() {
        return false;
    }
    let sender = balances[from];
    let receiver = balances[to];
    if sender < amount || receiver > u32::MAX - amount {
        return false;
    }
    balances[from] = sender - amount;
    balances[to] = receiver + amount;
    true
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
