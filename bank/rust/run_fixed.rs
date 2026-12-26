// A tiny bank. The receiver's balance is read again after the money has left the sender.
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
    balances[to] = balances[to] + amount;
    true
}

fn main() {
    let mut b = [100, 50, 20];
    for i in 1..=5 {
        let all = b[0];
        transfer(&mut b, 0, 0, all);
        println!("transfer {i}   me: {:<4}  total: {}", b[0], b.iter().sum::<u32>());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn moves_money() { let mut b = [100, 50, 20]; assert!(transfer(&mut b, 0, 1, 30)); assert_eq!(b, [70, 80, 20]); }
    #[test]
    fn keeps_the_total() { let mut b = [100, 50, 20]; transfer(&mut b, 1, 2, 50); assert_eq!(b.iter().sum::<u32>(), 170); }
    #[test]
    fn refuses_when_poor() { let mut b = [100, 50, 20]; assert!(!transfer(&mut b, 2, 0, 21)); assert_eq!(b, [100, 50, 20]); }
    #[test]
    fn refuses_overflow() { let mut b = [100, u32::MAX, 20]; assert!(!transfer(&mut b, 0, 1, 1)); assert_eq!(b[0], 100); }
}
