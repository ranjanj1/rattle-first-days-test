// Source: https://github.com/anthropics/rattle/issues/335
// Reported: rustc -O prints 1; Rattle (unproved and proved) prints 2, because the method call picks Vec's own try_push instead of the user trait.
trait LimitedPush {
    fn try_push(&mut self, value: u8) -> Result<(), u8>;
}

impl LimitedPush for Vec<u8> {
    fn try_push(&mut self, value: u8) -> Result<(), u8> {
        if self.len() >= 1 {
            return Err(value);
        }
        self.push(value);
        Ok(())
    }
}

fn main() {
    let mut v = Vec::with_capacity(2);
    v.push(1u8);
    let _ = v.try_push(2u8);
    println!("{}", v.len());
}
