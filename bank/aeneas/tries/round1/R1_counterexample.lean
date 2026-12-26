import Bank
open Aeneas Aeneas.Std Result

def total (balances : Slice U32) : Nat := (balances.val.map (fun b => b.val)).sum

def demo : Slice U32 := Slice.from [100#u32, 50#u32, 20#u32] (by simp; scalar_tac)

example : total demo = 170 := by simp [total, demo]

/-- Account 0 sends all of its 100 to itself. -/
theorem money_from_nothing :
    bank.transfer demo 0#usize 0#usize 100#u32 ⦃ (_, after) => total after = 270 ⦄ := by
  unfold bank.transfer
  step* <;> simp_all [total, demo]
