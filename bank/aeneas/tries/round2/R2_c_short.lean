import Bank
open Aeneas Aeneas.Std Result

/-- The total of all balances, as an unbounded whole number. -/
def total (balances : Slice U32) : Nat := (balances.val.map (fun b => b.val)).sum

/-- Writing one account changes the total by the difference between the new and the old balance. -/
theorem total_set (s : Slice U32) (i : Usize) (x : U32) (h : i.val < s.length) :
    total (s.set i x) + (s.val[i.val]).val = total s + x.val := by
  simp only [total, Slice.set_val_eq]
  generalize s.val = l at *
  generalize i.val = n at *
  induction l generalizing n <;> cases n <;> grind

theorem transfer_keeps_total (balances : Slice U32) (src dst : Usize) (amount : U32) :
    bank.transfer balances src dst amount ⦃ (_, after) => total after = total balances ⦄ := by
  unfold bank.transfer
  step*
  all_goals grind [total_set, U32.rMax]

#print axioms transfer_keeps_total
