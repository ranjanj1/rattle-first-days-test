import Bank
open Aeneas Aeneas.Std Result

/-- The total of all balances, as an unbounded whole number. -/
def total (balances : Slice U32) : Nat := (balances.val.map (fun b => b.val)).sum

theorem sum_set (l : List U32) (i : Nat) (x : U32) (h : i < l.length) :
    ((l.set i x).map (fun b => b.val)).sum + (l[i]).val = (l.map (fun b => b.val)).sum + x.val := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih => cases i <;> grind

/-- Writing one account changes the total by the difference between the new and the old balance. -/
theorem total_set (s : Slice U32) (i : Usize) (x : U32) (h : i.val < s.length) :
    total (s.set i x) + (s.val[i.val]).val = total s + x.val := by
  simpa [total] using sum_set s.val i.val x h

theorem transfer_keeps_total (balances : Slice U32) (src dst : Usize) (amount : U32) :
    bank.transfer balances src dst amount ⦃ (_, after) => total after = total balances ⦄ := by
  unfold bank.transfer
  step* <;> simp only [U32.rMax] at * <;> agrind [total_set]

#print axioms transfer_keeps_total
