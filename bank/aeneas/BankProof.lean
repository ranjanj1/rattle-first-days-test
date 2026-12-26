import Bank
open Aeneas Aeneas.Std Result

/-! The same file is checked against both banks. Only `Bank.lean`, which Aeneas writes from the Rust, differs. -/

-- PROMISE, part 1: the total of all balances, as an unbounded whole number.
def total (balances : Slice U32) : Nat := (balances.val.map (fun b => b.val)).sum

-- PROOF, helper 1: writing one entry of a list changes its sum by the new value minus the old one.
theorem sum_set (l : List U32) (i : Nat) (x : U32) (h : i < l.length) :
    ((l.set i x).map (fun b => b.val)).sum + (l[i]).val = (l.map (fun b => b.val)).sum + x.val := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih => cases i <;> grind

-- PROOF, helper 2: the same, for the total of a bank.
theorem total_set (s : Slice U32) (i : Usize) (x : U32) (h : i.val < s.length) :
    total (s.set i x) + (s.val[i.val]).val = total s + x.val := by
  simpa [total] using sum_set s.val i.val x h

-- PROMISE, part 2: for any list and any inputs, the call finishes without panicking
-- (that is what `⦃ ... ⦄` says) and the total after it is the total before it.
theorem transfer_keeps_total (balances : Slice U32) (src dst : Usize) (amount : U32) :
    bank.transfer balances src dst amount ⦃ (_, after) => total after = total balances ⦄ := by
  -- PROOF
  unfold bank.transfer
  step* <;> grind [total_set, U32.rMax]

#print axioms transfer_keeps_total
