import Bank
open Aeneas Aeneas.Std Result

/-- The total of all balances, as an unbounded whole number. -/
def total (balances : Slice U32) : Nat := (balances.val.map (fun b => b.val)).sum

/-- Writing one account changes the total by the difference between the new and the old balance. -/
theorem total_set (s : Slice U32) (i : Usize) (x : U32) (h : i.val < s.length) :
    total (s.set i x) + (s.val[i.val]).val = total s + x.val := by
  have key : ∀ (l : List U32) (n : Nat) (h : n < l.length),
      ((l.set n x).map (fun b => b.val)).sum + (l[n]).val
        = (l.map (fun b => b.val)).sum + x.val := by
    intro l
    induction l with
    | nil => intro n h; simp at h
    | cons a l ih =>
      intro n h
      cases n with
      | zero => simp <;> omega
      | succ n => have := ih n (by simpa using h); simp <;> omega
  simpa [total] using key s.val i.val h

theorem transfer_keeps_total (balances : Slice U32) (src dst : Usize) (amount : U32) :
    bank.transfer balances src dst amount ⦃ (_, after) => total after = total balances ⦄ := by
  unfold bank.transfer
  step*
  all_goals simp_all [List.getElem_set]
  all_goals first
    | scalar_tac
    | (split <;> scalar_tac)
    | grind [total_set]
