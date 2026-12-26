import Bank
open Aeneas Aeneas.Std Result

/-- The total of all balances, as an unbounded whole number. -/
def total (balances : Slice U32) : Nat := (balances.val.map (fun b => b.val)).sum

theorem sum_set (l : List U32) (i : Nat) (x : U32) (h : i < l.length) :
    ((l.set i x).map (fun b => b.val)).sum + (l[i]).val = (l.map (fun b => b.val)).sum + x.val := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]; omega
    | succ i =>
      have := ih i (by simpa using h)
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]; omega

theorem total_set (s : Slice U32) (i : Usize) (x : U32) (h : i.val < s.length) :
    total (s.set i x) + (s.val[i.val]).val = total s + x.val := by
  simp only [total, Slice.set_val_eq]
  exact sum_set s.val i.val x h

theorem transfer_keeps_total (balances : Slice U32) (src dst : Usize) (amount : U32) :
    bank.transfer balances src dst amount ⦃ (_, after) => total after = total balances ⦄ := by
  unfold bank.transfer
  step*
  · simp only [U32.rMax] at *; scalar_tac
  · simp only [U32.rMax] at *
    subst_vars
    simp only [Slice.set_val_eq, List.getElem_set]
    split <;> scalar_tac
  · have h1 := total_set balances src i3 (by scalar_tac)
    have h2 := total_set balances1 dst _ (by scalar_tac)
    simp only [← balances1_post, ← balances2_post, ← sender_post] at h1 h2
    scalar_tac

#print axioms transfer_keeps_total
