import Bank
open Aeneas Aeneas.Std Result

/-! Sanity check of the notation: a call that panics, or never finishes, does not satisfy any `⦃ ... ⦄`. -/
example : ¬ ((fail .panic : Result Nat) ⦃ _ => True ⦄) := by simp
example : ¬ ((div : Result Nat) ⦃ _ => True ⦄) := by simp
example (x : Nat) : (ok x) ⦃ r => r = x ⦄ := by simp
