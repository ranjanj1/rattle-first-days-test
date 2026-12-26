import Bank
open Aeneas Aeneas.Std Result

/-- The total of all balances, as an unbounded whole number. -/
def total (balances : Slice U32) : Nat := (balances.val.map (fun b => b.val)).sum

/-- Three accounts holding 100, 50 and 20: 170 in total. -/
def demo : Slice U32 := Slice.from [100#u32, 50#u32, 20#u32] (by simp; scalar_tac)
theorem before : total demo = 170 := by simp [total, demo]

/-- Account 0 sends its 100 to itself. Afterwards the total is 270. -/
theorem after_a : bank.transfer demo 0#usize 0#usize 100#u32 ⦃ (_, after) => total after = 270 ⦄ := by
  unfold bank.transfer
  step* <;> simp_all [total, demo, U32.rMax, U32.max_eq]

theorem after_b : bank.transfer demo 0#usize 0#usize 100#u32 ⦃ (_, after) => total after = 270 ⦄ := by
  unfold bank.transfer
  step* <;> simp_all [total, demo, U32.rMax] <;> scalar_tac

/-- So the promise is false for this program: no proof of it can exist. -/
theorem promise_is_false :
    ¬ ∀ (balances : Slice U32) (src dst : Usize) (amount : U32),
        bank.transfer balances src dst amount ⦃ (_, after) => total after = total balances ⦄ := by
  intro promise
  obtain ⟨⟨_, after⟩, h1, h2⟩ := WP.spec_exists (WP.spec_and (promise demo 0#usize 0#usize 100#u32) after_a)
  simp only [WP.uncurry'_pair, before] at h1 h2
  omega

#print axioms promise_is_false
