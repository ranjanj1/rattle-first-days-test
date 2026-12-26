import Bank
open Aeneas Aeneas.Std Result

/-! Separate from the promise: only for the BROKEN bank. Lean proves that the promise is false for it. -/

def total (balances : Slice U32) : Nat := (balances.val.map (fun b => b.val)).sum

/-- Three accounts holding 100, 50 and 20: 170 in total. -/
def demo : Slice U32 := Slice.from [100#u32, 50#u32, 20#u32] (by simp; scalar_tac)
theorem before : total demo = 170 := by simp [total, demo]

/-- Account 0 sends its 100 to itself. Afterwards the total is 270. -/
theorem after_transfer :
    bank.transfer demo 0#usize 0#usize 100#u32 ⦃ (_, after) => total after = 270 ⦄ := by
  unfold bank.transfer
  step* <;> simp_all [total, demo, U32.rMax, U32.max_eq]

/-- So the promise is false for this program, and no proof of it can exist. -/
theorem promise_is_false :
    ¬ ∀ (balances : Slice U32) (src dst : Usize) (amount : U32),
        bank.transfer balances src dst amount ⦃ (_, after) => total after = total balances ⦄ := by
  intro promise
  obtain ⟨⟨_, after⟩, h1, h2⟩ :=
    WP.spec_exists (WP.spec_and (promise demo 0#usize 0#usize 100#u32) after_transfer)
  have h1 : total after = total demo := h1
  have h2 : total after = 270 := h2
  rw [before] at h1
  omega

#print axioms promise_is_false

/-- The numbers in `grind`'s failure message: one account holding 1 sends 1 to itself; 1 becomes 2. -/
def one : Slice U32 := Slice.from [1#u32] (by simp; scalar_tac)
theorem one_before : total one = 1 := by simp [total, one]
theorem one_after : bank.transfer one 0#usize 0#usize 1#u32 ⦃ (_, after) => total after = 2 ⦄ := by
  unfold bank.transfer
  step* <;> simp_all [total, one, U32.rMax, U32.max_eq]

#print axioms one_after
