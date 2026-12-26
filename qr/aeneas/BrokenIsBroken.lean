import Qr
open Aeneas Aeneas.Std Result

/-! Separate from the promise: only for the BROKEN version. Lean proves that the promise is false for it. -/

/-- store.example.com, 17 letters -/
def shop : Slice U8 := Slice.from [115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 46#u8, 101#u8, 120#u8, 97#u8,
  109#u8, 112#u8, 108#u8, 101#u8, 46#u8, 99#u8, 111#u8, 109#u8] (by simp; scalar_tac)

theorem promise_is_false : ¬ ∀ text : Slice U8, text.length ≤ 17 →
    (do let code ← qr.write text; qr.read code)
      ⦃ n buf => n.val = text.length ∧ buf.val.take n.val = text.val ⦄ := by
  intro promise
  have len : shop.val.length = 17 := by simp [shop]
  obtain ⟨⟨n, buf⟩, h⟩ := WP.spec_exists (promise shop (by scalar_tac))
  have same : buf.val.take n.val = shop.val := h.2
  have := congrArg List.length same
  have room : buf.val.length = 16 := by simp
  rw [List.length_take, room, len] at this
  omega
#print axioms promise_is_false
