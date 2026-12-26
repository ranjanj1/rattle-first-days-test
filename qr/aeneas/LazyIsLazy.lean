import Qr
open Aeneas Aeneas.Std Result

/-! Separate from the promise: only for the LAZY version. Lean proves that the promise is false for it:
`write` gives the same bytes for two different texts. -/

def empty : Slice U8 := Slice.from [] (by simp)
def one : Slice U8 := Slice.from [65#u8] (by simp; scalar_tac)

theorem promise_is_false : ¬ ∀ text : Slice U8, text.length ≤ 17 →
    (do let code ← qr.write text; qr.read code)
      ⦃ n buf => n.val = text.length ∧ buf.val.take n.val = text.val ⦄ := by
  intro promise
  have p0 := promise empty (by simp [empty])
  have p1 := promise one (by simp [one])
  rw [show qr.write empty = qr.write one from rfl] at p0
  obtain ⟨⟨n, buf⟩, h0, h1⟩ := WP.spec_exists (WP.spec_and p0 p1)
  have e0 : n.val = empty.length := h0.1
  have e1 : n.val = one.length := h1.1
  simp [empty, one] at e0 e1
  omega
#print axioms promise_is_false
