module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- For every pair of u32 numbers with `lo ≤ hi`, `mid` returns their exact average, rounded down. -/
def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ body, program.bodies = [body] ∧
        ∀ lo hi : BitVec 128,
          truncateBits .i32 lo = lo →
          truncateBits .i32 hi = hi →
          lo.toNat ≤ hi.toNat →
          Behavior (entryProgForBody program 0)
            { args := [.scalar ⟨.i32, false, lo⟩, .scalar ⟨.i32, false, hi⟩] }
            (.returned ⟨.scalar ⟨.i32, false,
              BitVec.ofNat 128 ((lo.toNat + hi.toNat) / 2)⟩, ⟨[]⟩⟩) }

end Spec

end
