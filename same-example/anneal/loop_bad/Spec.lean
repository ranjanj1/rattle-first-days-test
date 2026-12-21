module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- For every n up to 65535, `sum_to` returns 1 + 2 + … + n. Written as: twice the result is n * (n + 1). -/
def specs : Specs :=
  { safety := fun _ _ => True
    property := fun program =>
      ∃ body, program.bodies = [body] ∧
        ∀ n : BitVec 128,
          truncateBits .i32 n = n →
          n.toNat ≤ 65535 →
          ∃ result : Nat, result < 4294967296 ∧ 2 * result = n.toNat * (n.toNat + 1) ∧
            Behavior (entryProgForBody program 0)
              { args := [.scalar ⟨.i32, false, n⟩] }
              (.returned ⟨.scalar ⟨.i32, false, BitVec.ofNat 128 result⟩, ⟨[]⟩⟩) }

end Spec

end
