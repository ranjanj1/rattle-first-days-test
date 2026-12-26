module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Placeholder: this run only asks whether Anneal can read the code. -/
def specs : SpecsV2 := ⟨fun _ _ => True, fun p => p.bodies ≠ []⟩

end Spec

end
