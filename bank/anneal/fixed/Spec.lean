module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Placeholder used only for the first run, which asks: does Anneal capture this program at all? -/
def specs : SpecsV2 := ⟨fun _ _ => True, fun p => ∃ body, p.bodies = [body]⟩

end Spec

end
