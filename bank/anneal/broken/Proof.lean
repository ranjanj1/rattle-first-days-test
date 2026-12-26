module
prelude
public import Expected

namespace Proof

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩

end Proof
