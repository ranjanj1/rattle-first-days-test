module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Balance number `k` of a list of 32-bit numbers that starts at byte `start` of memory block
`block`, read as an ordinary whole number. -/
noncomputable def balance (mem : CallerMemory) (block : AllocId) (start k : Nat) : Option Nat :=
  match loadIndirectV2 (entryMemoryWithCaller mem) (.int .i32 false) ⟨block, start + k * 4⟩ with
  | .ok (some (.scalar s)) => some s.bits.toNat
  | _ => none

/-- The first `n` balances added up. `Nat` has no upper limit, so this sum can never wrap around. -/
noncomputable def sumOf (mem : CallerMemory) (block : AllocId) (start : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 =>
    match sumOf mem block start n, balance mem block start n with
    | some t, some b => some (t + b)
    | _, _ => none

/-- The total of all balances of the list `(ptr, len)`. Only an empty list may have no memory block. -/
noncomputable def total (mem : CallerMemory) (ptr : PtrVal) (len : Nat) : Option Nat :=
  match ptr.allocId with
  | some block => sumOf mem block ptr.offsetBytes.toNat len
  | none => if len = 0 then some 0 else none

/-- The promise. For every call that Rust allows (any list, any length, any `from`, `to`, `amount`):
the list has a total before the call, the call always comes back, and whenever it comes back it
returned normally and the total is the same number as before. -/
def moneyIsKept (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some transfer =>
    ∀ q : Query, ValidEntryArgsV2 transfer q →
      ∃ (balances : PtrVal) (len : UInt64) (rest : List Val) (before : Nat),
        q.args = .slicePtr balances len :: rest ∧
        total q.callerMem balances len.toNat = some before ∧
        (∃ out, BehaviorV2 (entryProgForBody p 0) q out) ∧
        ¬ DivergesV2 (entryProgForBody p 0) q ∧
        ∀ out, BehaviorV2 (entryProgForBody p 0) q out →
          ∃ r : Out, out = .returned r ∧
            total r.callerMem balances len.toNat = some before

/-- `transfer` is safe Rust, so it gets no extra assumption of its own (`True`). -/
def specs : SpecsV2 := ⟨fun _ _ => True, moneyIsKept⟩

end Spec

end
