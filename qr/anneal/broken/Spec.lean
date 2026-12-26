module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted Trusted.MirAst Trusted.MirSemantics

/-- Byte number `k` of the bytes that `ptr` points to in memory `mem`, as an ordinary number. -/
noncomputable def byteAt (mem : CallerMemory) (ptr : PtrVal) (k : Nat) : Option Nat :=
  match ptr.allocId with
  | none => none
  | some block =>
    match loadIndirectV2 (entryMemoryWithCaller mem) (.int .i8 false)
        ⟨block, ptr.offsetBytes.toNat + k⟩ with
    | .ok (some (.scalar s)) => some s.bits.toNat
    | _ => none

/-- Element number `k` of an array of numbers. -/
noncomputable def item (array : Val) (k : Nat) : Option Nat :=
  match array with
  | .array l =>
    match MirSemantics.getElem? l k with
    | some (.scalar s) => some s.bits.toNat
    | _ => none
  | _ => none

/-- Calling function number `i` with the inputs `q` always comes back, never by a panic, and what
it returns is `good`. -/
def Returns (p : Program) (i : DefId) (q : Query) (good : Val → Prop) : Prop :=
  (∃ out, BehaviorV2 (entryProgForBody p i) q out) ∧
  ¬ DivergesV2 (entryProgForBody p i) q ∧
  ∀ out, BehaviorV2 (entryProgForBody p i) q out → ∃ r : Out, out = .returned r ∧ good r.ret

/-- `r` is a call of `read` that Rust allows, on a reference to the 19 bytes `storage`. -/
def OnBytes (read : Body) (storage : Val) (r : Query) : Prop :=
  ValidEntryArgsV2 read r ∧ ∃ ptr : PtrVal, r.args = [.ptr ptr] ∧
    ∀ k, k < 19 → byteAt r.callerMem ptr k = item storage k

/-- The promise: `read(&write(text))` gives the text back. For every call of `write` that Rust
allows with a text of 0 to 17 bytes, `write` returns some 19 bytes. `read` can be called on a
reference to those 19 bytes, and every such call returns `(n, buffer)` where `n` is the length
of the text and the first `n` bytes of `buffer` are the bytes of the text. -/
def textComesBack (p : Program) : Prop :=
  match MirSemantics.getElem? p.bodies 0, MirSemantics.getElem? p.bodies 1 with
  | some write, some read =>
    ∀ w : Query, ValidEntryArgsV2 write w →
      ∃ (text : PtrVal) (len : UInt64), w.args = [.slicePtr text len] ∧
        (len.toNat ≤ 17 → Returns p 0 w fun storage =>
          (∃ r, OnBytes read storage r) ∧
          ∀ r, OnBytes read storage r →
            Returns p 1 r fun result =>
              ∃ n buffer : Val, result = .tuple [n, buffer] ∧
                n = .scalar ⟨.isize, false, BitVec.ofNat 128 len.toNat⟩ ∧
                ∀ k, k < len.toNat → ∃ byte,
                  byteAt w.callerMem text k = some byte ∧ item buffer k = some byte)
  | _, _ => False

/-- `write` and `read` are safe Rust, so they get no extra assumption of their own (`True`). -/
def specs : SpecsV2 := ⟨fun _ _ => True, textComesBack⟩

end Spec

end
