module
prelude
import Init.Omega
import Init.Data.BitVec.Bootstrap
import Init.Data.List.Lemmas
public import Expected
import Anneal.MirWp.Execution

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! Part 1: what one 32-bit number, one sum, one difference and one halving mean. -/

private abbrev u (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
private abbrev T : MirTy := .int .i32 false

private theorem small (n : Nat) (h : n < 4294967296) : (BitVec.ofNat 128 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega

private theorem trunc_ofNat {n : Nat} (h : n < 4294967296) :
    truncateBits .i32 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply truncateBits_of_toNat_lt
  rw [small n h]; exact h

private theorem check_u {n : Nat} (h : n < 4294967296) : checkVal (u n) T = true :=
  checkVal_int_iff.mpr ⟨_, rfl, trunc_ofNat h⟩

private theorem decode_u {n : Nat} (h : n < 4294967296) :
    decodeScalar ⟨.i32, false, BitVec.ofNat 128 n⟩ = (n : Int) := by
  change Int.ofNat (truncateBits .i32 (BitVec.ofNat 128 n)).toNat = _
  rw [trunc_ofNat h, small n h]; rfl

/-- Storing an integer in 32 bits keeps it modulo 2^32. -/
private theorem wrap {i : Int} {r : Nat} (h : (r : Int) = i % 4294967296) :
    truncateBits .i32 (bvOfInt 128 i) = BitVec.ofNat 128 r := by
  apply bitVec_eq_of_toNat_eq
  rw [toNat_truncateBits]
  have hI : ∀ k : Nat, intEmod i (Int.ofNat k) = i % (k : Int) := by
    intro k; cases i <;> rfl
  have hP : ((Nat.pow 2 128 : Nat) : Int) = 340282366920938463463374607431768211456 := by decide
  unfold bvOfInt
  rw [hI, hP, small r (by omega), BitVec.toNat_ofNat]
  change _ % 4294967296 = r
  omega

private theorem add_u {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBinOp .add (u a) (u b) = .ok (u ((a + b) % 4294967296)) := by
  have h := evalBinOp_unsigned_add .i32 (BitVec.ofNat 128 a) (BitVec.ofNat 128 b)
  rw [decode_u ha, decode_u hb, wrap (r := (a + b) % 4294967296) (by omega)] at h
  exact h

private theorem sub_u {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBinOp .sub (u a) (u b) = .ok (u ((a + 4294967296 - b) % 4294967296)) := by
  have h : evalBinOp .sub (u a) (u b) = .ok (.scalar ⟨.i32, false,
      truncateBits .i32 (bvOfInt 128 (decodeScalar ⟨.i32, false, BitVec.ofNat 128 a⟩ -
        decodeScalar ⟨.i32, false, BitVec.ofNat 128 b⟩))⟩) := by
    unfold evalBinOp evalArithOp truncateScalar
    simp [BinOp.isShift, BinOp.isUnchecked, BinOp.isOverflowing, IntWidth.beq]
  rw [decode_u ha, decode_u hb, wrap (r := (a + 4294967296 - b) % 4294967296) (by omega)] at h
  exact h

private theorem half_u {a : Nat} (ha : a < 4294967296) :
    evalBinOp .div (u a) (u 2) = .ok (u (a / 2)) := by
  have h : evalBinOp .div (u a) (u 2) = .ok (.scalar ⟨.i32, false,
      truncateBits .i32 (bvOfInt 128 ((a / 2 : Nat) : Int))⟩) := by
    unfold evalBinOp evalArithOp truncateScalar
    simp only [decode_u ha, decode_u (n := 2) (by decide)]
    simp [BinOp.isShift, BinOp.isUnchecked, BinOp.isOverflowing, IntWidth.beq, intTdiv]
    rfl
  rw [wrap (r := a / 2) (by omega)] at h
  exact h

/-! Part 2: walk through the compiler's steps, one by one. -/

private theorem write_u (ls ls' : List LocalSlot) (i : LocalId) {n : Nat} (h : n < 4294967296)
    (old : Option Val) (hOld : Trusted.MirSemantics.getElem? ls i = some (.immediate old))
    (hSet : setElem? ls i (.immediate (some (u n))) = some ls') :
    writePlace ls entryMemory i T (u n) = .ok (ls', entryMemory) := by
  unfold writePlace
  rw [ite_bool_false (by rw [check_u h]; rfl), hOld, hSet]

private theorem step_assign {body : Body} {b s : Nat} {bb : BasicBlock} {i : LocalId}
    {rv : Rvalue} {v : Val} {ls ls₁ ls₂ : List LocalSlot}
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hst : Trusted.MirSemantics.getElem? bb.statements s = some (.assign ⟨i, []⟩ rv))
    (hty : Trusted.MirSemantics.getElem? body.locals i = some T)
    (hrv : evalRvalue body.locals ls entryMemory T rv = .ok (v, ls₁, entryMemory))
    (hw : writePlace ls₁ entryMemory i T v = .ok (ls₂, entryMemory)) :
    evalStep (bodyProg body) 0 (mkState b s ls) = .step (mkState b (s + 1) ls₂) := by
  unfold evalStep bodyProg evalStatement activeFrameBody attachCallers
  dsimp only [mkState, Trusted.MirSemantics.getElem?]
  rw [hbb]; dsimp only
  rw [hst]; dsimp only
  rw [ite_bool_false (rfl : (!([] : List _).isEmpty) = false)]
  rw [hty]; dsimp only
  rw [hrv]; dsimp only
  rw [hw]

private theorem executes {a b d h r : Nat}
    (ha : a < 4294967296) (hb : b < 4294967296) (hd : d < 4294967296)
    (hh : h < 4294967296) (hr : r < 4294967296)
    (sub : evalBinOp .sub (u b) (u a) = .ok (u d))
    (half : evalBinOp .div (u d) (u 2) = .ok (u h))
    (add : evalBinOp .add (u a) (u h) = .ok (u r)) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0 [u a, u b] 0 Captured.body_0.locals)) (u r) := by
  let n : LocalSlot := .immediate none
  let x : LocalSlot := .immediate (some (u a))
  let y : LocalSlot := .immediate (some (u b))
  let z : LocalSlot := .immediate (some (u d))
  let q : LocalSlot := .immediate (some (u h))
  let t : LocalSlot := .immediate (some (.bool false))
  let D : LocalSlot := .dead
  have s1 : evalStep (bodyProg Captured.body_0) 0 (mkState 0 1 [n, x, y, n, D, D, D, D, n]) =
      .step (mkState 0 2 [n, x, y, x, D, D, D, D, n]) :=
    step_assign rfl rfl rfl rfl (write_u _ _ 3 ha none rfl rfl)
  have s5 : evalStep (bodyProg Captured.body_0) 0 (mkState 0 5 [n, x, y, x, n, n, n, D, n]) =
      .step (mkState 0 6 [n, x, y, x, n, n, y, D, n]) :=
    step_assign rfl rfl rfl rfl (write_u _ _ 6 hb none rfl rfl)
  have s7 : evalStep (bodyProg Captured.body_0) 0 (mkState 0 7 [n, x, y, x, n, n, y, n, n]) =
      .step (mkState 0 8 [n, x, y, x, n, n, y, x, n]) :=
    step_assign rfl rfl rfl rfl (write_u _ _ 7 ha none rfl rfl)
  have s8 : evalStep (bodyProg Captured.body_0) 0 (mkState 0 8 [n, x, y, x, n, n, y, x, n]) =
      .step (mkState 0 9 [n, x, y, x, n, z, n, n, n]) := by
    refine step_assign (v := u d) (ls₁ := [n, x, y, x, n, n, n, n, n]) rfl rfl rfl ?_
      (write_u _ _ 5 hd none rfl rfl)
    unfold evalRvalue
    change (match evalBinOp .sub (u b) (u a) with
      | .error k => Except.error k
      | .ok r => Except.ok (r, ([n, x, y, x, n, n, n, n, n] : List LocalSlot), entryMemory)) = _
    rw [sub]
  have r0 : evalStep (bodyProg Captured.body_0) 0 (mkState 1 0 [n, x, y, x, n, z, D, D, n]) =
      .step (mkState 1 1 [n, x, y, x, q, n, D, D, n]) := by
    refine step_assign (v := u h) (ls₁ := [n, x, y, x, n, n, D, D, n]) rfl rfl rfl ?_
      (write_u _ _ 4 hh none rfl rfl)
    unfold evalRvalue
    change (match evalBinOp .div (u d) (u 2) with
      | .error k => Except.error k
      | .ok r => Except.ok (r, ([n, x, y, x, n, n, D, D, n] : List LocalSlot), entryMemory)) = _
    rw [half]
  have r2 : evalStep (bodyProg Captured.body_0) 0 (mkState 1 2 [n, x, y, x, q, D, D, D, n]) =
      .step (mkState 1 3 [.immediate (some (u r)), x, y, n, n, D, D, D, n]) := by
    refine step_assign (v := u r) (ls₁ := [n, x, y, n, n, D, D, D, n])
      rfl rfl rfl ?_ (write_u _ _ 0 hr none rfl rfl)
    unfold evalRvalue
    change (match evalBinOp .add (u a) (u h) with
      | .error k => Except.error k
      | .ok r => Except.ok (r, ([n, x, y, n, n, D, D, D, n] : List LocalSlot), entryMemory)) = _
    rw [add]
  exact .next (next := mkState 0 1 [n, x, y, n, D, D, D, D, n]) rfl (.next s1
    (.next (next := mkState 0 3 [n, x, y, x, n, D, D, D, n]) rfl
    (.next (next := mkState 0 4 [n, x, y, x, n, n, D, D, n]) rfl
    (.next (next := mkState 0 5 [n, x, y, x, n, n, n, D, n]) rfl
    (.next s5
    (.next (next := mkState 0 7 [n, x, y, x, n, n, y, n, n]) rfl
    (.next s7 (.next s8
    (.next (next := mkState 0 10 [n, x, y, x, n, z, n, D, n]) rfl
    (.next (next := mkState 0 11 [n, x, y, x, n, z, D, D, n]) rfl
    (.next (next := mkState 0 12 [n, x, y, x, n, z, D, D, t]) rfl
    (.next (next := mkState 1 0 [n, x, y, x, n, z, D, D, n]) rfl
    (.next r0
    (.next (next := mkState 1 2 [n, x, y, x, q, D, D, D, n]) rfl
    (.next r2
    (.next (next := mkState 1 4 [.immediate (some (u r)), x, y, n, D, D, D, D, n]) rfl
    (.next (next := mkState 1 5 [.immediate (some (u r)), x, y, D, D, D, D, D, n]) rfl
    (.ret rfl))))))))))))))))))

/-- Every pair of u32 numbers runs to the end without undefined behaviour. -/
private theorem runs {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0 [u a, u b] 0 Captured.body_0.locals))
      (u ((a + (b + 4294967296 - a) % 4294967296 / 2) % 4294967296)) :=
  executes ha hb (Nat.mod_lt _ (by decide)) (by omega) (Nat.mod_lt _ (by decide))
    (sub_u hb ha) (half_u (Nat.mod_lt _ (by decide))) (add_u ha (by omega))

private theorem as_u {bits : BitVec 128} (h : truncateBits .i32 bits = bits) :
    bits.toNat < 4294967296 ∧ bits = BitVec.ofNat 128 bits.toNat := by
  have hlt : bits.toNat < 4294967296 := by
    rw [← h, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
  exact ⟨hlt, bitVec_eq_of_toNat_eq (small _ hlt).symm⟩

/-! Part 3: the two things Anneal asks for: always safe, and always the right answer. -/

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | zero =>
      injection found with hEq
      subst hEq
      refine bodyVerified_of_safe rfl rfl (fun args valid _ => ?_)
      unfold ValidEntryArgs at valid
      change checkArgsMatch args [T, T] = true at valid
      rw [checkArgsMatch_cons_iff] at valid
      let ⟨v₁, rest₁, hCons₁, hv₁, hRest₁⟩ := valid
      rw [checkArgsMatch_cons_iff] at hRest₁
      let ⟨v₂, rest₂, hCons₂, hv₂, hNil⟩ := hRest₁
      rw [checkArgsMatch_nil_iff] at hNil
      subst hCons₁; subst hCons₂; subst hNil
      rw [checkVal_int_iff] at hv₁ hv₂
      let ⟨b₁, hEq₁, hT₁⟩ := hv₁
      let ⟨b₂, hEq₂, hT₂⟩ := hv₂
      subst hEq₁; subst hEq₂
      rw [(as_u hT₁).2, (as_u hT₂).2]
      exact executes_safe (runs (as_u hT₁).1 (as_u hT₂).1)
    | succ id => cases found
  · refine ⟨Captured.body_0, rfl, fun lo hi hT₁ hT₂ hle => ?_⟩
    have h := runs (as_u hT₁).1 (as_u hT₂).1
    have h1 := (as_u hT₁).1
    have h2 := (as_u hT₂).1
    have hMid : (lo.toNat + (hi.toNat + 4294967296 - lo.toNat) % 4294967296 / 2) % 4294967296 =
        (lo.toNat + hi.toNat) / 2 := by omega
    rw [hMid] at h
    unfold u at h
    rw [← (as_u hT₁).2, ← (as_u hT₂).2] at h
    refine behavior_of_returns rfl rfl ?_ (executes_returns h)
    unfold ValidEntryArgs
    change checkArgsMatch [.scalar ⟨.i32, false, lo⟩, .scalar ⟨.i32, false, hi⟩] [T, T] = true
    rw [checkArgsMatch_cons_iff]
    refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨lo, rfl, hT₁⟩, ?_⟩
    rw [checkArgsMatch_cons_iff]
    exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨hi, rfl, hT₂⟩, rfl⟩

end Proof
