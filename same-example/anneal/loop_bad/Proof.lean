module
prelude
import Init.Omega
import Init.Data.BitVec.Bootstrap
import Init.Data.List.Lemmas
public import Expected
import Anneal.MirWp.Execution

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! Part 1: what one 32-bit number, one sum and one comparison mean. -/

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

private theorem lt_yes {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) (h : a < b) :
    evalBinOp .lt (u a) (u b) = .ok (.bool true) := by
  have e : evalBinOp .lt (u a) (u b) = .ok (.bool (decide
      (decodeScalar ⟨.i32, false, BitVec.ofNat 128 a⟩ <
        decodeScalar ⟨.i32, false, BitVec.ofNat 128 b⟩))) := rfl
  rw [e, decode_u ha, decode_u hb, decide_eq_true (by omega)]

private theorem lt_no {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296) (h : ¬ a < b) :
    evalBinOp .lt (u a) (u b) = .ok (.bool false) := by
  have e : evalBinOp .lt (u a) (u b) = .ok (.bool (decide
      (decodeScalar ⟨.i32, false, BitVec.ofNat 128 a⟩ <
        decodeScalar ⟨.i32, false, BitVec.ofNat 128 b⟩))) := rfl
  rw [e, decode_u ha, decode_u hb, decide_eq_false (by omega)]

/-! Part 2: walk through the compiler's steps for one lap of the loop. -/

private theorem write_v (ls ls' : List LocalSlot) (i : LocalId) (ty : MirTy) (v : Val)
    (hv : checkVal v ty = true)
    (old : Option Val) (hOld : Trusted.MirSemantics.getElem? ls i = some (.immediate old))
    (hSet : setElem? ls i (.immediate (some v)) = some ls') :
    writePlace ls entryMemory i ty v = .ok (ls', entryMemory) := by
  unfold writePlace
  rw [ite_bool_false (by rw [hv]; rfl), hOld, hSet]

private theorem step_assign {body : Body} {b s : Nat} {bb : BasicBlock} {i : LocalId}
    {ty : MirTy} {rv : Rvalue} {v : Val} {ls ls₁ ls₂ : List LocalSlot}
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hst : Trusted.MirSemantics.getElem? bb.statements s = some (.assign ⟨i, []⟩ rv))
    (hty : Trusted.MirSemantics.getElem? body.locals i = some ty)
    (hrv : evalRvalue body.locals ls entryMemory ty rv = .ok (v, ls₁, entryMemory))
    (hw : writePlace ls₁ entryMemory i ty v = .ok (ls₂, entryMemory)) :
    evalStep (bodyProg body) 0 (mkState b s ls) = .step (mkState b (s + 1) ls₂) := by
  unfold evalStep bodyProg evalStatement activeFrameBody attachCallers
  dsimp only [mkState, Trusted.MirSemantics.getElem?]
  rw [hbb]; dsimp only
  rw [hst]; dsimp only
  rw [ite_bool_false (rfl : (!([] : List _).isEmpty) = false)]
  rw [hty]; dsimp only
  rw [hrv]; dsimp only
  rw [hw]

private abbrev B : Body := Captured.body_0
private abbrev E : LocalSlot := .immediate none
private abbrev D : LocalSlot := .dead
private abbrev S (k : Nat) : LocalSlot := .immediate (some (u k))
private abbrev Un : LocalSlot := .immediate (some .unit)
private abbrev Bo (b : Bool) : LocalSlot := .immediate (some (.bool b))

/-- Block b, step s, and what the thirteen variables hold. -/
private noncomputable abbrev st (N b s : Nat) (a0 a2 a3 a4 a5 a6 a7 a8 a9 a11 : LocalSlot) : State :=
  mkState b s [a0, S N, a2, a3, a4, a5, a6, a7, a8, a9, E, a11, E]

/-- The top of the loop, with the running total and the counter. -/
private noncomputable abbrev top (N t i : Nat) (w : Option Val) : State :=
  st N 1 0 E (S t) (S i) Un (.immediate w) D D D D D

private theorem binop {op : BinOp} {x y z : Val} {ls : List LocalSlot} (h : evalBinOp op x y = .ok z) :
    (match evalBinOp op x y with
      | .error k => Except.error k
      | .ok r => Except.ok (r, ls, entryMemory)) = Except.ok (z, ls, entryMemory) := by
  rw [h]

private theorem enter {N : Nat} {v : Val} (rest : Executes B (top N 0 0 (some .unit)) v) :
    Executes B (st N 0 0 E D D D Un D D D D D) v := by
  have s1 : evalStep (bodyProg B) 0 (st N 0 1 E E D D Un D D D D D) =
      .step (st N 0 2 E (S 0) D D Un D D D D D) :=
    step_assign rfl rfl rfl rfl (write_v _ _ 2 T _ (check_u (by decide)) none rfl rfl)
  have s3 : evalStep (bodyProg B) 0 (st N 0 3 E (S 0) E D Un D D D D D) =
      .step (st N 0 4 E (S 0) (S 0) D Un D D D D D) :=
    step_assign rfl rfl rfl rfl (write_v _ _ 3 T _ (check_u (by decide)) none rfl rfl)
  exact .next (next := st N 0 1 E E D D Un D D D D D) rfl (.next s1
    (.next (next := st N 0 3 E (S 0) E D Un D D D D D) rfl (.next s3
    (.next (next := st N 0 5 E (S 0) (S 0) Un Un D D D D D) rfl (.next rfl rest)))))

/-- The check at the top: is the counter still below N? -/
private theorem check {N t i : Nat} {w : Option Val} {v : Val} (b : Bool)
    (hN : N < 4294967296) (hi : i < 4294967296)
    (lt : evalBinOp .lt (u i) (u N) = .ok (.bool b))
    (rest : Executes B (st N 1 6 E (S t) (S i) Un (.immediate w) (Bo b) E E D D) v) :
    Executes B (top N t i w) v := by
  have s2 : evalStep (bodyProg B) 0 (st N 1 2 E (S t) (S i) Un (.immediate w) E E D D D) =
      .step (st N 1 3 E (S t) (S i) Un (.immediate w) E (S i) D D D) :=
    step_assign rfl rfl rfl rfl (write_v _ _ 7 T _ (check_u hi) none rfl rfl)
  have s4 : evalStep (bodyProg B) 0 (st N 1 4 E (S t) (S i) Un (.immediate w) E (S i) E D D) =
      .step (st N 1 5 E (S t) (S i) Un (.immediate w) E (S i) (S N) D D) :=
    step_assign rfl rfl rfl rfl (write_v _ _ 8 T _ (check_u hN) none rfl rfl)
  have s5 : evalStep (bodyProg B) 0 (st N 1 5 E (S t) (S i) Un (.immediate w) E (S i) (S N) D D) =
      .step (st N 1 6 E (S t) (S i) Un (.immediate w) (Bo b) E E D D) := by
    refine step_assign (v := .bool b)
      (ls₁ := [E, S N, S t, S i, Un, .immediate w, E, E, E, D, E, D, E]) rfl rfl rfl ?_
      (write_v _ _ 6 .bool _ rfl none rfl rfl)
    unfold evalRvalue
    exact binop lt
  exact .next (next := st N 1 1 E (S t) (S i) Un (.immediate w) E D D D D) rfl
    (.next (next := st N 1 2 E (S t) (S i) Un (.immediate w) E E D D D) rfl (.next s2
    (.next (next := st N 1 4 E (S t) (S i) Un (.immediate w) E (S i) E D D) rfl (.next s4
    (.next s5 rest)))))

/-- One lap: the counter is added to the total, then the counter goes up by one. -/
private theorem lap {N t i : Nat} {w : Option Val} {v : Val}
    (hN : N < 4294967296) (ht : t < 4294967296) (h : i < N)
    (rest : Executes B (top N ((t + i) % 4294967296) (i + 1) (some .unit)) v) :
    Executes B (top N t i w) v := by
  have hi : i < 4294967296 := by omega
  have hj : i + 1 < 4294967296 := by omega
  have hr : (t + i) % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have inc : evalBinOp .add (u i) (u 1) = .ok (u (i + 1)) := by
    rw [add_u hi (by decide), Nat.mod_eq_of_lt hj]
  have s3 : evalStep (bodyProg B) 0 (st N 2 3 E (S t) (S i) Un (.immediate w) E D D E D) =
      .step (st N 2 4 E (S t) (S i) Un (.immediate w) E D D (S i) D) :=
    step_assign rfl rfl rfl rfl (write_v _ _ 9 T _ (check_u hi) none rfl rfl)
  have s4 : evalStep (bodyProg B) 0 (st N 2 4 E (S t) (S i) Un (.immediate w) E D D (S i) D) =
      .step (st N 2 5 E (S ((t + i) % 4294967296)) (S i) Un (.immediate w) E D D E D) := by
    refine step_assign (v := u ((t + i) % 4294967296))
      (ls₁ := [E, S N, S t, S i, Un, .immediate w, E, D, D, E, E, D, E]) rfl rfl rfl ?_
      (write_v _ _ 2 T _ (check_u hr) (some (u t)) rfl rfl)
    unfold evalRvalue
    exact binop (add_u ht hi)
  have s6 : evalStep (bodyProg B) 0 (st N 2 6 E (S ((t + i) % 4294967296)) (S i) Un (.immediate w) E D D D D) =
      .step (st N 2 7 E (S ((t + i) % 4294967296)) (S (i + 1)) Un (.immediate w) E D D D D) := by
    refine step_assign (v := u (i + 1))
      (ls₁ := [E, S N, S ((t + i) % 4294967296), S i, Un, .immediate w, E, D, D, D, E, D, E]) rfl rfl rfl ?_
      (write_v _ _ 3 T _ (check_u hj) (some (u i)) rfl rfl)
    unfold evalRvalue
    exact binop inc
  have s7 : evalStep (bodyProg B) 0
        (st N 2 7 E (S ((t + i) % 4294967296)) (S (i + 1)) Un (.immediate w) E D D D D) =
      .step (st N 2 8 E (S ((t + i) % 4294967296)) (S (i + 1)) Un Un E D D D D) :=
    step_assign rfl rfl rfl rfl (write_v _ _ 5 .unit _ rfl w rfl rfl)
  exact check true hN hi (lt_yes hi hN h)
    (.next (next := st N 2 0 E (S t) (S i) Un (.immediate w) E E E D D) rfl
    (.next (next := st N 2 1 E (S t) (S i) Un (.immediate w) E E D D D) rfl
    (.next (next := st N 2 2 E (S t) (S i) Un (.immediate w) E D D D D) rfl
    (.next (next := st N 2 3 E (S t) (S i) Un (.immediate w) E D D E D) rfl (.next s3 (.next s4
    (.next (next := st N 2 6 E (S ((t + i) % 4294967296)) (S i) Un (.immediate w) E D D D D) rfl
    (.next s6 (.next s7
    (.next (next := st N 2 9 E (S ((t + i) % 4294967296)) (S (i + 1)) Un Un D D D D D) rfl
    (.next rfl rest)))))))))))

/-- The way out: the total is what the function returns. -/
private theorem leave {N t i : Nat} {w : Option Val}
    (hN : N < 4294967296) (ht : t < 4294967296) (hi : i < 4294967296) (h : ¬ i < N) :
    Executes B (top N t i w) (u t) := by
  have s3 : evalStep (bodyProg B) 0 (st N 3 3 E (S t) (S i) Un (.immediate w) E D D D Un) =
      .step (st N 3 4 E (S t) (S i) Un (.immediate w) E D D D Un) :=
    step_assign rfl rfl rfl rfl (write_v _ _ 4 .unit _ rfl (some .unit) rfl rfl)
  have s7 : evalStep (bodyProg B) 0 (st N 3 7 E (S t) (S i) D (.immediate w) D D D D D) =
      .step (st N 3 8 (S t) (S t) (S i) D (.immediate w) D D D D D) :=
    step_assign rfl rfl rfl rfl (write_v _ _ 0 T _ (check_u ht) none rfl rfl)
  exact check false hN hi (lt_no hi hN h)
    (.next (next := st N 3 0 E (S t) (S i) Un (.immediate w) E E E D D) rfl
    (.next (next := st N 3 1 E (S t) (S i) Un (.immediate w) E E D D D) rfl
    (.next (next := st N 3 2 E (S t) (S i) Un (.immediate w) E D D D D) rfl
    (.next (next := st N 3 3 E (S t) (S i) Un (.immediate w) E D D D Un) rfl (.next s3
    (.next (next := st N 3 5 E (S t) (S i) Un (.immediate w) E D D D D) rfl
    (.next (next := st N 3 6 E (S t) (S i) Un (.immediate w) D D D D D) rfl
    (.next (next := st N 3 7 E (S t) (S i) D (.immediate w) D D D D D) rfl (.next s7
    (.next (next := st N 3 9 (S t) (S t) D D (.immediate w) D D D D D) rfl
    (.next (next := st N 3 10 (S t) D D D (.immediate w) D D D D D) rfl
    (.ret rfl))))))))))))

/-! Part 3: any number of laps. -/

/-- What the total becomes after k more laps. -/
private def after : Nat → Nat → Nat → Nat
  | 0, _, t => t
  | k + 1, i, t => after k (i + 1) ((t + i) % 4294967296)

private theorem laps {N : Nat} (hN : N < 4294967296) : ∀ (k i t : Nat) (w : Option Val),
    i + k = N → t < 4294967296 → Executes B (top N t i w) (u (after k i t)) := by
  intro k
  induction k with
  | zero => intro i t w hk ht; exact leave hN ht (by omega) (by omega)
  | succ k ih =>
    intro i t w hk ht
    exact lap hN ht (by omega) (ih (i + 1) _ _ (by omega) (Nat.mod_lt _ (by decide)))

/-- What stays true on every lap: twice the total is i * (i + 1). -/
private theorem adds_up : ∀ (k i t : Nat), 2 * t = i * (i + 1) → i + k ≤ 65535 →
    2 * after k i t = (i + k) * (i + k + 1) ∧ after k i t < 4294967296 := by
  intro k
  induction k with
  | zero =>
    intro i t h hk
    have big : i * (i + 1) ≤ 65535 * 65536 := Nat.mul_le_mul (by omega) (by omega)
    exact ⟨h, by unfold after; omega⟩
  | succ k ih =>
    intro i t h hk
    have big : i * (i + 1) ≤ 65535 * 65536 := Nat.mul_le_mul (by omega) (by omega)
    have next : (i + 1) * (i + 1 + 1) = i * (i + 1) + (i + 1) * 2 := by
      rw [show i + 1 + 1 = i + 2 from rfl, Nat.mul_add, Nat.mul_comm (i + 1) i]
    -- This step cannot be proved, because it is false: the last number is never added.
    have step : 2 * (t + i) = (i + 1) * (i + 1 + 1) := by rw [next]; omega
    have e : i + (k + 1) = i + 1 + k := by omega
    rw [e]
    unfold after
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ih (i + 1) _ step (by omega)

private theorem as_u {bits : BitVec 128} (h : truncateBits .i32 bits = bits) :
    bits.toNat < 4294967296 ∧ bits = BitVec.ofNat 128 bits.toNat := by
  have hlt : bits.toNat < 4294967296 := by
    rw [← h, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
  exact ⟨hlt, bitVec_eq_of_toNat_eq (small _ hlt).symm⟩

/-! Part 4: the two things Anneal asks for: always safe, and always the right answer. -/

private theorem runs {a : Nat} (ha : a < 4294967296) :
    Executes B (mkState 0 0 (initLocalsLoop Captured.body_0 [u a] 0 Captured.body_0.locals))
      (u (after a 0 0)) :=
  enter (laps ha a 0 0 (some .unit) (by omega) (by decide))

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | zero =>
      injection found with hEq
      subst hEq
      refine bodyVerified_of_safe rfl rfl (fun args valid _ => ?_)
      unfold ValidEntryArgs at valid
      change checkArgsMatch args [T] = true at valid
      rw [checkArgsMatch_cons_iff] at valid
      let ⟨v, rest, hCons, hv, hNil⟩ := valid
      rw [checkArgsMatch_nil_iff] at hNil
      subst hCons; subst hNil
      rw [checkVal_int_iff] at hv
      let ⟨b, hEq, hT⟩ := hv
      subst hEq
      rw [(as_u hT).2]
      exact executes_safe (runs (as_u hT).1)
    | succ id => cases found
  · refine ⟨Captured.body_0, rfl, fun n hT hn => ?_⟩
    have sum := adds_up n.toNat 0 0 rfl (by omega)
    rw [Nat.zero_add] at sum
    refine ⟨after n.toNat 0 0, sum.2, sum.1, ?_⟩
    have h := runs (as_u hT).1
    refine behavior_of_returns rfl rfl ?_ (executes_returns (body := Captured.body_0) ?_)
    · unfold ValidEntryArgs
      change checkArgsMatch [.scalar ⟨.i32, false, n⟩] [T] = true
      rw [checkArgsMatch_cons_iff]
      exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨n, rfl, hT⟩, rfl⟩
    · have e : (Val.scalar ⟨.i32, false, n⟩) = u n.toNat := by
        unfold u; rw [← (as_u hT).2]
      rw [e]; exact h

end Proof
