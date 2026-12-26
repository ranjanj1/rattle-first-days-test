module
prelude
import Init.Omega
import Init.RCases
import Init.ByCases
import Init.Data.BitVec.Bootstrap
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.TakeDrop
import Init.Data.List.Nat.TakeDrop
import Init.Data.UInt.Lemmas
import Spec
public import Expected
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2

/-! Part 1: numbers. `u n` is a Rust `u32`, `z n` is a Rust `usize`. -/

private abbrev T : MirTy := .int .i32 false
private abbrev L : MirTy := .slice T
private abbrev Z : MirTy := .int .isize false
private abbrev u (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
private abbrev z (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

private theorem bits {n : Nat} (h : n < 18446744073709551616) : (BitVec.ofNat 128 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega

private theorem ok32 {n : Nat} (h : n < 4294967296) : checkValV2 (u n) T = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_i32_of_lt h⟩

private theorem trunc64 {n : Nat} (h : n < 18446744073709551616) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply truncateBits_of_toNat_lt; rw [bits h]; exact h

private theorem ok64 {n : Nat} (h : n < 18446744073709551616) : checkValV2 (z n) Z = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, trunc64 h⟩

private theorem number {v : Val} {w : IntWidth} (h : checkValV2 v (.int w false) = true) :
    ∃ n, v = .scalar ⟨w, false, BitVec.ofNat 128 n⟩ ∧ n < intWidthModulus w := by
  obtain ⟨b, hv, ht⟩ := checkValV2_int_iff.mp h
  refine ⟨b.toNat, ?_, ?_⟩
  · rw [hv]
    have : BitVec.ofNat 128 b.toNat = b :=
      bitVec_eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt b.isLt)
    rw [this]
  · rw [← ht, toNat_truncateBits]; exact Nat.mod_lt _ (intWidth_modulus_pos w)

private theorem dec {w : IntWidth} {n : Nat} (h : n < intWidthModulus w)
    (h' : n < 18446744073709551616) :
    decodeScalar ⟨w, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
  rw [decodeScalar_unsigned_of_lt (by rw [bits h']; exact h), bits h']

private theorem lt_num {w : IntWidth} {a b : Nat} (ha : a < intWidthModulus w)
    (hb : b < intWidthModulus w) (ha' : a < 18446744073709551616) (hb' : b < 18446744073709551616) :
    evalBinOp .lt (.scalar ⟨w, false, BitVec.ofNat 128 a⟩) (.scalar ⟨w, false, BitVec.ofNat 128 b⟩) =
      .ok (.bool (decide (a < b))) := by
  rw [(evalBinOp_cmp_eq w false _ _).2.2.1, dec ha ha', dec hb hb']
  rw [decide_eq_decide.mpr (show Int.ofNat a < Int.ofNat b ↔ a < b from Int.ofNat_lt)]

private theorem gt_num {w : IntWidth} {a b : Nat} (ha : a < intWidthModulus w)
    (hb : b < intWidthModulus w) (ha' : a < 18446744073709551616) (hb' : b < 18446744073709551616) :
    evalBinOp .gt (.scalar ⟨w, false, BitVec.ofNat 128 a⟩) (.scalar ⟨w, false, BitVec.ofNat 128 b⟩) =
      .ok (.bool (decide (b < a))) := by
  rw [(evalBinOp_cmp_eq w false _ _).2.2.2.2.1, dec ha ha', dec hb hb']
  rw [decide_eq_decide.mpr (show Int.ofNat a > Int.ofNat b ↔ b < a from Int.ofNat_lt)]

private theorem ge_num {w : IntWidth} {a b : Nat} (ha : a < intWidthModulus w)
    (hb : b < intWidthModulus w) (ha' : a < 18446744073709551616) (hb' : b < 18446744073709551616) :
    evalBinOp .ge (.scalar ⟨w, false, BitVec.ofNat 128 a⟩) (.scalar ⟨w, false, BitVec.ofNat 128 b⟩) =
      .ok (.bool (decide (b ≤ a))) := by
  rw [(evalBinOp_cmp_eq w false _ _).2.2.2.2.2, dec ha ha', dec hb hb']
  rw [decide_eq_decide.mpr (show Int.ofNat a ≥ Int.ofNat b ↔ b ≤ a from Int.ofNat_le)]

private theorem add_num {a b : Nat} (h : a + b < 4294967296) :
    evalBinOp .add (u a) (u b) = .ok (u (a + b)) := by
  have ha := bits (n := a) (by omega)
  have hb := bits (n := b) (by omega)
  rw [evalBinOp_add_unsigned_eq .i32 (by rw [ha]; show a < 4294967296; omega)
    (by rw [hb]; show b < 4294967296; omega), ha, hb]
  rw [show Nat.mod (a + b) (intWidthModulus .i32) = a + b from Nat.mod_eq_of_lt h]

private theorem sub_num {a b : Nat} (ha : a < 4294967296) (h : b ≤ a) :
    evalBinOp .sub (u a) (u b) = .ok (u (a - b)) := by
  have ea := bits (n := a) (by omega)
  have eb := bits (n := b) (by omega)
  rw [evalBinOp_sub_unsigned_eq .i32 (by rw [ea]; exact ha)
    (by rw [eb]; show b < 4294967296; omega), ea, eb]
  have : Nat.mod (a + (intWidthModulus .i32 - b)) (intWidthModulus .i32) = a - b := by
    show (a + (4294967296 - b)) % 4294967296 = a - b
    omega
  rw [this]

/-! Part 2: sums of a list, and what replacing one element does to the sum. -/

private def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

private abbrev set (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun j => if j = k then v else f j

private theorem sum_same (f : Nat → Nat) (k v : Nat) : ∀ n, n ≤ k → sum (set f k v) n = sum f n
  | 0, _ => rfl
  | n + 1, h => by
    have e : set f k v n = f n := ite_eq_right (by omega)
    show sum (set f k v) n + set f k v n = sum f n + f n
    rw [sum_same f k v n (by omega), e]

private theorem sum_set (f : Nat → Nat) (k v : Nat) :
    ∀ n, k < n → sum (set f k v) n + f k = sum f n + v
  | 0, h => by omega
  | n + 1, h => by
    show sum (set f k v) n + set f k v n + f k = sum f n + f n + v
    by_cases e : n = k
    · have e' : set f k v n = v := ite_eq_left e
      rw [e', sum_same f k v n (by omega), e]; omega
    · have e' : set f k v n = f n := ite_eq_right e
      have ih := sum_set f k v n (by omega)
      rw [e']; omega

/-! Part 3: the bytes of the list. `Holds m b s n f` says: in memory `m` the block `b` is alive and
holds, from byte `s` on, the `n` 32-bit numbers `f 0`, `f 1`, ... -/

private theorem init_iff : ∀ l : List AllocByte,
    isSliceAllInit l = true ↔ ∀ i : Nat, l[i]? ≠ some AllocByte.uninit
  | [] => ⟨fun _ i => by simp, fun _ => rfl⟩
  | .uninit :: l => ⟨fun h => (nomatch h), fun h => absurd (show (AllocByte.uninit :: l)[0]? = some AllocByte.uninit from rfl) (h 0)⟩
  | .init b p :: l => by
    have ih := init_iff l
    constructor
    · intro h i
      cases i with
      | zero => simp
      | succ i => rw [List.getElem?_cons_succ]; exact ih.mp h i
    · intro h
      exact ih.mpr fun i => by have := h (i + 1); rwa [List.getElem?_cons_succ] at this

private theorem init_split {xs : List AllocByte} {s n : Nat} :
    isSliceAllInit ((xs.drop s).take (n * 4)) = true ↔
      ∀ k, k < n → isSliceAllInit ((xs.drop (s + k * 4)).take 4) = true := by
  constructor
  · intro h k hk
    rw [init_iff] at h ⊢
    intro i
    have := h (k * 4 + i)
    rw [List.getElem?_take, List.getElem?_drop] at this ⊢
    by_cases hi : i < 4
    · rw [ite_eq_left (by omega)] at this
      rw [ite_eq_left hi, Nat.add_assoc]; exact this
    · rw [ite_eq_right hi]; simp
  · intro h
    rw [init_iff]
    intro i
    rw [List.getElem?_take, List.getElem?_drop]
    by_cases hi : i < n * 4
    · have := (init_iff _).mp (h (i / 4) (by omega)) (i % 4)
      rw [List.getElem?_take, List.getElem?_drop, ite_eq_left (by omega)] at this
      rw [ite_eq_left hi]
      rwa [show s + i / 4 * 4 + i % 4 = s + i by omega] at this
    · rw [ite_eq_right hi]; simp

private theorem init_of_bytes : ∀ {l : List AllocByte} {r : List UInt8},
    initBytes? l = some r → isSliceAllInit l = true
  | [], _, _ => rfl
  | .uninit :: _, _, h => nomatch h
  | .init b p :: l, r, h => by
    cases hr : initBytes? l with
    | none =>
      have e : initBytes? (.init b p :: l) =
        (match initBytes? l with | some bs => some (b :: bs) | none => none) := rfl
      rw [e, hr] at h; cases h
    | some r' => exact init_of_bytes (l := l) hr

private theorem init_of_decode {l : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian T l = .ok (some v)) : isSliceAllInit l = true := by
  have e : decodeValV2 profileV2TargetEndian T l =
    (if !Nat.beq l.length 4 then .error .unsupported else
      match initBytes? l with
      | none => .ok none
      | some r =>
        match evalConstLit T (.scalar (BitVec.ofNat 128 (decodeUInt .little r))) with
        | .ok v => .ok (some v)
        | .error k => .error k) := rfl
  rw [e] at h
  cases hr : initBytes? l with
  | none =>
    rw [hr] at h
    cases hl : Nat.beq l.length 4 <;> rw [hl] at h <;> cases h
  | some r => exact init_of_bytes hr

private theorem decode_ok {l : List AllocByte} (hl : l.length = 4) (hi : isSliceAllInit l = true) :
    ∃ n, n < 4294967296 ∧ decodeValV2 profileV2TargetEndian T l = .ok (some (u n)) := by
  obtain ⟨b0, b1, b2, b3, p0, p1, p2, p3, rfl⟩ := isSliceAllInit_take_four l hl hi
  have hlt := decodeUInt_little_four_lt b0 b1 b2 b3
  refine ⟨_, hlt, ?_⟩
  have ht := truncateBits_i32_of_lt hlt
  change (match (if (truncateBits .i32
        (BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) !=
        BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) then
        Except.error FaultKind.unsupported
      else
        Except.ok (Val.scalar ⟨.i32, false, truncateBits .i32
          (BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3]))⟩)) with
    | Except.ok v => Except.ok (some v)
    | Except.error k => Except.error k) = _
  rw [ht, bne_self_eq_false]
  rfl

private structure Holds (m : MemoryState) (b : AllocId) (s n : Nat) (f : Nat → Nat) : Prop where
  block : ∃ a, findAllocation b m.allocations = some a ∧ a.live = true ∧
    (0 < n → a.mutability = .mut) ∧ s + n * 4 ≤ a.bytes.length ∧
    a.bytes.length < 9223372036854775808 ∧ isAligned a s 2 = true
  read : ∀ k, k < n → loadIndirectV2 m T ⟨b, s + k * 4⟩ = .ok (some (u (f k)))
  small : ∀ k, k < n → f k < 4294967296

private theorem inside {a : Allocation} {o c : Nat} (h : o + c ≤ a.bytes.length) :
    isInBounds a o c = true := Nat.ble_eq_true_of_le h

private theorem aligned {a : Allocation} {s : Nat} (k : Nat) (h : isAligned a s 2 = true) :
    isAligned a (s + k * 4) 2 = true := by
  have h1 : (Nat.ble 2 a.alignLog2 && Nat.beq (s % 4) 0) = true := h
  show (Nat.ble 2 a.alignLog2 && Nat.beq ((s + k * 4) % 4) 0) = true
  rw [show (s + k * 4) % 4 = s % 4 by omega]; exact h1

private theorem load_eq {m : MemoryState} {b : AllocId} {o : Nat} {a : Allocation}
    (hf : findAllocation b m.allocations = some a) (hl : a.live = true)
    (hb : o + 4 ≤ a.bytes.length) (ha : isAligned a o 2 = true) :
    loadIndirectV2 m T ⟨b, o⟩ = decodeValV2 profileV2TargetEndian T ((a.bytes.drop o).take 4) := by
  have e : loadIndirectV2 m T ⟨b, o⟩ = (match readBytes m ⟨b, o⟩ 4 2 with
    | .error k => .error k
    | .ok bytes => decodeValV2 profileV2TargetEndian T bytes) := rfl
  rw [e, readBytes_ok_of_alloc (place := ⟨b, o⟩) hf hl (inside hb) ha]

private theorem Holds.init {m b s n f} (H : Holds m b s n f) {a : Allocation}
    (hf : findAllocation b m.allocations = some a) :
    isSliceAllInit ((a.bytes.drop s).take (n * 4)) = true := by
  obtain ⟨a', hf', hl, _, hb, _, ha⟩ := H.block
  rw [hf] at hf'; cases hf'
  rw [init_split]
  intro k hk
  have := H.read k hk
  rw [load_eq hf hl (by omega) (aligned k ha)] at this
  exact init_of_decode this

/-- `&mut` and `&` to the list stay valid as long as the numbers are there. -/
private theorem Holds.valid {m b s n f} (H : Holds m b s n f) {p : PtrVal} {len : UInt64}
    (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s) (hn : len.toNat = n) (mu : Mutability) :
    refValidInMem m mu L (.slicePtr p len) = .ok () := by
  obtain ⟨a, hf, hl, hm, hb, hc, ha⟩ := H.block
  have hi := H.init hf
  have h1 : Nat.blt (len.toNat * 4) isizeMaxBytes = true :=
    Nat.ble_eq_true_of_le (show len.toNat * 4 + 1 ≤ 9223372036854775808 by omega)
  have h2 : (Mutability.beq mu .mut && Nat.blt 0 (len.toNat * 4) &&
      !Mutability.beq a.mutability .mut) = false := by
    cases Nat.eq_zero_or_pos n with
    | inl h0 => rw [hn, h0]; cases mu <;> rfl
    | inr h0 => rw [hm h0, show Mutability.beq .mut .mut = true from rfl, Bool.not_true, Bool.and_false]
  have hr : sliceRefRawCheck m (Mutability.beq mu .mut) 4 2 p len = .ok (some a) := by
    unfold sliceRefRawCheck
    dsimp only
    rw [h1, hp]
    dsimp only
    rw [hf]
    dsimp only
    rw [hl, hs, inside (a := a) (o := s) (c := len.toNat * 4) (by omega), ha, h2]
    rfl
  have e : refValidInMem m mu L (.slicePtr p len) =
    (match sliceFromRawPartsCheck m (Mutability.beq mu .mut) 4 2 p len with
     | .error k => .error k
     | .ok _ => .ok ()) := rfl
  rw [e]
  unfold sliceFromRawPartsCheck
  dsimp only
  rw [hr]
  dsimp only
  rw [hs, hn, hi]
  rfl

/-- What Rust guarantees about `balances: &mut [u32]` when the call starts. -/
private theorem raw_inv {m : MemoryState} {p : PtrVal} {len : UInt64}
    (h : refValidInMem m .mut L (.slicePtr p len) = .ok ()) :
    (p.allocId = none ∧ len.toNat = 0) ∨
    ∃ b a, p.allocId = some b ∧ findAllocation b m.allocations = some a ∧ a.live = true ∧
      (0 < len.toNat → a.mutability = .mut) ∧
      p.offsetBytes.toNat + len.toNat * 4 ≤ a.bytes.length ∧
      isAligned a p.offsetBytes.toNat 2 = true ∧
      isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take (len.toNat * 4)) = true := by
  have e : refValidInMem m .mut L (.slicePtr p len) =
    (match sliceFromRawPartsCheck m true 4 2 p len with
     | .error k => .error k
     | .ok _ => .ok ()) := rfl
  rw [e] at h
  unfold sliceFromRawPartsCheck sliceRefRawCheck at h
  dsimp only at h
  cases h1 : Nat.blt (len.toNat * 4) isizeMaxBytes with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    cases hp : p.allocId with
    | none =>
      left
      refine ⟨rfl, ?_⟩
      cases Nat.eq_zero_or_pos len.toNat with
      | inl h0 => exact h0
      | inr h0 =>
        rw [hp, show Nat.blt 0 (len.toNat * 4) = true from
          Nat.ble_eq_true_of_le (show 0 + 1 ≤ len.toNat * 4 by omega), Bool.or_true] at h
        cases h
    | some b =>
      right
      rw [hp] at h
      dsimp only at h
      cases hf : findAllocation b m.allocations with
      | none => rw [hf] at h; cases h
      | some a =>
        rw [hf] at h
        dsimp only at h
        cases hl : a.live with
        | false => rw [hl] at h; cases h
        | true =>
          cases hb : isInBounds a p.offsetBytes.toNat (len.toNat * 4) with
          | false => rw [hl, hb] at h; cases h
          | true =>
            cases ha : isAligned a p.offsetBytes.toNat 2 with
            | false => rw [hl, hb, ha] at h; cases h
            | true =>
              rw [hl, hb, ha] at h
              cases hi : isSliceAllInit
                  ((a.bytes.drop p.offsetBytes.toNat).take (len.toNat * 4)) with
              | false =>
                cases hq : (true && Nat.blt 0 (len.toNat * 4) &&
                  !Mutability.beq a.mutability .mut) with
                | true => rw [hq] at h; cases h
                | false =>
                  rw [hq] at h
                  replace h : (match (if !isSliceAllInit
                      ((a.bytes.drop p.offsetBytes.toNat).take (len.toNat * 4)) then
                      Except.error FaultKind.undefined else Except.ok (Val.slicePtr p len)) with
                    | .error k => Except.error k
                    | .ok _ => .ok ()) = Except.ok () := h
                  rw [hi] at h; cases h
              | true =>
                refine ⟨b, a, rfl, hf, hl, fun h0 => ?_, Nat.le_of_ble_eq_true hb, ha, hi⟩
                cases hm : a.mutability with
                | «mut» => rfl
                | shared =>
                  rw [hm, show Nat.blt 0 (len.toNat * 4) = true from
                    Nat.ble_eq_true_of_le (show 0 + 1 ≤ len.toNat * 4 by omega)] at h
                  cases h

private theorem holds_start {m : MemoryState} {b : AllocId} {s n : Nat} {a : Allocation}
    (hf : findAllocation b m.allocations = some a) (hl : a.live = true)
    (hm : 0 < n → a.mutability = .mut) (hb : s + n * 4 ≤ a.bytes.length)
    (hc : a.bytes.length < 9223372036854775808) (ha : isAligned a s 2 = true)
    (hi : isSliceAllInit ((a.bytes.drop s).take (n * 4)) = true) :
    ∃ f, Holds m b s n f := by
  have key : ∀ k, k < n → ∃ v, v < 4294967296 ∧
      loadIndirectV2 m T ⟨b, s + k * 4⟩ = .ok (some (u v)) := by
    intro k hk
    have hb' : s + k * 4 + 4 ≤ a.bytes.length := by omega
    obtain ⟨v, hv, hd⟩ := decode_ok (list_drop_take_four_len _ _ hb') (init_split.mp hi k hk)
    exact ⟨v, hv, by rw [load_eq hf hl hb' (aligned k ha), hd]⟩
  refine ⟨fun k => match loadIndirectV2 m T ⟨b, s + k * 4⟩ with
    | .ok (some (.scalar sv)) => sv.bits.toNat
    | _ => 0, ⟨a, hf, hl, hm, hb, hc, ha⟩, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨v, hv, hd⟩ := key k hk
    rw [hd]
    dsimp only
    rw [bits (by omega)]
  · obtain ⟨v, hv, hd⟩ := key k hk
    rw [hd]
    dsimp only
    rw [bits (by omega)]; exact hv

private theorem Holds.addr {m b s n f} (H : Holds m b s n f) {p : PtrVal}
    (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s) {k : Nat} (hk : k < n) :
    sliceElemAddrV2 m T p n [.constantIndex k (k + 1) false] = .ok (T, b, s + k * 4) := by
  obtain ⟨a, hf, hl, _, hb, _, ha⟩ := H.block
  have hi : constantIndexOffset n k (k + 1) false = .ok k := by
    unfold constantIndexOffset
    rw [show Nat.ble (k + 1) n = true from Nat.ble_eq_true_of_le hk,
      show Nat.blt k n = true from Nat.ble_eq_true_of_le hk]
    rfl
  have e : sliceElemAddrV2 m T p n [.constantIndex k (k + 1) false] =
    (match constantIndexOffset n k (k + 1) false with
     | .error e => .error e
     | .ok idx =>
       match p.allocId with
       | none => .error .unsupported
       | some aid =>
         match findAllocation aid m.allocations with
         | none => .error .undefined
         | some a =>
           if !a.live || !isInBounds a (p.offsetBytes.toNat + idx * 4) 4 ||
               !isAligned a (p.offsetBytes.toNat + idx * 4) 2 then
             .error .undefined
           else
             .ok (T, aid, p.offsetBytes.toNat + idx * 4 + 0)) := rfl
  rw [e, hi]
  dsimp only
  rw [hp]
  dsimp only
  rw [hf]
  dsimp only
  rw [hl, hs, inside (by omega), aligned k ha]
  rfl

private theorem Holds.off {m b s n f} (H : Holds m b s n f) {k : Nat} (hk : k < n) :
    s + k * 4 < 18446744073709551616 ∧ (UInt64.ofNat (s + k * 4)).toNat = s + k * 4 := by
  obtain ⟨a, _, _, _, hb, hc, _⟩ := H.block
  have h : s + k * 4 < 18446744073709551616 := by omega
  exact ⟨h, Nat.mod_eq_of_lt h⟩

private theorem Holds.readAt {m b s n f} (H : Holds m b s n f) {k : Nat} (hk : k < n) :
    readMemPtrV2 m T ⟨some b, UInt64.ofNat (s + k * 4), .isize⟩ = .ok (u (f k)) := by
  have e : readMemPtrV2 m T ⟨some b, UInt64.ofNat (s + k * 4), .isize⟩ =
    (match loadIndirectV2 m T ⟨b, (UInt64.ofNat (s + k * 4)).toNat⟩ with
     | .error k => .error k
     | .ok none => .error .undefined
     | .ok (some v) => .ok v) := rfl
  rw [e, (H.off hk).2, H.read k hk]

/-- Writing one balance: the write works, and afterwards only that balance has changed. -/
private theorem Holds.writeAt {m b s n f} (H : Holds m b s n f) {k v : Nat} (hk : k < n)
    (hv : v < 4294967296) :
    ∃ m', writeMemPtrV2 m T ⟨some b, UInt64.ofNat (s + k * 4), .isize⟩ (u v) = .ok m' ∧
      Holds m' b s n (set f k v) := by
  obtain ⟨a, hf, hl, hm, hb, hc, ha⟩ := H.block
  obtain ⟨bs, henc, hlen, hdec⟩ := decodeValV2_encodeValV2_int (ok32 hv)
  replace hlen : bs.length = 4 := hlen
  obtain ⟨m', hw⟩ : ∃ m', writeBytes m ⟨b, s + k * 4⟩ 2 bs = .ok m' :=
    ⟨_, writeBytes_nonempty_ok_of_alloc (place := ⟨b, s + k * 4⟩) (by rw [hlen]; rfl) hf hl
      (hm (by omega)) (inside (by rw [hlen]; show s + k * 4 + 4 ≤ _; omega)) (aligned k ha)⟩
  have hst : storeIndirectV2 m T ⟨b, s + k * 4⟩ (u v) = .ok m' := by
    have e : storeIndirectV2 m T ⟨b, s + k * 4⟩ (u v) =
      (match encodeValV2 profileV2TargetEndian T (u v) with
       | .error k => .error k
       | .ok bytes => writeBytes m ⟨b, s + k * 4⟩ 2 bytes) := rfl
    rw [e, henc]; exact hw
  refine ⟨m', ?_, ?_⟩
  · have e : writeMemPtrV2 m T ⟨some b, UInt64.ofNat (s + k * 4), .isize⟩ (u v) =
      (if !checkValV2 (u v) T then .error .unsupported else
        match findAllocation b m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !Mutability.beq a.mutability .mut then .error .undefined
          else storeIndirectV2 m T ⟨b, (UInt64.ofNat (s + k * 4)).toNat⟩ (u v)) := rfl
    rw [e, ok32 hv, hf]
    dsimp only
    rw [hl, hm (by omega), (H.off hk).2, hst]
    rfl
  · have hr := readBytes_writeBytes_same hw
    cases hf' : findAllocation b m'.allocations with
    | none =>
      unfold readBytes at hr
      dsimp only at hr
      rw [hf'] at hr; cases hr
    | some a' =>
      obtain ⟨a2, hf2, _, h1, h2, h3, h4⟩ := writeBytes_alloc_meta hw hf'
      rw [hf] at hf2; cases hf2
      refine ⟨⟨a', hf', h3.trans hl, fun h => h2.trans (hm h), by rw [h4]; exact hb,
        by rw [h4]; exact hc, ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
      · unfold isAligned at ha ⊢; rw [h1]; exact ha
      · by_cases e : j = k
        · rw [show set f k v j = v from ite_eq_left e, e,
            loadIndirectV2_storeIndirectV2_same (lay := ⟨4, 2⟩) rfl henc hlen hst]
          exact hdec
        · rw [show set f k v j = f j from ite_eq_right e,
            loadIndirectV2_storeIndirectV2_disjoint (rLay := ⟨4, 2⟩) rfl henc
              (Or.inr (by show s + k * 4 + bs.length ≤ s + j * 4 ∨ s + j * 4 + 4 ≤ s + k * 4; omega))
              hst]
          exact H.read j hj
      · by_cases e : j = k
        · rw [show set f k v j = v from ite_eq_left e]; exact hv
        · rw [show set f k v j = f j from ite_eq_right e]; exact H.small j hj

/-! Part 4: what the caller sees afterwards, and the total in the promise. -/

private theorem find_extract {b : AllocId} {m : MemoryState} {a' : Allocation}
    (h' : findAllocation b m.allocations = some a') :
    ∀ l : List Allocation, (∃ a, findAllocation b l = some a) →
      findAllocation b (extractCallerAllocations m l) = some a'
  | [], ⟨_, h⟩ => nomatch h
  | x :: rest, ⟨a, h⟩ => by
    have e : extractCallerAllocations m (x :: rest) =
      (findAllocation x.allocId m.allocations).getD x :: extractCallerAllocations m rest := rfl
    have step : ∀ (y : Allocation) (ys : List Allocation), findAllocation b (y :: ys) =
      (if Nat.beq y.allocId b then some y else findAllocation b ys) := fun _ _ => rfl
    rw [e, step]
    rw [step] at h
    cases hx : Nat.beq x.allocId b with
    | true =>
      have hx' : x.allocId = b := Nat.eq_of_beq_eq_true hx
      rw [hx', h', Option.getD_some, findAllocation_allocId_eq h', Nat.beq_refl]
      rfl
    | false =>
      rw [hx] at h
      have hid : ((findAllocation x.allocId m.allocations).getD x).allocId = x.allocId := by
        cases hy : findAllocation x.allocId m.allocations with
        | none => rfl
        | some y => exact findAllocation_allocId_eq hy
      rw [hid, hx]
      exact find_extract h' rest ⟨a, h⟩

private theorem load_congr {m m' : MemoryState} {b : AllocId} {o : Nat}
    (h : findAllocation b m.allocations = findAllocation b m'.allocations) :
    loadIndirectV2 m T ⟨b, o⟩ = loadIndirectV2 m' T ⟨b, o⟩ := by
  unfold loadIndirectV2 readBytes
  dsimp only
  rw [h]

private theorem sumOf_eq {mem : CallerMemory} {b : AllocId} {s : Nat} {f : Nat → Nat} :
    ∀ n, (∀ k, k < n → loadIndirectV2 (entryMemoryWithCaller mem) T ⟨b, s + k * 4⟩ =
        .ok (some (u (f k)))) → (∀ k, k < n → f k < 4294967296) →
      Spec.sumOf mem b s n = some (sum f n)
  | 0, _, _ => rfl
  | n + 1, h, hs => by
    have ih := sumOf_eq n (fun k hk => h k (by omega)) (fun k hk => hs k (by omega))
    have hb : Spec.balance mem b s n = some (f n) := by
      unfold Spec.balance
      rw [h n (by omega)]
      dsimp only
      rw [bits (by have := hs n (by omega); omega)]
    unfold Spec.sumOf
    rw [ih, hb]
    rfl

private theorem Holds.total {m b s n f} (H : Holds m b s n f) {cm : CallerMemory} {p : PtrVal}
    (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s)
    (h0 : ∃ a, findAllocation b cm.allocations = some a) :
    Spec.total (extractCallerMemory cm m) p n = some (sum f n) := by
  obtain ⟨a, hf, _⟩ := H.block
  unfold Spec.total
  rw [hp]
  dsimp only
  rw [hs]
  refine sumOf_eq n (fun k hk => ?_) H.small
  rw [← H.read k hk]
  exact load_congr ((find_extract hf cm.allocations h0).trans hf.symm)

private theorem Holds.total0 {cm : CallerMemory} {b s n f} (H : Holds (entryMemoryWithCaller cm) b s n f)
    {p : PtrVal} (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s) :
    Spec.total cm p n = some (sum f n) := by
  unfold Spec.total
  rw [hp]
  dsimp only
  rw [hs]
  exact sumOf_eq n H.read H.small

private theorem alloc_small {b : AllocId} {a : Allocation} : ∀ (l : List Allocation) (seen : List AllocId),
    allocIdsValid seen l = true → findAllocation b l = some a → a.bytes.length < 9223372036854775808
  | [], _, _, h => nomatch h
  | x :: rest, seen, hv, h => by
    have ev : allocIdsValid seen (x :: rest) = (!Nat.beq x.allocId 0 && natNotElem x.allocId seen &&
      Nat.blt x.bytes.length isizeMaxBytes && Nat.ble x.alignLog2 29 &&
      allocIdsValid (x.allocId :: seen) rest) := rfl
    rw [ev, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hv
    have step : findAllocation b (x :: rest) =
      (if Nat.beq x.allocId b then some x else findAllocation b rest) := rfl
    rw [step] at h
    cases hx : Nat.beq x.allocId b with
    | true =>
      rw [hx] at h; cases h
      exact Nat.le_of_ble_eq_true hv.1.1.2
    | false =>
      rw [hx] at h
      exact alloc_small rest _ hv.2 h

/-! Part 5: the steps of the compiled program. Anneal's symbolic executor computes `tree` from the
captured MIR; `tree_ok` lets Lean check that it is exactly this one. -/

private abbrev at_ (m : SymMemV2) (x : Nat) : SymValV2 := .sliceDynElemPtr m T (.arg 0) (.arg x)
private abbrev get (m : SymMemV2) (x : Nat) : SymValV2 := .load m (at_ m x) T
private abbrev left : SymValV2 := .binOp .sub (get .entry 1) (.arg 3)
private abbrev M1 : SymMemV2 := .store .entry (at_ .entry 1) T left
private abbrev right : SymValV2 := .binOp .add (get M1 2) (.arg 3)
private abbrev M2 : SymMemV2 := .store M1 (at_ M1 2) T right
private abbrev room : SymValV2 := .binOp .sub (.conc (u 4294967295)) (.arg 3)
private abbrev geLen (x : Nat) : SymValV2 := .binOp .ge (.arg x) (.sliceLen (.arg 0))
private abbrev ltLen (x : Nat) : SymValV2 := .binOp .lt (.arg x) (.sliceLen (.arg 0))
private abbrev poor : SymValV2 := .binOp .lt (get .entry 1) (.arg 3)
private abbrev full : SymValV2 := .binOp .gt (get .entry 2) room

private abbrev obsGe (x : Nat) : List SymObligationV2 :=
  [.checkVal (.arg x) Z, .reborrowValid .entry .shared L (.arg 0), .checkVal (.arg 0) (.ref .shared L),
   .reborrowValid .entry .shared L (.arg 0), .checkVal (.sliceLen (.arg 0)) Z, .checkVal (geLen x) .bool]
private abbrev obsLt (m : SymMemV2) (x : Nat) : List SymObligationV2 :=
  [.checkVal (.arg x) Z, .reborrowValid m .mut L (.arg 0), .checkVal (.arg 0) (.rawPtr .shared L),
   .checkVal (.arg 0) (.rawPtr .shared L), .checkVal (.sliceLen (.arg 0)) Z, .checkVal (ltLen x) .bool]
private abbrev obsGet (m : SymMemV2) (x : Nat) : List SymObligationV2 :=
  [.sliceDynElemValid m T (.arg 0) (.arg x), .readable m (at_ m x) T, .checkVal (get m x) T]
private abbrev obsPut (m : SymMemV2) (x : Nat) (v : SymValV2) : List SymObligationV2 :=
  [.sliceDynElemValid m T (.arg 0) (.arg x), .writable m (at_ m x) T v]

private abbrev no : SymTreeV2 := .ret .bool (.conc (.bool false)) [.checkVal (.conc (.bool false)) .bool] .entry

private abbrev writes : SymTreeV2 :=
  .assertGuard (ltLen 1) true
    ([.checkVal (.conc .unit) .unit, .checkVal (get .entry 1) T, .checkVal (.arg 3) T] ++ obsLt .entry 1)
  (.assertGuard (ltLen 2) true (obsPut .entry 1 left ++ obsLt M1 2)
  (.assertGuard (ltLen 2) true (obsGet M1 2 ++ ([.checkVal (.arg 3) T] ++ obsLt M1 2))
  (.ret .bool (.conc (.bool true)) (obsPut M1 2 right ++ [.checkVal (.conc (.bool true)) .bool]) M2)))

private abbrev reads : SymTreeV2 :=
  .assertGuard (ltLen 1) true ([.checkVal (.conc .unit) .unit] ++ obsLt .entry 1)
  (.assertGuard (ltLen 2) true (obsGet .entry 1 ++ obsLt .entry 2)
  (.splitBool poor
    (obsGet .entry 2 ++ [.checkVal (get .entry 1) T, .checkVal (.arg 3) T, .checkVal poor .bool])
    (.splitBool full
      [.checkVal (get .entry 2) T, .checkVal (.arg 3) T, .checkVal room T, .checkVal full .bool]
      writes no)
    no))

private abbrev tree : SymTreeV2 :=
  .splitBool (geLen 1) (obsGe 1) (.splitBool (geLen 2) (obsGe 2) reads no) no

set_option maxRecDepth 100000 in
private theorem tree_ok : symExecTreeV2 Captured.body_0 SymCutConfigV2.empty 400
    (initSymFrameV2 0 Captured.body_0) [] = .ok tree := rfl

/-! Part 6: following the steps with real values. -/

section
variable {args : List Val} {base : MemoryState}

private abbrev Obs (args : List Val) (base : MemoryState) (l : List SymObligationV2) : Prop :=
  symObligationsHoldV2From args base l

private theorem obs_append {l2 : List SymObligationV2} (h2 : Obs args base l2) :
    ∀ l1 : List SymObligationV2, Obs args base l1 → Obs args base (l1 ++ l2)
  | [], _ => h2
  | _ :: l1, h => ⟨h.1, obs_append h2 l1 h.2⟩

private theorem bin {op : BinOp} {a b : SymValV2} {x y r : Val}
    (ha : a.evalFrom args base = some x) (hb : b.evalFrom args base = some y)
    (h : evalBinOp op x y = .ok r) : (SymValV2.binOp op a b).evalFrom args base = some r := by
  rw [SymValV2.evalFrom_binOp, ha, hb]
  show valBinOp? op x y = some r
  unfold valBinOp?
  rw [h]

private theorem len_ev {p : PtrVal} {len : UInt64}
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len)) :
    (SymValV2.sliceLen (.arg 0)).evalFrom args base = some (z len.toNat) := by
  rw [SymValV2.evalFrom_sliceLen, h0]
  show some (Val.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩) = _
  rw [trunc64 len.toNat_lt]

private theorem ge_ev {p : PtrVal} {len : UInt64} {x i : Nat}
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len))
    (hx : (SymValV2.arg x).evalFrom args base = some (z i)) (hi : i < 18446744073709551616) :
    (geLen x).evalFrom args base = some (.bool (decide (len.toNat ≤ i))) :=
  bin hx (len_ev h0) (ge_num hi len.toNat_lt hi len.toNat_lt)

private theorem lt_ev {p : PtrVal} {len : UInt64} {x i : Nat}
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len))
    (hx : (SymValV2.arg x).evalFrom args base = some (z i)) (hi : i < len.toNat) :
    (ltLen x).evalFrom args base = some (.bool true) := by
  have hl := len.toNat_lt
  have hi' : i < 18446744073709551616 := Nat.lt_trans hi hl
  have := bin hx (len_ev h0) (lt_num hi' hl hi' hl)
  rwa [decide_eq_true hi] at this

private theorem obsGe_ok {p : PtrVal} {len : UInt64} {x i : Nat} (hw : p.width = .isize)
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len))
    (hx : (SymValV2.arg x).evalFrom args base = some (z i)) (hi : i < 18446744073709551616)
    (hr : refValidInMem base .shared L (.slicePtr p len) = .ok ()) : Obs args base (obsGe x) :=
  ⟨⟨_, hx, ok64 hi⟩, ⟨base, _, rfl, h0, hr⟩,
   ⟨_, h0, checkValV2_slicePtr_iff.mpr ⟨p, len, rfl, hw⟩⟩, ⟨base, _, rfl, h0, hr⟩,
   ⟨_, len_ev h0, ok64 len.toNat_lt⟩, ⟨_, ge_ev h0 hx hi, rfl⟩, trivial⟩

private theorem obsLt_ok {p : PtrVal} {len : UInt64} {x i : Nat} {sm : SymMemV2} {m : MemoryState}
    (hw : p.width = .isize) (hm : sm.evalFrom args base = some m)
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len))
    (hx : (SymValV2.arg x).evalFrom args base = some (z i)) (hi : i < len.toNat)
    (hr : refValidInMem m .mut L (.slicePtr p len) = .ok ()) : Obs args base (obsLt sm x) := by
  have hp : checkValV2 (.slicePtr p len) (.rawPtr .shared L) = true := by
    cases p with
    | mk a o w => cases hw; rfl
  exact ⟨⟨_, hx, ok64 (Nat.lt_trans hi len.toNat_lt)⟩, ⟨m, _, hm, h0, hr⟩, ⟨_, h0, hp⟩, ⟨_, h0, hp⟩,
    ⟨_, len_ev h0, ok64 len.toNat_lt⟩, ⟨_, lt_ev h0 hx hi, rfl⟩, trivial⟩

variable {sm : SymMemV2} {m : MemoryState} {b : AllocId} {s : Nat} {f : Nat → Nat} {p : PtrVal}
  {len : UInt64} {x i : Nat}

private theorem at_ev (H : Holds m b s len.toNat f) (hm : sm.evalFrom args base = some m)
    (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s)
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len))
    (hx : (SymValV2.arg x).evalFrom args base = some (z i)) (hi : i < len.toNat) :
    (at_ sm x).evalFrom args base = some (.ptr ⟨some b, UInt64.ofNat (s + i * 4), .isize⟩) := by
  rw [SymValV2.evalFrom_sliceDynElemPtr, hm, h0, hx]
  have e : valSliceDynElemPtr? m T (.slicePtr p len) (z i) =
    (match sliceElemAddrV2 m T p len.toNat
        [.constantIndex (BitVec.ofNat 128 i).toNat ((BitVec.ofNat 128 i).toNat + 1) false] with
     | .ok (_, aid, o) =>
       if Nat.blt o (Nat.pow 2 64) then some (.ptr ⟨some aid, UInt64.ofNat o, .isize⟩) else none
     | .error _ => none) := rfl
  show valSliceDynElemPtr? m T (.slicePtr p len) (z i) = _
  rw [e, bits (Nat.lt_trans hi len.toNat_lt), H.addr hp hs hi]
  dsimp only
  exact ite_eq_left (Nat.ble_eq_true_of_le (H.off hi).1)

private theorem get_ev (H : Holds m b s len.toNat f) (hm : sm.evalFrom args base = some m)
    (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s)
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len))
    (hx : (SymValV2.arg x).evalFrom args base = some (z i)) (hi : i < len.toNat) :
    (get sm x).evalFrom args base = some (u (f i)) := by
  rw [SymValV2.evalFrom_load, hm, at_ev H hm hp hs h0 hx hi]
  show valLoadMem? m T (.ptr _) = _
  unfold valLoadMem?
  dsimp only
  rw [H.readAt hi]

private theorem elem_ok (H : Holds m b s len.toNat f) (hm : sm.evalFrom args base = some m)
    (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s)
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len))
    (hx : (SymValV2.arg x).evalFrom args base = some (z i)) (hi : i < len.toNat) :
    symObligationHoldsV2From args base (.sliceDynElemValid sm T (.arg 0) (.arg x)) := by
  refine ⟨m, p, len, _, b, s + i * 4, hm, h0, hx, rfl, rfl, ?_, Nat.ble_eq_true_of_le (H.off hi).1⟩
  dsimp only
  rw [bits (Nat.lt_trans hi len.toNat_lt)]
  exact H.addr hp hs hi

private theorem obsGet_ok (H : Holds m b s len.toNat f) (hm : sm.evalFrom args base = some m)
    (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s)
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len))
    (hx : (SymValV2.arg x).evalFrom args base = some (z i)) (hi : i < len.toNat) :
    Obs args base (obsGet sm x) :=
  ⟨elem_ok H hm hp hs h0 hx hi, ⟨m, _, _, hm, at_ev H hm hp hs h0 hx hi, H.readAt hi⟩,
   ⟨_, get_ev H hm hp hs h0 hx hi, ok32 (H.small i hi)⟩, trivial⟩

private theorem put_ok (H : Holds m b s len.toNat f) (hm : sm.evalFrom args base = some m)
    (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s)
    (h0 : (SymValV2.arg 0).evalFrom args base = some (.slicePtr p len))
    (hx : (SymValV2.arg x).evalFrom args base = some (z i)) (hi : i < len.toNat)
    {e : SymValV2} {v : Nat} (he : e.evalFrom args base = some (u v)) (hv : v < 4294967296) :
    Obs args base (obsPut sm x e) ∧
    ∃ m', (SymMemV2.store sm (at_ sm x) T e).evalFrom args base = some m' ∧
      Holds m' b s len.toNat (set f i v) := by
  obtain ⟨m', hw, H'⟩ := H.writeAt hi hv
  refine ⟨⟨elem_ok H hm hp hs h0 hx hi,
    ⟨m, _, _, m', hm, at_ev H hm hp hs h0 hx hi, he, ok32 hv, hw⟩, trivial⟩, m', ?_, H'⟩
  rw [SymMemV2.evalFrom_store, hm, at_ev H hm hp hs h0 hx hi, he]
  show valStoreMem? m T (.ptr _) (u v) = _
  unfold valStoreMem?
  dsimp only
  rw [hw]

end

/-! Part 7: the transfer itself. -/

private abbrev Kept (p : PtrVal) (len : UInt64) (t : Nat) : TerminalOut → Prop :=
  fun out => ∃ r : Out, out = .returned r ∧ Spec.total r.callerMem p len.toNat = some t

private abbrev Walk (cm : CallerMemory) (args : List Val) (post : TerminalOut → Prop)
    (t : SymTreeV2) : Prop :=
  SymTreeHoldsV2 (entryProgForBody Captured.program 0) ⟨args, cm⟩ post
    (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) t

private theorem no_ok {cm : CallerMemory} {args : List Val} {p : PtrVal} {len : UInt64} {t : Nat}
    (h : Spec.total (extractCallerMemory cm (entryMemoryWithCaller cm)) p len.toNat = some t) :
    Walk cm args (Kept p len t) no :=
  ⟨⟨⟨_, rfl, rfl⟩, trivial⟩, entryMemoryWithCaller cm, .bool false, rfl, rfl, rfl, rfl, ⟨_, rfl, h⟩⟩

/-- The arithmetic heart: take `amount` from balance `i`, then add `amount` to what balance `j`
is after that. The sum stays the same, also when `i` and `j` are the same balance. -/
private theorem same_total (f : Nat → Nat) {i j n amount : Nat} (hi : i < n) (hj : j < n)
    (h : amount ≤ f i) :
    sum (set (set f i (f i - amount)) j (set f i (f i - amount) j + amount)) n = sum f n := by
  have h1 := sum_set f i (f i - amount) n hi
  have h2 := sum_set (set f i (f i - amount)) j (set f i (f i - amount) j + amount) n hj
  omega

private theorem reads_ok {cm : CallerMemory} {p : PtrVal} {len : UInt64} {i j amount : Nat}
    {b : AllocId} {s : Nat} {f : Nat → Nat} (hw : p.width = .isize)
    (hp : p.allocId = some b) (hs : p.offsetBytes.toNat = s)
    (H : Holds (entryMemoryWithCaller cm) b s len.toNat f)
    (hi : i < len.toNat) (hj : j < len.toNat) (ha : amount < 4294967296) :
    Walk cm [.slicePtr p len, z i, z j, u amount] (Kept p len (sum f len.toNat)) reads := by
  have hb0 : ∃ a, findAllocation b cm.allocations = some a := by
    obtain ⟨a, hf, _⟩ := H.block; exact ⟨a, hf⟩
  have hno := no_ok (args := [.slicePtr p len, z i, z j, u amount]) (H.total hp hs hb0)
  have hv := H.valid hp hs rfl .mut
  have g1 := get_ev (args := [.slicePtr p len, z i, z j, u amount]) (sm := .entry) (x := 1)
    H rfl hp hs rfl rfl hi
  have g2 := get_ev (args := [.slicePtr p len, z i, z j, u amount]) (sm := .entry) (x := 2)
    H rfl hp hs rfl rfl hj
  have fi := H.small i hi
  have fj := H.small j hj
  have hroom : room.evalFrom [.slicePtr p len, z i, z j, u amount] (entryMemoryWithCaller cm) =
      some (u (4294967295 - amount)) := bin rfl rfl (sub_num (by omega) (by omega))
  have hpoor := bin g1 (b := .arg 3) (y := u amount) rfl
    (lt_num (w := .i32) fi ha (by omega) (by omega))
  have hfull := bin g2 hroom
    (gt_num (w := .i32) fj (show 4294967295 - amount < 4294967296 by omega) (by omega) (by omega))
  let args : List Val := [.slicePtr p len, z i, z j, u amount]
  let base := entryMemoryWithCaller cm
  have a3 : (SymValV2.arg 3).evalFrom args base = some (u amount) := rfl
  have c3 : symObligationHoldsV2From args base (.checkVal (.arg 3) T) := ⟨_, a3, ok32 ha⟩
  have c1 : symObligationHoldsV2From args base (.checkVal (get .entry 1) T) := ⟨_, g1, ok32 fi⟩
  have cu : symObligationHoldsV2From args base (.checkVal (.conc .unit) .unit) := ⟨_, rfl, rfl⟩
  have cp : symObligationHoldsV2From args base (.checkVal poor .bool) := ⟨_, hpoor, rfl⟩
  have ct : symObligationHoldsV2From args base (.checkVal (.conc (.bool true)) .bool) := ⟨_, rfl, rfl⟩
  have s1 : Obs args base ([.checkVal (.conc .unit) .unit] ++ obsLt .entry 1) :=
    obs_append (obsLt_ok hw rfl rfl rfl hi hv) [_] ⟨cu, trivial⟩
  have s2 : Obs args base (obsGet .entry 1 ++ obsLt .entry 2) :=
    obs_append (obsLt_ok hw rfl rfl rfl hj hv) (obsGet .entry 1) (obsGet_ok H rfl hp hs rfl rfl hi)
  have s3 : Obs args base (obsGet .entry 2 ++
      [.checkVal (get .entry 1) T, .checkVal (.arg 3) T, .checkVal poor .bool]) :=
    obs_append (l2 := [_, _, _]) ⟨c1, c3, cp, trivial⟩
      (obsGet .entry 2) (obsGet_ok H rfl hp hs rfl rfl hj)
  have s4 : Obs args base
      [.checkVal (get .entry 2) T, .checkVal (.arg 3) T, .checkVal room T, .checkVal full .bool] :=
    ⟨⟨_, g2, ok32 fj⟩, c3, ⟨_, hroom, ok32 (by omega)⟩, ⟨_, hfull, rfl⟩, trivial⟩
  refine ⟨s1, lt_ev rfl rfl hi, s2, lt_ev rfl rfl hj, s3, _, hpoor, fun h1 => ?_, fun _ => hno⟩
  have h1 : ¬ f i < amount := of_decide_eq_false h1
  refine ⟨s4, _, hfull, fun h2 => ?_, fun _ => hno⟩
  have h2 : ¬ 4294967295 - amount < f j := of_decide_eq_false h2
  -- the first write
  have hleft : left.evalFrom [.slicePtr p len, z i, z j, u amount] (entryMemoryWithCaller cm) =
      some (u (f i - amount)) := bin g1 rfl (sub_num fi (by omega))
  obtain ⟨o1, m1, hm1, H1⟩ := put_ok (sm := .entry) (x := 1) H rfl hp hs rfl rfl hi hleft (by omega)
  have hv1 := H1.valid hp hs rfl .mut
  have g3 := get_ev (x := 2) H1 hm1 hp hs rfl rfl hj
  have le : set f i (f i - amount) j + amount < 4294967296 := by
    by_cases e : j = i
    · rw [show set f i (f i - amount) j = f i - amount from ite_eq_left e]; omega
    · rw [show set f i (f i - amount) j = f j from ite_eq_right e]; omega
  -- the second write
  have hright : right.evalFrom [.slicePtr p len, z i, z j, u amount] (entryMemoryWithCaller cm) =
      some (u (set f i (f i - amount) j + amount)) := bin g3 rfl (add_num le)
  obtain ⟨o2, m2, hm2, H2⟩ := put_ok (x := 2) H1 hm1 hp hs rfl rfl hj hright le
  have t1 : Obs args base ([.checkVal (.conc .unit) .unit, .checkVal (get .entry 1) T,
      .checkVal (.arg 3) T] ++ obsLt .entry 1) :=
    obs_append (obsLt_ok hw rfl rfl rfl hi hv) [_, _, _] ⟨cu, c1, c3, trivial⟩
  have t2 : Obs args base (obsPut .entry 1 left ++ obsLt M1 2) :=
    obs_append (obsLt_ok hw hm1 rfl rfl hj hv1) (obsPut .entry 1 left) o1
  have t3 : Obs args base (obsGet M1 2 ++ ([.checkVal (.arg 3) T] ++ obsLt M1 2)) :=
    obs_append (obs_append (obsLt_ok hw hm1 rfl rfl hj hv1) [_] ⟨c3, trivial⟩)
      (obsGet M1 2) (obsGet_ok H1 hm1 hp hs rfl rfl hj)
  have t4 : Obs args base (obsPut M1 2 right ++ [.checkVal (.conc (.bool true)) .bool]) :=
    obs_append (l2 := [_]) ⟨ct, trivial⟩ (obsPut M1 2 right) o2
  refine ⟨t1, lt_ev rfl rfl hi, t2, lt_ev rfl rfl hj, t3, lt_ev rfl rfl hj,
    t4, m2, .bool true, hm2, rfl, rfl, rfl, _, rfl, ?_⟩
  have := H2.total hp hs hb0
  rwa [same_total f hi hj (by omega)] at this

private theorem transfer_ok (q : Query) (hq : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ (p : PtrVal) (len : UInt64) (rest : List Val) (t : Nat),
      q.args = .slicePtr p len :: rest ∧ Spec.total q.callerMem p len.toNat = some t ∧
      SatisfiesPostV2 (entryProgForBody Captured.program 0) q (Kept p len t) ∧
      ¬ DivergesV2 (entryProgForBody Captured.program 0) q ∧
      ∃ out, BehaviorV2 (entryProgForBody Captured.program 0) q out := by
  have hq' := hq
  obtain ⟨args, cm⟩ := q
  obtain ⟨hcm, hargs, hrefs, _⟩ := hq
  replace hargs : checkArgsMatchV2 args [.ref .mut L, Z, Z, T] = true := hargs
  obtain ⟨v0, r0, rfl, hv0, hargs⟩ := checkArgsMatchV2_cons_iff.mp hargs
  obtain ⟨v1, r1, rfl, hv1, hargs⟩ := checkArgsMatchV2_cons_iff.mp hargs
  obtain ⟨v2, r2, rfl, hv2, hargs⟩ := checkArgsMatchV2_cons_iff.mp hargs
  obtain ⟨v3, r3, rfl, hv3, hargs⟩ := checkArgsMatchV2_cons_iff.mp hargs
  cases checkArgsMatchV2_nil_iff.mp hargs
  obtain ⟨p, len, rfl, hw⟩ := checkValV2_slicePtr_iff.mp hv0
  obtain ⟨i, rfl, hi⟩ := number hv1
  obtain ⟨j, rfl, hj⟩ := number hv2
  obtain ⟨amount, rfl, ha⟩ := number hv3
  have hm : refValidInMem (entryMemoryWithCaller cm) .mut L (.slicePtr p len) = .ok () := by
    have h : ((match refValidInMem (entryMemoryWithCaller cm) .mut L (.slicePtr p len) with
      | .ok () => true
      | .error _ => false) && _) = true := hrefs
    cases hr : refValidInMem (entryMemoryWithCaller cm) .mut L (.slicePtr p len) with
    | ok _ => rfl
    | error e => rw [hr] at h; cases h
  have hsh := refValid_shared_of_mut hm
  have key : ∃ t, Spec.total cm p len.toNat = some t ∧
      Walk cm [.slicePtr p len, z i, z j, u amount] (Kept p len t) tree := by
    cases raw_inv hm with
    | inl h =>
      have ht : ∀ mem, Spec.total mem p len.toNat = some 0 := by
        intro mem; unfold Spec.total; rw [h.1, h.2]; rfl
      refine ⟨0, ht _, obsGe_ok hw rfl rfl hi hsh, _, ge_ev rfl rfl hi, fun h1 => ?_, fun _ => no_ok (ht _)⟩
      have := of_decide_eq_false h1
      omega
    | inr h =>
      obtain ⟨b, a, hp, hf, hl, hmu, hb, hal, hin⟩ := h
      obtain ⟨f, H⟩ := holds_start hf hl hmu hb (alloc_small _ _ hcm hf) hal hin
      have hno := no_ok (args := [.slicePtr p len, z i, z j, u amount]) (H.total hp rfl ⟨a, hf⟩)
      refine ⟨_, H.total0 hp rfl, obsGe_ok hw rfl rfl hi hsh, _, ge_ev rfl rfl hi, fun h1 => ?_, fun _ => hno⟩
      have h1 : ¬ len.toNat ≤ i := of_decide_eq_false h1
      refine ⟨obsGe_ok hw rfl rfl hj hsh, _, ge_ev rfl rfl hj, fun h2 => ?_, fun _ => hno⟩
      have h2 : ¬ len.toNat ≤ j := of_decide_eq_false h2
      exact reads_ok hw hp rfl H (by omega) (by omega) ha
  obtain ⟨t, ht, hwalk⟩ := key
  have hInit := BodyCtx.initStateV2_ok_frameV2 ⟨Captured.program, 0, Captured.body_0⟩ rfl rfl hq'
  have hArg : ∀ k, k < Captured.body_0.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? [.slicePtr p len, z i, z j, u amount] k = some v := by
    intro k hk
    replace hk : k < 4 := hk
    match k, hk with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
    | 2, _ => exact ⟨_, rfl⟩
    | 3, _ => exact ⟨_, rfl⟩
  have hRuns := symExecTreeV2_sound (p := entryProgForBody Captured.program 0)
    (q := ⟨[.slicePtr p len, z i, z j, u amount], cm⟩) hcm
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) rfl rfl
    (initSymFrameV2_locals_wf 0 Captured.body_0)
    (initSymFrameV2_concretize (defId := 0) (cm := cm) hArg) tree_ok hwalk
  obtain ⟨fuel, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  obtain ⟨hPost, hTerm, out, hOut, _⟩ := wellFormed_and_spec_of_execV2 _ _ fuel _ hExec
  exact ⟨p, len, _, t, rfl, ht, hPost, hTerm, out, hOut⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hFound
    cases defId with
    | zero =>
      cases (Option.some.inj hFound : Captured.body_0 = body)
      refine ⟨hFound, rfl, fun q hq _ => ?_⟩
      obtain ⟨_, _, _, _, _, _, h, _⟩ := transfer_ok q hq
      exact h.1
    | succ _ => cases hFound
  · intro q hq
    obtain ⟨p, len, rest, t, h1, h2, h3, h4, h5⟩ := transfer_ok q hq
    exact ⟨p, len, rest, t, h1, h2, h5, h4, h3.2⟩

end Proof
