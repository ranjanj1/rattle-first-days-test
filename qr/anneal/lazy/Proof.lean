module
prelude
import Init.Omega
import Init.RCases
import Init.ByCases
import Init.Data.BitVec.Bootstrap
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.TakeDrop
import Init.Data.List.Nat.TakeDrop
import Init.Data.UInt.Lemmas
import Spec
public import Expected
import Anneal.MirSymExec.V2

namespace Proof

open Trusted Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! Part 1: numbers. `u8 n` is a Rust `u8`, `us n` is a Rust `usize`. -/

private abbrev T : MirTy := .int .i8 false
private abbrev Z : MirTy := .int .isize false
private def u8 (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 (n % 256)⟩
private def us (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 (n % 18446744073709551616)⟩

private theorem bits {n : Nat} (h : n < 18446744073709551616) : (BitVec.ofNat 128 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega
private theorem b8 (n : Nat) : (BitVec.ofNat 128 (n % 256)).toNat = n % 256 := bits (by omega)
private theorem b64 (n : Nat) : (BitVec.ofNat 128 (n % 18446744073709551616)).toNat =
    n % 18446744073709551616 := bits (by omega)
private theorem l8 (n : Nat) : (BitVec.ofNat 128 (n % 256)).toNat < intWidthModulus .i8 := by
  rw [b8]; show n % 256 < 256; omega
private theorem l64 (n : Nat) :
    (BitVec.ofNat 128 (n % 18446744073709551616)).toNat < intWidthModulus .isize := by
  rw [b64]; show n % 18446744073709551616 < 18446744073709551616; omega
private theorem t8 (n : Nat) : truncateBits .i8 (BitVec.ofNat 128 n) = BitVec.ofNat 128 (n % 256) := by
  apply bitVec_eq_of_toNat_eq
  rw [toNat_truncateBits, b8, BitVec.toNat_ofNat]
  show n % 340282366920938463463374607431768211456 % 256 = n % 256
  omega
private theorem t64 (n : Nat) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 (n % 18446744073709551616) := by
  apply bitVec_eq_of_toNat_eq
  rw [toNat_truncateBits, b64, BitVec.toNat_ofNat]
  show n % 340282366920938463463374607431768211456 % 18446744073709551616 = n % 18446744073709551616
  omega
private theorem ok8 (n : Nat) : checkValV2 (u8 n) T = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, by rw [t8, Nat.mod_mod]⟩
private theorem ok64 (n : Nat) : checkValV2 (us n) Z = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, by rw [t64, Nat.mod_mod]⟩
private theorem dec64 (n : Nat) :
    decodeScalar ⟨.isize, false, BitVec.ofNat 128 (n % 18446744073709551616)⟩ =
      Int.ofNat (n % 18446744073709551616) := by
  rw [decodeScalar_unsigned_of_lt (l64 n), b64]

private theorem add_us (a b : Nat) : evalBinOp .add (us a) (us b) = .ok (us (a + b)) := by
  unfold us
  rw [evalBinOp_add_unsigned_eq .isize (l64 a) (l64 b), b64, b64]
  rw [show Nat.mod (a % 18446744073709551616 + b % 18446744073709551616) (intWidthModulus .isize) =
      (a + b) % 18446744073709551616 from by
    show (a % 18446744073709551616 + b % 18446744073709551616) % 18446744073709551616 = _
    omega]

private theorem lt_us (a b : Nat) : evalBinOp .lt (us a) (us b) =
    .ok (.bool (decide (a % 18446744073709551616 < b % 18446744073709551616))) := by
  unfold us
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1, dec64, dec64]
  rw [decide_eq_decide.mpr (show Int.ofNat (a % 18446744073709551616) <
    Int.ofNat (b % 18446744073709551616) ↔ _ from Int.ofNat_lt)]

private theorem gt_us (a b : Nat) : evalBinOp .gt (us a) (us b) =
    .ok (.bool (decide (b % 18446744073709551616 < a % 18446744073709551616))) := by
  unfold us
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.2.1, dec64, dec64]
  rw [decide_eq_decide.mpr (show Int.ofNat (a % 18446744073709551616) >
    Int.ofNat (b % 18446744073709551616) ↔ _ from Int.ofNat_lt)]

private abbrev four : Val := .scalar ⟨.i32, true, BitVec.ofNat 128 4⟩

private theorem shl_u8 (a : Nat) : evalBinOp .shl (u8 a) four = .ok (u8 (a * 16)) := by
  unfold u8
  rw [evalBinOp_shl_unsigned_signed_rhs_eq .i8 .i32 (l8 a) (by decide), b8]
  rw [show Nat.mod (Nat.shiftLeft (a % 256) (Nat.mod (BitVec.ofNat 128 4).toNat
      (IntWidth.bitWidth .i8))) (intWidthModulus .i8) = a * 16 % 256 from by
    show ((a % 256) <<< 4) % 256 = _
    rw [Nat.shiftLeft_eq]; omega]

private theorem shr_u8 (a : Nat) : evalBinOp .shr (u8 a) four = .ok (u8 (a % 256 / 16)) := by
  unfold u8
  rw [evalBinOp_shr_unsigned_signed_rhs_eq .i8 .i32 (l8 a) (by decide), b8]
  rw [show Nat.shiftRight (a % 256) (Nat.mod (BitVec.ofNat 128 4).toNat
      (IntWidth.bitWidth .i8)) = a % 256 / 16 % 256 from by
    show (a % 256) >>> 4 = _
    rw [Nat.shiftRight_eq_div_pow]; omega]

private theorem and_u8 (a : Nat) : evalBinOp .bitAnd (u8 a) (u8 15) = .ok (u8 (a % 16)) := by
  unfold u8
  rw [evalBinOp_bitAnd_eq .i8 false _ _ (l8 a) (l8 15), b8, b8, t8]
  rw [show Nat.land (a % 256) (15 % 256) = a % 16 from by
    show (a % 256) &&& (2 ^ 4 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega]

private theorem or_u8 (a b : Nat) :
    evalBinOp .bitOr (u8 a) (u8 b) = .ok (u8 ((a % 256) ||| (b % 256))) := by
  unfold u8
  rw [evalBinOp_bitOr_eq .i8 false _ _ (l8 a) (l8 b), b8, b8, t8] <;> rfl

private theorem xor_u8 (a b : Nat) :
    evalBinOp .bitXor (u8 a) (u8 b) = .ok (u8 ((a % 256) ^^^ (b % 256))) := by
  unfold u8
  rw [evalBinOp_bitXor_eq .i8 false _ _ (l8 a) (l8 b), b8, b8, t8] <;> rfl

private theorem to_u8 (a : Nat) : evalIntToIntCast (us a) T = .ok (u8 a) := by
  unfold us u8
  rw [evalIntToIntCast_unsigned, b64]
  rw [show Nat.mod (Nat.mod (a % 18446744073709551616) (intWidthModulus .isize))
      (intWidthModulus .i8) = a % 256 from by
    show a % 18446744073709551616 % 18446744073709551616 % 256 = _
    omega]

private theorem to_us (a : Nat) : evalIntToIntCast (u8 a) Z = .ok (us (a % 256)) := by
  unfold us u8
  rw [evalIntToIntCast_unsigned, b8]
  rw [show Nat.mod (Nat.mod (a % 256) (intWidthModulus .i8)) (intWidthModulus .isize) =
      a % 256 % 18446744073709551616 from by
    show a % 256 % 256 % 18446744073709551616 = _
    omega]

/-- The two halves of a byte: `|` is `+` when the first number ends in four zero bits. -/
private theorem or_halves {x y : Nat} (hx : x % 16 = 0) (hy : y < 16) : x ||| y = x + y := by
  have h := Nat.shiftLeft_add_eq_or_of_lt (i := 4) (show y < 2 ^ 4 from hy) (x / 16)
  rw [Nat.shiftLeft_eq, show x / 16 * 2 ^ 4 = x by omega] at h
  exact h.symm

private theorem pass1 {α : Type} {t e : α} : (if (!true) = true then t else e) = e := rfl
private theorem pass2 {α : Type} {t e : α} : (if (!true || !true) = true then t else e) = e := rfl

/-! Part 2: arrays. `cells f 0 n` is the array of the bytes `f 0`, `f 1`, ..., `f (n - 1)`. -/

private def cells (f : Nat → Nat) : Nat → Nat → List Val
  | _, 0 => []
  | s, n + 1 => u8 (f s) :: cells f (s + 1) n

private def upd (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun j => if j = k then v else f j
private theorem upd_same (f : Nat → Nat) (k v : Nat) : upd f k v k = v := ite_eq_left rfl
private theorem upd_ne {f : Nat → Nat} {k v j : Nat} (h : j ≠ k) : upd f k v j = f j := ite_eq_right h

private theorem cells_same {f g : Nat → Nat} : ∀ n s, (∀ j, s ≤ j → g j = f j) →
    cells g s n = cells f s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    show u8 (g s) :: cells g (s + 1) n = u8 (f s) :: cells f (s + 1) n
    rw [h s (Nat.le_refl s), cells_same n (s + 1) fun j hj => h j (by omega)]

private theorem cells_get (f : Nat → Nat) : ∀ n s k, k < n →
    MirSemantics.getElem? (cells f s n) k = some (u8 (f (s + k)))
  | 0, _, _, h => by omega
  | _ + 1, _, 0, _ => rfl
  | n + 1, s, k + 1, h => by
    show MirSemantics.getElem? (cells f (s + 1) n) k = _
    rw [cells_get f n (s + 1) k (by omega), show s + 1 + k = s + (k + 1) by omega]

private theorem cells_set (f : Nat → Nat) (v : Nat) : ∀ n s k, k < n →
    setElem? (cells f s n) k (u8 v) = some (cells (upd f (s + k) v) s n)
  | 0, _, _, h => by omega
  | n + 1, s, 0, _ => by
    show some (u8 v :: cells f (s + 1) n) =
      some (u8 (upd f s v s) :: cells (upd f s v) (s + 1) n)
    rw [upd_same, cells_same (f := f) n (s + 1) fun j hj => upd_ne (by omega)]
  | n + 1, s, k + 1, h => by
    have ih := cells_set f v n (s + 1) k (by omega)
    rw [show s + 1 + k = s + (k + 1) by omega] at ih
    show setElem? (u8 (f s) :: cells f (s + 1) n) (k + 1) (u8 v) =
      some (u8 (upd f (s + (k + 1)) v s) :: cells (upd f (s + (k + 1)) v) (s + 1) n)
    rw [upd_ne (f := f) (k := s + (k + 1)) (v := v) (j := s) (by omega)]
    simp only [setElem?, ih]

private theorem cells_len (f : Nat → Nat) : ∀ n s, (cells f s n).length = n
  | 0, _ => rfl
  | n + 1, s => congrArg (· + 1) (cells_len f n (s + 1))

private theorem cells_uni (f : Nat → Nat) : ∀ n s,
    checkValUniformV2 (fun v => checkValV2 v T) (cells f s n) = true
  | 0, _ => rfl
  | n + 1, s => by
    show (checkValV2 (u8 (f s)) T && checkValUniformV2 (fun v => checkValV2 v T) (cells f (s + 1) n)) = true
    rw [ok8, cells_uni f n (s + 1)]; rfl

private theorem cells_ok (f : Nat → Nat) (n : Nat) :
    checkValV2 (.array (cells f 0 n)) (.array T n) = true := by
  show (Nat.beq (cells f 0 n).length n &&
    checkValUniformV2 (fun v => checkValV2 v T) (cells f 0 n)) = true
  rw [cells_len, Nat.beq_refl, cells_uni]; rfl

private theorem index_in {k n : Nat} (h : k < n) : constantIndexOffset n k (k + 1) false = .ok k := by
  unfold constantIndexOffset
  rw [show Nat.ble (k + 1) n = true from Nat.ble_eq_true_of_le h,
    show Nat.blt k n = true from Nat.ble_eq_true_of_le h]
  rfl

/-! Part 3: bytes in memory. `Holds m p n t` says: in memory `m`, the `n` bytes that `p` points to
are there, and they are `t 0`, `t 1`, ... -/

private structure Holds (m : MemoryState) (p : PtrVal) (n : Nat) (t : Nat → Nat) : Prop where
  small : ∀ k, k < n → t k < 256
  get : ∀ k, k < n → ∃ b a, p.allocId = some b ∧ findAllocation b m.allocations = some a ∧
    a.live = true ∧ p.offsetBytes.toNat + n ≤ a.bytes.length ∧
    p.offsetBytes.toNat + n < 18446744073709551616 ∧
    loadIndirectV2 m T ⟨b, p.offsetBytes.toNat + k⟩ = .ok (some (u8 (t k)))

private theorem decode_byte (c : UInt8) (q : Option AllocId) :
    decodeValV2 profileV2TargetEndian T [.init c q] = .ok (some (u8 c.toNat)) := by
  have hc : c.toNat < 256 := c.toNat_lt
  show (match (if (truncateBits .i8 (BitVec.ofNat 128 (c.toNat + 256 * 0)) !=
        BitVec.ofNat 128 (c.toNat + 256 * 0)) then Except.error FaultKind.unsupported
      else Except.ok (Val.scalar ⟨.i8, false,
        truncateBits .i8 (BitVec.ofNat 128 (c.toNat + 256 * 0))⟩)) with
    | Except.ok v => Except.ok (some v)
    | Except.error k => Except.error k) = _
  have h1 : c.toNat + 256 * 0 = c.toNat % 256 := by omega
  rw [t8, h1, Nat.mod_mod, bne_self_eq_false]
  rfl

private theorem byte_at {m : MemoryState} {b : AllocId} {a : Allocation} {o : Nat} {c : UInt8}
    {q : Option AllocId} (hf : findAllocation b m.allocations = some a) (hl : a.live = true)
    (hi : a.bytes[o]? = some (.init c q)) :
    loadIndirectV2 m T ⟨b, o⟩ = .ok (some (u8 c.toNat)) := by
  have ho : o < a.bytes.length := by
    by_cases h : o < a.bytes.length
    · exact h
    · rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  have e : loadIndirectV2 m T ⟨b, o⟩ = (match readBytes m ⟨b, o⟩ 1 0 with
    | .error k => .error k
    | .ok bytes => decodeValV2 profileV2TargetEndian T bytes) := rfl
  have ha : isAligned a o 0 = true := by
    show (Nat.ble 0 a.alignLog2 && Nat.beq (o % 1) 0) = true
    rw [Nat.mod_one]; rfl
  rw [e, readBytes_ok_of_alloc (place := ⟨b, o⟩) hf hl (Nat.ble_eq_true_of_le ho) ha]
  dsimp only
  cases hd : a.bytes.drop o with
  | nil =>
    have := congrArg List.length hd
    rw [List.length_drop] at this
    have : a.bytes.length - o = 0 := this
    omega
  | cons x r =>
    have hx : (List.drop o a.bytes)[0]? = (x :: r)[0]? := congrArg (fun l => l[0]?) hd
    rw [List.getElem?_drop] at hx
    have hx : a.bytes[o]? = some x := hx
    rw [hi] at hx; cases hx
    exact decode_byte c q

private theorem byte_ok {m : MemoryState} {b : AllocId} {a : Allocation} {o : Nat}
    (hf : findAllocation b m.allocations = some a) (hl : a.live = true) (ho : o < a.bytes.length)
    (hi : a.bytes[o]? ≠ some AllocByte.uninit) :
    ∃ v, v < 256 ∧ loadIndirectV2 m T ⟨b, o⟩ = .ok (some (u8 v)) := by
  cases hx : a.bytes[o]? with
  | none => have := List.getElem?_eq_none_iff.mp hx; omega
  | some x =>
    cases x with
    | uninit => exact absurd hx hi
    | init c q => exact ⟨c.toNat, c.toNat_lt, byte_at hf hl hx⟩

private theorem init_at : ∀ (l : List AllocByte), isSliceAllInit l = true →
    ∀ i : Nat, l[i]? ≠ some AllocByte.uninit
  | [], _, i => by simp
  | .uninit :: _, h, _ => nomatch h
  | .init _ _ :: l, h, 0 => by simp
  | .init _ _ :: l, h, i + 1 => by rw [List.getElem?_cons_succ]; exact init_at l h i

private theorem holds_of {m : MemoryState} {p : PtrVal} {n : Nat}
    (h : 0 < n → ∃ b a, p.allocId = some b ∧ findAllocation b m.allocations = some a ∧
      a.live = true ∧ p.offsetBytes.toNat + n ≤ a.bytes.length ∧
      a.bytes.length < 9223372036854775808 ∧
      isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take n) = true) :
    ∃ t, Holds m p n t := by
  have key : ∀ k, k < n → ∃ b a, p.allocId = some b ∧ findAllocation b m.allocations = some a ∧
      a.live = true ∧ p.offsetBytes.toNat + n ≤ a.bytes.length ∧
      a.bytes.length < 9223372036854775808 ∧
      ∃ v, v < 256 ∧ loadIndirectV2 m T ⟨b, p.offsetBytes.toNat + k⟩ = .ok (some (u8 v)) := by
    intro k hk
    obtain ⟨b, a, hp, hf, hl, hb, hs, hi⟩ := h (by omega)
    have hi' := init_at _ hi k
    rw [List.getElem?_take, ite_eq_left hk, List.getElem?_drop] at hi'
    exact ⟨b, a, hp, hf, hl, hb, hs, byte_ok hf hl (by omega) hi'⟩
  refine ⟨fun k => match p.allocId with
    | none => 0
    | some b => match loadIndirectV2 m T ⟨b, p.offsetBytes.toNat + k⟩ with
      | .ok (some (.scalar sv)) => sv.bits.toNat
      | _ => 0, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨b, a, hp, _, _, _, _, v, hv, hd⟩ := key k hk
    rw [hp]; dsimp only; rw [hd]; dsimp only [u8]; rw [b8]; omega
  · obtain ⟨b, a, hp, hf, hl, hb, hs, v, hv, hd⟩ := key k hk
    refine ⟨b, a, hp, hf, hl, hb, by omega, ?_⟩
    rw [hp]; dsimp only; rw [hd]; dsimp only [u8]; rw [b8, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv]

private theorem Holds.byteAt {cm : CallerMemory} {p : PtrVal} {n : Nat} {t : Nat → Nat}
    (H : Holds (entryMemoryWithCaller cm) p n t) {k : Nat} (hk : k < n) :
    Spec.byteAt cm p k = some (t k) := by
  obtain ⟨b, a, hp, _, _, _, _, hd⟩ := H.get k hk
  unfold Spec.byteAt
  rw [hp]; dsimp only; rw [hd]; dsimp only [u8]; rw [b8, Nat.mod_eq_of_lt (H.small k hk)]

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

/-- What Rust guarantees about `text: &[u8]`. -/
private theorem text_holds {cm : CallerMemory} {p : PtrVal} {len : UInt64}
    (hcm : validCallerMemory cm = true)
    (h : refValidInMem (entryMemoryWithCaller cm) .shared (.slice T) (.slicePtr p len) = .ok ()) :
    ∃ t, Holds (entryMemoryWithCaller cm) p len.toNat t := by
  have e : refValidInMem (entryMemoryWithCaller cm) .shared (.slice T) (.slicePtr p len) =
    (match sliceFromRawPartsCheck (entryMemoryWithCaller cm) false 1 0 p len with
     | .error k => .error k
     | .ok _ => .ok ()) := rfl
  rw [e] at h
  cases hc : sliceFromRawPartsCheck (entryMemoryWithCaller cm) false 1 0 p len with
  | error k => rw [hc] at h; cases h
  | ok v =>
    obtain ⟨_, _, h0, h1⟩ := sliceFromRawPartsCheck_u8_inv hc
    apply holds_of
    intro hn
    cases hp : p.allocId with
    | none => have := (h0 hp).2; omega
    | some b =>
      obtain ⟨a, hf, hl, hb, _, hi⟩ := h1 b hp
      exact ⟨b, a, rfl, hf, hl, hb, alloc_small _ _ hcm hf, hi⟩

private theorem chunks_next (n : Nat) (l : List AllocByte) :
    decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian T) (n + 1) l =
      (match decodeValV2 profileV2TargetEndian T (l.take 1),
          decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian T) n (l.drop 1) with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok none, _ => .ok none
        | _, .ok none => .ok none
        | .ok (some v), .ok (some vs) => .ok (some (v :: vs))) := rfl

private theorem chunks_init : ∀ n (l : List AllocByte) (vs : List Val),
    decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian T) n l = .ok (some vs) →
      isSliceAllInit l = true
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => nomatch h
  | n + 1, l, vs, h => by
    rw [chunks_next] at h
    cases hr : decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian T) n (l.drop 1) with
    | error k =>
      rw [hr] at h
      cases hx : decodeValV2 profileV2TargetEndian T (l.take 1) with
      | error _ => rw [hx] at h; cases h
      | ok o => rw [hx] at h; cases o <;> cases h
    | ok o =>
      cases l with
      | nil => cases h
      | cons x r =>
        cases x with
        | uninit => rw [hr] at h; cases o <;> cases h
        | init c q =>
          cases o with
          | none =>
            rw [hr] at h
            cases hx : decodeValV2 profileV2TargetEndian T ((AllocByte.init c q :: r).take 1) with
            | error _ => rw [hx] at h; cases h
            | ok o => rw [hx] at h; cases o <;> cases h
          | some ws => exact chunks_init n r ws hr

/-- What Rust guarantees about `code: &[u8; 19]`. -/
private theorem code_holds {cm : CallerMemory} {p : PtrVal} (hcm : validCallerMemory cm = true)
    (h : refValidInMem (entryMemoryWithCaller cm) .shared (.array T 19) (.ptr p) = .ok ()) :
    ∃ t, Holds (entryMemoryWithCaller cm) p 19 t := by
  obtain ⟨al, o, w⟩ := p
  cases al with
  | none =>
    have h0 : (Nat.beq o.toNat 0 || true) = false :=
      (V2Memory.Internal.ite_err_eq_ok (V2Memory.Internal.ite_err_eq_ok h).2).1
    rw [Bool.or_true] at h0; cases h0
  | some b =>
    have e : refValidInMem (entryMemoryWithCaller cm) .shared (.array T 19) (.ptr ⟨some b, o, w⟩) =
      (match findAllocation b (entryMemoryWithCaller cm).allocations with
       | none => .error .undefined
       | some a =>
         if !a.live || !isInBounds a o.toNat 19 || !isAligned a o.toNat 0 then
           .error .undefined
         else
           match decodeValV2 profileV2TargetEndian (.array T 19) ((a.bytes.drop o.toNat).take 19) with
           | .ok (some v) =>
             recOwnedValidFromV2 (entryMemoryWithCaller cm) false [b] (.array T 19) v
           | .ok none => .error .undefined
           | .error k => .error k) := rfl
    rw [e] at h
    apply holds_of
    intro _
    cases hf : findAllocation b (entryMemoryWithCaller cm).allocations with
    | none => rw [hf] at h; cases h
    | some a =>
      rw [hf] at h
      dsimp only at h
      obtain ⟨hg, h⟩ := V2Memory.Internal.ite_err_eq_ok h
      cases hl : a.live with
      | false => rw [hl] at hg; cases hg
      | true =>
        cases hb : isInBounds a o.toNat 19 with
        | false => rw [hl, hb] at hg; cases hg
        | true =>
          refine ⟨b, a, rfl, hf, hl, Nat.le_of_ble_eq_true hb, alloc_small _ _ hcm hf, ?_⟩
          have ed : decodeValV2 profileV2TargetEndian (.array T 19)
              ((a.bytes.drop o.toNat).take 19) =
            (if !Nat.beq ((a.bytes.drop o.toNat).take 19).length 19 then
              .error .unsupported
             else match decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian T) 19
                ((a.bytes.drop o.toNat).take 19) with
              | .error k => .error k
              | .ok none => .ok none
              | .ok (some vs) => .ok (some (.array vs))) := rfl
          cases hc : decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian T) 19
              ((a.bytes.drop o.toNat).take 19) with
          | ok o =>
            cases o with
            | some vs => exact chunks_init _ _ _ hc
            | none =>
              rw [ed, hc] at h
              cases hq : Nat.beq ((a.bytes.drop o.toNat).take 19).length 19 <;>
                rw [hq] at h <;> cases h
          | error k =>
            rw [ed, hc] at h
            cases hq : Nat.beq ((a.bytes.drop o.toNat).take 19).length 19 <;>
              rw [hq] at h <;> cases h

/-! Part 4: one step of the compiled program at a time. `Go .. b i l` says: from statement `i` of
block `b`, with the local variables `l`, the function runs to its end and `post` holds there.
Anneal has no ready-made steps for `[0u8; 19]` and `out[i] = ..`, so they are here. -/

private abbrev Go (P : Program) (d : DefId) (cm : CallerMemory) (m : MemoryState)
    (post : TerminalOut → Prop) (b i : Nat) (l : List LocalSlot) : Prop :=
  RunsV2 P post (stateV2 (frameV2 d b i l) cm m)

private noncomputable def stmtAt (C : Body) (b i : Nat) : Option StatementKind :=
  match MirSemantics.getElem? C.basicBlocks b with
  | some bb => MirSemantics.getElem? bb.statements i
  | none => none

private noncomputable def termAt (C : Body) (b i : Nat) : Option TerminatorKind :=
  match MirSemantics.getElem? C.basicBlocks b with
  | some bb =>
    match MirSemantics.getElem? bb.statements i with
    | none => if Nat.beq i bb.statements.length && !bb.cleanup then some bb.terminator else none
    | some _ => none
  | none => none

private noncomputable def plain (l : List LocalSlot) (x : Nat) : Bool :=
  match MirSemantics.getElem? l x with
  | some (.immediate _) => true
  | _ => false

private theorem stmt_inv {C : Body} {b i : Nat} {s : StatementKind} (h : stmtAt C b i = some s) :
    ∃ bb, MirSemantics.getElem? C.basicBlocks b = some bb ∧
      MirSemantics.getElem? bb.statements i = some s := by
  unfold stmtAt at h
  cases hb : MirSemantics.getElem? C.basicBlocks b with
  | none => rw [hb] at h; cases h
  | some bb => rw [hb] at h; exact ⟨bb, rfl, h⟩

private theorem term_inv {C : Body} {b i : Nat} {t : TerminatorKind} (h : termAt C b i = some t) :
    ∃ bb, MirSemantics.getElem? C.basicBlocks b = some bb ∧
      MirSemantics.getElem? bb.statements i = none ∧ Nat.beq i bb.statements.length = true ∧
      bb.terminator = t ∧ bb.cleanup = false := by
  unfold termAt at h
  cases hb : MirSemantics.getElem? C.basicBlocks b with
  | none => rw [hb] at h; cases h
  | some bb =>
    rw [hb] at h
    dsimp only at h
    cases hs : MirSemantics.getElem? bb.statements i with
    | some _ => rw [hs] at h; cases h
    | none =>
      rw [hs] at h
      dsimp only at h
      cases hl : Nat.beq i bb.statements.length with
      | false => rw [hl] at h; cases h
      | true =>
        cases hc : bb.cleanup with
        | true => rw [hl, hc] at h; cases h
        | false => rw [hl, hc] at h; exact ⟨bb, rfl, hs, hl, Option.some.inj h, hc⟩

section Steps

variable {P : Program} {C : Body} {d : DefId} {cm : CallerMemory} {m : MemoryState}
  {post : TerminalOut → Prop} {b i : Nat} {l l1 l2 : List LocalSlot}

private theorem one (hC : MirSemantics.getElem? P.bodies d = some C) {s : StatementKind} {i' : Nat}
    (rest : Go P d cm m post b i' l2) (h : stmtAt C b i = some s)
    (he : evalStatementV2 C (frameV2 d b i l) m cm s = .step (stateV2 (frameV2 d b i' l2) cm m)) :
    Go P d cm m post b i l := by
  obtain ⟨bb, hb, hs⟩ := stmt_inv h
  exact runsV2_step ((evalStepV2_stmt hC hb hs).trans he) rest

private theorem live (hC : MirSemantics.getElem? P.bodies d = some C) {x : Nat} {ty : MirTy}
    {old : LocalSlot} (rest : Go P d cm m post b (i + 1) l2)
    (h : stmtAt C b i = some (.storageLive x) := by rfl)
    (h1 : MirSemantics.getElem? C.locals x = some ty := by rfl)
    (h2 : MirSemantics.getElem? l x = some old := by rfl)
    (h3 : setElem? l x (liveUninitSlot ty) = some l2 := by rfl)
    (h4 : deallocateLocal m old = .ok m := by rfl) : Go P d cm m post b i l :=
  one hC rest h (evalStatementV2_storageLive h1 h2 h3 h4)

private theorem dead (hC : MirSemantics.getElem? P.bodies d = some C) {x : Nat}
    {old : LocalSlot} (rest : Go P d cm m post b (i + 1) l2)
    (h : stmtAt C b i = some (.storageDead x) := by rfl)
    (h1 : Nat.beq x 0 = false := by rfl)
    (h2 : MirSemantics.getElem? l x = some old := by rfl)
    (h3 : setElem? l x .dead = some l2 := by rfl)
    (h4 : deallocateLocal m old = .ok m := by rfl) : Go P d cm m post b i l :=
  one hC rest h (evalStatementV2_storageDead h1 h2 h3 h4)

/-! Reading an operand. -/

private structure Gives (L : List MirTy) (l : List LocalSlot) (m : MemoryState) (o : Operand)
    (ty : MirTy) (v : Val) (l1 : List LocalSlot) : Prop where
  eq : evalOperandToSlotV2 L l m o = .ok (ty, some v, l1, m)

variable {L : List MirTy}

private theorem op_copy {x : Nat} {ty : MirTy} {v : Val}
    (h1 : MirSemantics.getElem? L x = some ty := by rfl)
    (h2 : MirSemantics.getElem? l x = some (.immediate (some v)) := by rfl)
    (h3 : isSupportedV2LocalTy ty = true := by rfl) : Gives L l m (.copy ⟨x, []⟩) ty v l := by
  refine ⟨?_⟩
  show readPlaceV2 L l m false ⟨x, []⟩ = _
  unfold readPlaceV2
  dsimp only
  rw [h1, h2]
  dsimp only
  rw [h3]
  rfl

private theorem op_move {x : Nat} {ty : MirTy} {v : Val}
    (h1 : MirSemantics.getElem? L x = some ty := by rfl)
    (h2 : MirSemantics.getElem? l x = some (.immediate (some v)) := by rfl)
    (h3 : isSupportedV2LocalTy ty = true := by rfl)
    (h4 : setElem? l x (liveUninitSlot ty) = some l1 := by rfl) :
    Gives L l m (.move ⟨x, []⟩) ty v l1 := by
  refine ⟨?_⟩
  show readPlaceV2 L l m true ⟨x, []⟩ = _
  unfold readPlaceV2
  dsimp only
  rw [h1, h2]
  dsimp only
  rw [h3, h4]
  rfl

private theorem op_const {w : IntWidth} {s : Bool} {k : Nat}
    (h : truncateBits w (BitVec.ofNat 128 k) = BitVec.ofNat 128 k) :
    Gives L l m (.constant ⟨.int w s, .scalar (BitVec.ofNat 128 k)⟩) (.int w s)
      (.scalar ⟨w, s, BitVec.ofNat 128 k⟩) l := by
  have e : evalConstLit (.int w s) (.scalar (BitVec.ofNat 128 k)) =
      .ok (.scalar ⟨w, s, BitVec.ofNat 128 k⟩) := by
    show (if truncateBits w (BitVec.ofNat 128 k) != BitVec.ofNat 128 k then
      Except.error FaultKind.unsupported
      else Except.ok (Val.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 k)⟩)) = _
    rw [h, bne_self_eq_false]
    rfl
  refine ⟨?_⟩
  show (match evalConstLit (.int w s) (.scalar (BitVec.ofNat 128 k)) with
    | .ok v => Except.ok (MirTy.int w s, some v, l, m)
    | .error k => Except.error k) = _
  rw [e]

private theorem op_us {k : Nat} (h : k < 18446744073709551616 := by decide) :
    Gives L l m (.constant ⟨Z, .scalar (BitVec.ofNat 128 k)⟩) Z (us k) l := by
  have := op_const (L := L) (l := l) (m := m) (w := .isize) (s := false) (k := k)
    (by rw [t64, Nat.mod_eq_of_lt h])
  unfold us; rwa [Nat.mod_eq_of_lt h]

private theorem op_u8 {k : Nat} (h : k < 256 := by decide) :
    Gives L l m (.constant ⟨T, .scalar (BitVec.ofNat 128 k)⟩) T (u8 k) l := by
  have := op_const (L := L) (l := l) (m := m) (w := .i8) (s := false) (k := k)
    (by rw [t8, Nat.mod_eq_of_lt h])
  unfold u8; rwa [Nat.mod_eq_of_lt h]

private theorem op_four :
    Gives L l m (.constant ⟨.int .i32 true, .scalar (BitVec.ofNat 128 4)⟩) (.int .i32 true) four l :=
  op_const (truncateBits_of_toNat_lt (by decide))

private theorem op_unit : Gives L l m (.constant ⟨.unit, .zeroSized⟩) .unit .unit l := ⟨rfl⟩

private theorem index_ok {y k : Nat} (h1 : MirSemantics.getElem? L y = some Z)
    (h2 : MirSemantics.getElem? l y = some (.immediate (some (us k))))
    (hk : k < 18446744073709551616) :
    resolveIndexProjsV2 L l m [.index y] = .ok [.constantIndex k (k + 1) false] := by
  have e : readIndexLocalV2 L l m y = .ok k := by
    unfold readIndexLocalV2
    rw [h1, h2]
    show Except.ok (BitVec.ofNat 128 (k % 18446744073709551616)).toNat = _
    rw [b64, Nat.mod_eq_of_lt hk]
  show (match readIndexLocalV2 L l m y with
    | .error k => Except.error k
    | .ok i => consResolvedProjV2 (.constantIndex i (i + 1) false) (.ok [])) = _
  rw [e]
  rfl

/-- `out[k]` -/
private theorem op_item {x y n k : Nat} {f : Nat → Nat}
    (h2 : MirSemantics.getElem? l x = some (.immediate (some (.array (cells f 0 n)))) := by rfl)
    (h1 : MirSemantics.getElem? L x = some (.array T n) := by rfl)
    (h4 : MirSemantics.getElem? l y = some (.immediate (some (us k))) := by rfl)
    (h3 : MirSemantics.getElem? L y = some Z := by rfl)
    (hk : k < n ∧ n < 100 := by omega) :
    Gives L l m (.copy ⟨x, [.index y]⟩) T (u8 (f k)) l := by
  have e : projectValFieldV2 (.array T n) (.array (cells f 0 n)) [.constantIndex k (k + 1) false] =
      .ok (T, u8 (f k)) := by
    show (match (if !Nat.beq (cells f 0 n).length n then Except.error FaultKind.unsupported else
        match constantIndexOffset n k (k + 1) false with
        | .error k => Except.error k
        | .ok idx =>
          match MirSemantics.getElem? (cells f 0 n) idx with
          | some v => Except.ok (T, v)
          | none => Except.error FaultKind.undefined) with
      | .error k => Except.error k
      | .ok (ty, v) => Except.ok (ty, v)) = _
    rw [cells_len, Nat.beq_refl, index_in hk.1, pass1]
    dsimp only
    rw [cells_get f n 0 k hk.1, Nat.zero_add]
  refine ⟨?_⟩
  show readPlaceV2 L l m false ⟨x, [.index y]⟩ = _
  unfold readPlaceV2
  dsimp only
  rw [h1, h2]
  show (match resolveIndexProjsV2 L l m [.index y] with
    | .error k => Except.error k
    | .ok projs =>
      match projectValFieldV2 (.array T n) (.array (cells f 0 n)) projs with
      | .error k => Except.error k
      | .ok (ty, v) => Except.ok (ty, some v, l, m)) = _
  rw [index_ok h3 h4 (by omega)]
  dsimp only
  rw [e]

/-- `text[k]` in `write` -/
private theorem op_text {x y k : Nat} {p : PtrVal} {len : UInt64} {t : Nat → Nat}
    (H : Holds m p len.toNat t)
    (h2 : MirSemantics.getElem? l x = some (.immediate (some (.slicePtr p len))) := by rfl)
    (h1 : MirSemantics.getElem? L x = some (.ref .shared (.slice T)) := by rfl)
    (h4 : MirSemantics.getElem? l y = some (.immediate (some (us k))) := by rfl)
    (h3 : MirSemantics.getElem? L y = some Z := by rfl)
    (hk : k < len.toNat := by omega) :
    Gives L l m (.copy ⟨x, [.deref, .index y]⟩) T (u8 (t k)) l := by
  obtain ⟨b, a, hp, hf, hl, hb, hw, hd⟩ := H.get k hk
  have ha : isAligned a (p.offsetBytes.toNat + k) 0 = true := by
    show (Nat.ble 0 a.alignLog2 && Nat.beq ((p.offsetBytes.toNat + k) % 1) 0) = true
    rw [Nat.mod_one]; rfl
  have hi : isInBounds a (p.offsetBytes.toNat + k) 1 = true :=
    Nat.ble_eq_true_of_le (show p.offsetBytes.toNat + k + 1 ≤ a.bytes.length by omega)
  have e : sliceElemAddrV2 m T p len.toNat [.constantIndex k (k + 1) false] =
      .ok (T, b, p.offsetBytes.toNat + k) := by
    show (match constantIndexOffset len.toNat k (k + 1) false with
      | .error e => Except.error e
      | .ok idx =>
        match p.allocId with
        | none => Except.error FaultKind.unsupported
        | some aid =>
          match findAllocation aid m.allocations with
          | none => Except.error FaultKind.undefined
          | some a =>
            if !a.live || !isInBounds a (p.offsetBytes.toNat + idx * 1) 1 ||
                !isAligned a (p.offsetBytes.toNat + idx * 1) 0 then
              Except.error FaultKind.undefined
            else
              Except.ok (T, aid, p.offsetBytes.toNat + idx * 1 + 0)) = _
    rw [index_in hk]
    dsimp only
    rw [hp]
    dsimp only
    rw [hf]
    dsimp only
    rw [Nat.mul_one, hl, hi, ha]
    rfl
  refine ⟨?_⟩
  show readPlaceV2 L l m false ⟨x, [.deref, .index y]⟩ = _
  unfold readPlaceV2
  dsimp only
  rw [h1, h2]
  show (match resolveIndexProjsV2 L l m [.index y] with
    | .error k => Except.error k
    | .ok rest => readDerefSliceV2 l m (.slice T) (.immediate (some (.slicePtr p len))) rest) = _
  rw [index_ok h3 h4 (by omega)]
  show (match sliceElemAddrV2 m T p len.toNat [.constantIndex k (k + 1) false] with
    | .error k => Except.error k
    | .ok (ty, aid, off) =>
      match loadIndirectV2 m ty ⟨aid, off⟩ with
      | .error k => Except.error k
      | .ok v => Except.ok (ty, v, l, m)) = _
  rw [e]
  dsimp only
  rw [hd]

/-- `code[k]` in `read` -/
private theorem op_code {x y k : Nat} {p : PtrVal} {t : Nat → Nat}
    (H : Holds m p 19 t)
    (h2 : MirSemantics.getElem? l x = some (.immediate (some (.ptr p))) := by rfl)
    (h1 : MirSemantics.getElem? L x = some (.ref .shared (.array T 19)) := by rfl)
    (h4 : MirSemantics.getElem? l y = some (.immediate (some (us k))) := by rfl)
    (h3 : MirSemantics.getElem? L y = some Z := by rfl)
    (hk : k < 19 := by omega) :
    Gives L l m (.copy ⟨x, [.deref, .index y]⟩) T (u8 (t k)) l := by
  obtain ⟨b, a, hp, hf, hl, hb, hw, hd⟩ := H.get k hk
  have ha : isAligned a p.offsetBytes.toNat 0 = true := by
    show (Nat.ble 0 a.alignLog2 && Nat.beq (p.offsetBytes.toNat % 1) 0) = true
    rw [Nat.mod_one]; rfl
  have hi : isInBounds a p.offsetBytes.toNat 19 = true := Nat.ble_eq_true_of_le hb
  have e1 : projectMemoryLayoutV2 (.array T 19) [.constantIndex k (k + 1) false] = .ok (T, k) := by
    show (match constantIndexOffset 19 k (k + 1) false with
      | .error e => Except.error e
      | .ok idx => Except.ok (T, idx * 1 + 0)) = _
    rw [index_in hk]
    dsimp only
    rw [Nat.mul_one]
    rfl
  have e2 : underAlignedPlaceAlignV2 (.rawPtr .shared (.array T 19))
      [.deref, .constantIndex k (k + 1) false] = none := by
    show (match (match constantIndexOffset 19 k (k + 1) false with
        | .error _ => none
        | .ok idx => some (T, Nat.min (restrictAlignForOffsetV2 0 (idx * 1)) 0)) with
      | some (ty, al) =>
        match layoutOfTyV2 ty with
        | some lay => if Nat.blt al lay.alignLog2 then some al else none
        | none => none
      | none => none) = none
    rw [index_in hk]
    rfl
  have e3 : loadPlaceLeafAtV2 m (.rawPtr .shared (.array T 19))
      [.deref, .constantIndex k (k + 1) false] T ⟨b, p.offsetBytes.toNat + k⟩ =
      .ok (some (u8 (t k))) := by
    unfold loadPlaceLeafAtV2
    rw [e2]
    exact hd
  refine ⟨?_⟩
  show readPlaceV2 L l m false ⟨x, [.deref, .index y]⟩ = _
  unfold readPlaceV2
  dsimp only
  rw [h1, h2]
  show (match resolveIndexProjsV2 L l m [.index y] with
    | .error k => Except.error k
    | .ok rest =>
      readDerefProjectedV2 l m true (.array T 19) (.immediate (some (.ptr p))) rest) = _
  rw [index_ok h3 h4 (by omega)]
  dsimp only
  unfold readDerefProjectedV2
  rw [ite_bool_false (show isUnsizedTy (.array T 19) = false from rfl),
    show layoutOfTyV2 (.array T 19) = some ⟨19, 0⟩ from rfl]
  dsimp only
  rw [e1]
  dsimp only
  rw [show layoutOfTyV2 T = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [hp]
  dsimp only
  rw [hf]
  dsimp only
  rw [ha, hl, hi, show Nat.blt (p.offsetBytes.toNat + k) (Nat.pow 2 64) = true from
    Nat.ble_eq_true_of_le (show p.offsetBytes.toNat + k + 1 ≤ 18446744073709551616 by omega)]
  show (match loadPlaceLeafAtV2 m (.rawPtr .shared (.array T 19))
      [.deref, .constantIndex k (k + 1) false] T ⟨b, p.offsetBytes.toNat + k⟩ with
    | .error k => Except.error k
    | .ok v => Except.ok (T, v, l, m)) = _
  rw [e3]

/-! Computing a value. -/

private theorem prim {o : Operand} {ty : MirTy} {v : Val} (h : Gives L l m o ty v l1)
    (hp : isPrimitiveReadableTy ty = true) : evalPrimitiveOperandV2 L l m o = .ok (v, l1, m) := by
  unfold evalPrimitiveOperandV2
  rw [h.eq]
  dsimp only
  rw [hp]
  rfl

private structure Rv (C : Body) (l : List LocalSlot) (m : MemoryState) (ty : MirTy) (rv : Rvalue)
    (v : Val) (l1 : List LocalSlot) : Prop where
  eq : evalRvalueV2 C.locals l m ty rv C.vtables = .ok (v, l1, m)
  ok : checkValV2 v ty = true

private structure Fits (v : Val) (ty : MirTy) : Prop where
  ok : checkValV2 v ty = true
private theorem fits8 {n : Nat} : Fits (u8 n) T := ⟨ok8 n⟩
private theorem fits64 {n : Nat} : Fits (us n) Z := ⟨ok64 n⟩
private theorem fits_cells {f : Nat → Nat} {n : Nat} : Fits (.array (cells f 0 n)) (.array T n) :=
  ⟨cells_ok f n⟩
private theorem fits_unit : Fits .unit .unit := ⟨rfl⟩

private theorem rv_use {o : Operand} {ty : MirTy} {v : Val}
    (h : Gives C.locals l m o ty v l1 := by
      first
      | exact op_copy
      | exact op_move
      | exact op_us
      | exact op_u8
      | exact op_unit
      | exact op_text (by assumption)
      | exact op_code (by assumption))
    (hk : Fits v ty := by
      first
      | exact fits64
      | exact fits8
      | exact fits_unit
      | exact fits_cells) :
    Rv C l m ty (.use o) v l1 := by
  refine ⟨?_, hk.ok⟩
  unfold evalRvalueV2
  dsimp only
  rw [h.eq]
  dsimp only
  rw [mirTy_beq_refl]
  rfl

private theorem rv_bin {op : BinOp} {a c : Operand} {ta tc ty : MirTy} {va vc v : Val}
    (ha : Gives C.locals l m a ta va l1) (pa : isPrimitiveReadableTy ta = true)
    (hc : Gives C.locals l1 m c tc vc l2) (pc : isPrimitiveReadableTy tc = true)
    (hr : evalBinOp op va vc = .ok v) (hk : checkValV2 v ty = true)
    (hop : evalRvalueV2 C.locals l m ty (.binaryOp op a c) C.vtables =
      evalBinaryOpNonOffsetV2 C.locals l m ty op a c) :
    Rv C l m ty (.binaryOp op a c) v l2 := by
  refine ⟨hop.trans ?_, hk⟩
  unfold evalBinaryOpNonOffsetV2
  rw [prim ha pa]
  dsimp only
  rw [prim hc pc]
  dsimp only
  rw [hr]

private theorem rv_lt {a c : Operand} {x y : Nat}
    (ha : Gives C.locals l m a Z (us x) l1 := by first | exact op_copy | exact op_move | exact op_us)
    (hc : Gives C.locals l1 m c Z (us y) l2 := by
      first
      | exact op_copy
      | exact op_move
      | exact op_us) :
    Rv C l m .bool (.binaryOp .lt a c)
      (.bool (decide (x % 18446744073709551616 < y % 18446744073709551616))) l2 :=
  rv_bin ha rfl hc rfl (lt_us x y) rfl rfl

private theorem rv_gt {a c : Operand} {x y : Nat}
    (ha : Gives C.locals l m a Z (us x) l1 := by first | exact op_copy | exact op_move | exact op_us)
    (hc : Gives C.locals l1 m c Z (us y) l2 := by
      first
      | exact op_copy
      | exact op_move
      | exact op_us) :
    Rv C l m .bool (.binaryOp .gt a c)
      (.bool (decide (y % 18446744073709551616 < x % 18446744073709551616))) l2 :=
  rv_bin ha rfl hc rfl (gt_us x y) rfl rfl

private theorem rv_add {a c : Operand} {x y : Nat}
    (ha : Gives C.locals l m a Z (us x) l1 := by first | exact op_copy | exact op_move | exact op_us)
    (hc : Gives C.locals l1 m c Z (us y) l2 := by
      first
      | exact op_copy
      | exact op_move
      | exact op_us) :
    Rv C l m Z (.binaryOp .add a c) (us (x + y)) l2 :=
  rv_bin ha rfl hc rfl (add_us x y) (ok64 _) rfl

private theorem rv_shl {a c : Operand} {x : Nat}
    (ha : Gives C.locals l m a T (u8 x) l1 := by exact op_move)
    (hc : Gives C.locals l1 m c (.int .i32 true) four l2 := by exact op_four) :
    Rv C l m T (.binaryOp .shl a c) (u8 (x * 16)) l2 :=
  rv_bin ha rfl hc rfl (shl_u8 x) (ok8 _) rfl

private theorem rv_shr {a c : Operand} {x : Nat}
    (ha : Gives C.locals l m a T (u8 x) l1 := by exact op_move)
    (hc : Gives C.locals l1 m c (.int .i32 true) four l2 := by exact op_four) :
    Rv C l m T (.binaryOp .shr a c) (u8 (x % 256 / 16)) l2 :=
  rv_bin ha rfl hc rfl (shr_u8 x) (ok8 _) rfl

private theorem rv_and {a c : Operand} {x : Nat}
    (ha : Gives C.locals l m a T (u8 x) l1 := by exact op_move)
    (hc : Gives C.locals l1 m c T (u8 15) l2 := by exact op_u8) :
    Rv C l m T (.binaryOp .bitAnd a c) (u8 (x % 16)) l2 :=
  rv_bin ha rfl hc rfl (and_u8 x) (ok8 _) rfl

private theorem rv_or {a c : Operand} {x y : Nat}
    (ha : Gives C.locals l m a T (u8 x) l1 := by
      first
      | exact op_move
      | exact op_u8
      | exact op_item)
    (hc : Gives C.locals l1 m c T (u8 y) l2 := by exact op_move) :
    Rv C l m T (.binaryOp .bitOr a c) (u8 ((x % 256) ||| (y % 256))) l2 :=
  rv_bin ha rfl hc rfl (or_u8 x y) (ok8 _) rfl

private theorem rv_xor {a c : Operand} {x y : Nat}
    (ha : Gives C.locals l m a T (u8 x) l1 := by exact op_copy)
    (hc : Gives C.locals l1 m c T (u8 y) l2 := by exact op_u8) :
    Rv C l m T (.binaryOp .bitXor a c) (u8 ((x % 256) ^^^ (y % 256))) l2 :=
  rv_bin ha rfl hc rfl (xor_u8 x y) (ok8 _) rfl

private theorem rv_cast {o : Operand} {s ty : MirTy} {v v' : Val} (h : Gives C.locals l m o s v l1)
    (hi : isIntLikeTy s = true) (hr : evalIntToIntCast v ty = .ok v') (hk : checkValV2 v' ty = true) :
    Rv C l m ty (.cast .intToInt o ty) v' l1 := by
  refine ⟨?_, hk⟩
  unfold evalRvalueV2
  dsimp only
  rw [h.eq]
  dsimp only
  rw [hi, mirTy_beq_refl, pass2, hr]

private theorem rv_u8 {o : Operand} {x : Nat}
    (h : Gives C.locals l m o Z (us x) l1 := by exact op_move) :
    Rv C l m T (.cast .intToInt o T) (u8 x) l1 := rv_cast h rfl (to_u8 x) (ok8 _)

private theorem rv_us {o : Operand} {x : Nat}
    (h : Gives C.locals l m o T (u8 x) l1 := by exact op_move) :
    Rv C l m Z (.cast .intToInt o Z) (us (x % 256)) l1 := rv_cast h rfl (to_us x) (ok64 _)

/-- `text.len()` in a bounds check -/
private theorem rv_len {o : Operand} {p : PtrVal} {len : UInt64}
    (hv : refValidInMem m .shared (.slice T) (.slicePtr p len) = .ok ())
    (h : Gives C.locals l m o (.ref .shared (.slice T)) (.slicePtr p len) l1 := by exact op_copy) :
    Rv C l m Z (.unaryOp .ptrMetadata o) (us len.toNat) l1 := by
  refine ⟨?_, ok64 _⟩
  unfold evalRvalueV2
  dsimp only
  rw [h.eq]
  dsimp only
  rw [mirTy_beq_refl, pass1, hv]
  dsimp only
  rw [t64]
  rfl

/-- `&*text` -/
private theorem rv_ref {x : Nat} {p : PtrVal} {len : UInt64}
    (hv : refValidInMem m .shared (.slice T) (.slicePtr p len) = .ok ())
    (h1 : MirSemantics.getElem? C.locals x = some (.ref .shared (.slice T)) := by rfl)
    (h2 : MirSemantics.getElem? l x = some (.immediate (some (.slicePtr p len))) := by rfl)
    (hw : checkValV2 (.slicePtr p len) (.ref .shared (.slice T)) = true := by rfl) :
    Rv C l m (.ref .shared (.slice T)) (.ref .shared ⟨x, [.deref]⟩) (.slicePtr p len) l :=
  ⟨evalRvalueV2_ref_deref_ok h1 h2 rfl hv, hw⟩

/-- `[0u8; n]` -/
private theorem rv_zeros {n : Nat} (h : List.replicate n (u8 0) = cells (fun _ => 0) 0 n := by rfl) :
    Rv C l m (.array T n) (.repeat_ (.constant ⟨T, .scalar (BitVec.ofNat 128 0)⟩) T n)
      (.array (cells (fun _ => 0) 0 n)) l := by
  refine ⟨?_, cells_ok _ _⟩
  unfold evalRvalueV2
  dsimp only
  rw [mirTy_beq_refl, Nat.beq_refl, pass2,
    show evalOperandToSlotV2 C.locals l m (.constant ⟨T, .scalar (BitVec.ofNat 128 0)⟩) = _ from
      (op_u8 (k := 0)).eq]
  dsimp only
  rw [mirTy_beq_refl, pass1, ok8, pass1, h]

/-! Assignments. -/

/-- `x = ..` -/
private theorem put (hC : MirSemantics.getElem? P.bodies d = some C) {x : Nat} {rv : Rvalue}
    {ty : MirTy} {v : Val} (rest : Go P d cm m post b (i + 1) l2)
    (h : stmtAt C b i = some (.assign ⟨x, []⟩ rv) := by rfl)
    (h1 : MirSemantics.getElem? C.locals x = some ty := by rfl)
    (hv : Rv C l m ty rv v l1 := by
      first
      | exact rv_use
      | exact rv_lt
      | exact rv_gt
      | exact rv_add
      | exact rv_shr
      | exact rv_shl
      | exact rv_and
      | exact rv_or
      | exact rv_xor
      | exact rv_u8
      | exact rv_us
      | exact rv_len (by assumption)
      | exact rv_ref (by assumption)
      | exact rv_zeros)
    (hp : plain l1 x = true := by rfl)
    (hs : setElem? l1 x (.immediate (some v)) = some l2 := by rfl)
    (hz : checkAssignCopyHazardV2 C.locals l m (.local x) ty rv = .ok () := by rfl) :
    Go P d cm m post b i l := by
  have hw : writePlaceDestV2 l1 m (.local x) ty v = .ok (l2, m) := by
    unfold plain at hp
    unfold writePlaceDestV2
    rw [hv.ok, pass1]
    dsimp only
    cases hg : MirSemantics.getElem? l1 x with
    | none => rw [hg] at hp; cases hp
    | some s =>
      rw [hg] at hp
      cases s with
      | immediate w => dsimp only; rw [hs]
      | _ => cases hp
  have ht : placeStaticTyV2 C.locals ⟨x, []⟩ = some ty := by
    unfold placeStaticTyV2; dsimp only; rw [h1]
  exact one hC rest h (evalStatementV2_assign_local ht hv.eq hw hz)

/-- `out[k] = ..` -/
private theorem put_at (hC : MirSemantics.getElem? P.bodies d = some C) {x y n k w : Nat}
    {f : Nat → Nat} {rv : Rvalue} (rest : Go P d cm m post b (i + 1) l2)
    (h : stmtAt C b i = some (.assign ⟨x, [.index y]⟩ rv) := by rfl)
    (h2 : MirSemantics.getElem? l x = some (.immediate (some (.array (cells f 0 n)))) := by rfl)
    (h1 : MirSemantics.getElem? C.locals x = some (.array T n) := by rfl)
    (h4 : MirSemantics.getElem? l y = some (.immediate (some (us k))) := by rfl)
    (h3 : MirSemantics.getElem? C.locals y = some Z := by rfl)
    (hv : Rv C l m T rv (u8 w) l1 := by
      first
      | exact rv_or
      | exact rv_shl
      | exact rv_use)
    (h5 : MirSemantics.getElem? l1 x = some (.immediate (some (.array (cells f 0 n)))) := by rfl)
    (hs : setElem? l1 x (.immediate (some (.array (cells (upd f k w) 0 n)))) = some l2 := by rfl)
    (hk : k < n ∧ n < 100 := by omega)
    (hz : checkAssignCopyHazardV2 C.locals l m
      (.localProj x (.array T n) [.constantIndex k (k + 1) false]) T rv = .ok () := by rfl) :
    Go P d cm m post b i l := by
  have ht : placeStaticTyV2 C.locals ⟨x, [.index y]⟩ = some T := by
    unfold placeStaticTyV2
    dsimp only
    rw [h1]
    show placeProjectedTyV2 C.locals ⟨x, [.index y]⟩ = _
    unfold placeProjectedTyV2
    dsimp only
    rw [h1]
    rfl
  have hq : validatePlaceProjV2 (.array T n) [.constantIndex k (k + 1) false] = .ok T := by
    show (match constantIndexOffset n k (k + 1) false with
      | .error k => Except.error k
      | .ok _ => Except.ok T) = _
    rw [index_in hk.1]
  have hr : resolvePlaceDestV2 C.locals l m ⟨x, [.index y]⟩ T =
      .ok (.localProj x (.array T n) [.constantIndex k (k + 1) false]) := by
    unfold resolvePlaceDestV2
    dsimp only
    rw [index_ok h3 h4 (by omega)]
    dsimp only
    rw [h1, h2]
    dsimp only
    rw [hq]
    rfl
  have hu : updateValAtProjV2 (.array T n) (.array (cells f 0 n)) [.constantIndex k (k + 1) false]
      (u8 w) = .ok (.array (cells (upd f k w) 0 n)) := by
    show (if !Nat.beq (cells f 0 n).length n then Except.error FaultKind.unsupported else
      match constantIndexOffset n k (k + 1) false with
      | .error k => Except.error k
      | .ok idx =>
        match MirSemantics.getElem? (cells f 0 n) idx with
        | none => Except.error FaultKind.undefined
        | some old =>
          match (if checkValV2 (u8 w) T then Except.ok (u8 w) else Except.error FaultKind.unsupported) with
          | .error k => Except.error k
          | .ok e =>
            match setElem? (cells f 0 n) idx e with
            | some vs => Except.ok (Val.array vs)
            | none => Except.error FaultKind.unsupported) = _
    rw [cells_len, Nat.beq_refl, pass1, index_in hk.1]
    dsimp only
    rw [cells_get f n 0 k hk.1]
    dsimp only
    rw [ok8, ite_bool_true rfl]
    dsimp only
    rw [cells_set f w n 0 k hk.1, Nat.zero_add]
  have hw : writePlaceDestV2 l1 m (.localProj x (.array T n) [.constantIndex k (k + 1) false]) T (u8 w) =
      .ok (l2, m) := by
    unfold writePlaceDestV2
    rw [ok8, pass1]
    dsimp only
    rw [h5]
    dsimp only
    rw [hu]
    dsimp only
    rw [hs]
  refine one hC rest h ?_
  unfold evalStatementV2
  dsimp only
  rw [ht]
  dsimp only
  rw [hr]
  dsimp only
  rw [hv.eq]
  dsimp only
  rw [hw]
  dsimp only
  rw [hz]

/-! Jumps. -/

private theorem jump (hC : MirSemantics.getElem? P.bodies d = some C) {t : TerminatorKind} {b' : Nat}
    (rest : Go P d cm m post b' 0 l2) (h : termAt C b i = some t)
    (hn : isCallTerminatorV2 t = false)
    (he : ∀ bb : BasicBlock, bb.terminator = t → evalTerminatorV2 C bb (frameV2 d b i l) m cm
      P.panicStrategy P.hasLocalPanicHandler P.overflowChecks =
        .step (stateV2 (frameV2 d b' 0 l2) cm m)) :
    Go P d cm m post b i l := by
  obtain ⟨bb, hb, hs, hl, ht, _⟩ := term_inv h
  exact runsV2_step ((evalStepV2_term hC hb hs hl (by rw [ht]; exact hn)).trans (he bb ht)) rest

private theorem goto_ (hC : MirSemantics.getElem? P.bodies d = some C) {b' : Nat}
    (rest : Go P d cm m post b' 0 l) (h : termAt C b i = some (.goto b') := by rfl) :
    Go P d cm m post b i l :=
  jump hC rest h rfl fun _ ht => evalTerminatorV2_goto ht

/-- A bounds check that holds. -/
private theorem check (hC : MirSemantics.getElem? P.bodies d = some C) {b' : Nat} {o : Operand}
    {msg : AssertKind} {u : UnwindAction} {c : Bool} (rest : Go P d cm m post b' 0 l1)
    (h : termAt C b i = some (.assert o true msg b' u) := by rfl)
    (ho : Gives C.locals l m o .bool (.bool c) l1 := by exact op_move)
    (hc : c = true := by exact decide_eq_true (by omega)) : Go P d cm m post b i l := by
  refine jump hC rest h rfl fun bb ht => ?_
  unfold evalTerminatorV2
  rw [ht]
  dsimp only
  rw [prim ho rfl]
  dsimp only
  rw [hc]
  rfl

/-- `if` and `while`: the condition decides where to go. -/
private theorem fork (hC : MirSemantics.getElem? P.bodies d = some C) {b0 b1 : Nat} {o : Operand}
    {c : Bool} (yes : c = true → Go P d cm m post b1 0 l1) (no : c = false → Go P d cm m post b0 0 l1)
    (h : termAt C b i = some (.switchInt o ⟨[(BitVec.ofNat 128 0, b0)], b1⟩) := by rfl)
    (ho : Gives C.locals l m o .bool (.bool c) l1 := by exact op_move) : Go P d cm m post b i l := by
  have e : ∀ bb : BasicBlock, bb.terminator = .switchInt o ⟨[(BitVec.ofNat 128 0, b0)], b1⟩ →
      evalTerminatorV2 C bb (frameV2 d b i l) m cm
        P.panicStrategy P.hasLocalPanicHandler P.overflowChecks =
        .step (stateV2 (frameV2 d (if c then b1 else b0) 0 l1) cm m) := by
    intro bb ht
    unfold evalTerminatorV2
    rw [ht]
    dsimp only
    rw [prim ho rfl]
    cases c <;> rfl
  cases c with
  | true => exact jump hC (yes rfl) h rfl e
  | false => exact jump hC (no rfl) h rfl e

/-- `text.len()` -/
private theorem len_ (hC : MirSemantics.getElem? P.bodies d = some C) {x y b' : Nat}
    {u : UnwindAction} {p : PtrVal} {len : UInt64}
    (hv : refValidInMem m .shared (.slice T) (.slicePtr p len) = .ok ())
    (rest : Go P d cm m post b' 0 l2)
    (h : termAt C b i = some (.coreCall .sliceLen [.move ⟨x, []⟩] ⟨y, []⟩ (some b') u) := by rfl)
    (ho : Gives C.locals l m (.move ⟨x, []⟩) (.ref .shared (.slice T)) (.slicePtr p len) l1 := by
      exact op_move)
    (hy : MirSemantics.getElem? C.locals y = some Z := by rfl)
    (hp : plain l1 y = true := by rfl)
    (hs : setElem? l1 y (.immediate (some (us len.toNat))) = some l2 := by rfl) :
    Go P d cm m post b i l := by
  obtain ⟨bb, hb, hn, hl, ht, _⟩ := term_inv h
  have ha : evalArgOperandsV2 C.locals l m [.move ⟨x, []⟩] =
      .ok ([(.ref .shared (.slice T), .slicePtr p len)], l1, m) := by
    unfold evalArgOperandsV2
    rw [ho.eq]
    rfl
  have hr : execCoreCallOp m .sliceLen [(.ref .shared (.slice T), .slicePtr p len)] Z =
      .ok (us len.toNat) := by
    show (match refValidInMem m .shared (.slice T) (.slicePtr p len) with
      | .error k => Except.error k
      | .ok () => Except.ok (Val.scalar ⟨.isize, false,
          truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)) = _
    rw [hv]
    dsimp only
    rw [t64]
    rfl
  have hc : execCoreCallOpWithMemOutcome m .sliceLen [(.ref .shared (.slice T), .slicePtr p len)] Z =
      .ok (us len.toNat) m := by
    show (match execCoreCallOp m .sliceLen [(.ref .shared (.slice T), .slicePtr p len)] Z with
      | .ok v => CoreCallOutcome.ok v m
      | .error k => CoreCallOutcome.fault k) = _
    rw [hr]
  have hw : writePlaceV2 C.locals l1 m ⟨y, []⟩ Z (us len.toNat) = .ok (l2, m) := by
    show writePlaceDestV2 l1 m (.local y) Z (us len.toNat) = _
    unfold plain at hp
    unfold writePlaceDestV2
    rw [ok64, pass1]
    dsimp only
    cases hg : MirSemantics.getElem? l1 y with
    | none => rw [hg] at hp; cases hp
    | some s =>
      rw [hg] at hp
      cases s with
      | immediate w => dsimp only; rw [hs]
      | _ => cases hp
  exact runsV2_step (evalStepV2_coreCall_ok (callers := []) hC hb hn hl ht rfl hy ha hc hw) rest

/-- `return` -/
private theorem ret {ty : MirTy} {v : Val} (hC : MirSemantics.getElem? P.bodies d = some C)
    (hcm : validCallerMemory cm = true) (hp : post (.returned ⟨v, cm⟩))
    (h : termAt C b i = some .return_ := by rfl)
    (h1 : MirSemantics.getElem? C.locals 0 = some ty := by rfl)
    (h2 : MirSemantics.getElem? l 0 = some (.immediate (some v)) := by rfl)
    (h3 : refsStayInCallerMem cm ty v = true := by rfl)
    (h4 : refsValidInMem (entryMemoryWithCaller cm) ty v = true := by rfl)
    (h5 : spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm) ty v) = true := by rfl)
    (h6 : tyHasRawPtrV2 ty = false := by rfl) (h7 : tyHasDynV2 ty = false := by rfl) :
    Go P d cm (entryMemoryWithCaller cm) post b i l := by
  obtain ⟨bb, hb, hn, hl, ht, hcl⟩ := term_inv h
  exact runsV2_done
    (evalStepV2_return_entry_ok hcm hC hb hn hl ht hcl h1 h2 h3 h4 h5 h6 h7) hp

end Steps

/-! Part 5: the promise about the bytes, without any program. -/

/-- `ROOM`, read from the compiled `read`: the size of its `text` array. -/
private noncomputable def room : Nat :=
  match MirSemantics.getElem? Captured.body_1.locals 2 with
  | some (.array _ n) => n
  | _ => 0

/-- The bytes `f` hold the length `n` and the first `i` letters of `t`. -/
private structure Has (f : Nat → Nat) (n : Nat) (t : Nat → Nat) (i : Nat) : Prop where
  size : f 0 % 16 * 16 + f 1 % 256 / 16 = n
  next : f (i + 1) % 16 = 0
  letter : ∀ j, j < i → f (j + 1) % 16 = t j % 256 / 16 ∧ f (j + 2) % 256 / 16 = t j % 16

private theorem Has.start {n : Nat} {t : Nat → Nat} (hn : n ≤ 17) :
    Has (upd (upd (fun _ => 0) 0 (64 % 256 ||| n % 256 / 16 % 256)) 1 (n * 16)) n t 0 := by
  have e := or_halves (x := 64 % 256) (y := n % 256 / 16 % 256) (by omega) (by omega)
  refine ⟨?_, ?_, fun j hj => by omega⟩
  · rw [upd_same, upd_ne (by omega), upd_same, e]; omega
  · rw [show 0 + 1 = 1 from rfl, upd_same]; omega

private theorem Has.grow {f F : Nat → Nat} {n i : Nat} {t : Nat → Nat} (h : Has f n t i)
    (a0 : ∀ k, k ≤ i → F k = f k) (a1 : F (i + 1) = f (i + 1) % 256 + t i % 256 / 16 % 256)
    (a2 : F (i + 2) = t i * 16) : Has F n t (i + 1) := by
  have hx := h.next
  have hs := h.size
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · have h0 := a0 0 (by omega)
    by_cases hi : i = 0
    · have e1 : F 1 = F (i + 1) := congrArg F (by omega)
      have e2 : f 1 = f (i + 1) := congrArg f (by omega)
      omega
    · have h1 := a0 1 (by omega)
      omega
  · show F (i + 2) % 16 = 0
    omega
  · by_cases h1 : j = i
    · subst h1; omega
    · have hl := h.letter j (by omega)
      have e0 := a0 (j + 1) (by omega)
      by_cases h2 : j + 1 = i
      · have e1 : F (j + 2) = F (i + 1) := congrArg F (by omega)
        have e2 : f (j + 2) = f (i + 1) := congrArg f (by omega)
        omega
      · have e1 := a0 (j + 2) (by omega)
        omega

private theorem Has.step {f : Nat → Nat} {n i : Nat} {t : Nat → Nat} (h : Has f n t i) :
    Has (upd (upd f (i + 1) (f (i + 1) % 256 ||| t i % 256 / 16 % 256)) (i + 2) (t i * 16))
      n t (i + 1) := by
  have hx := h.next
  refine h.grow (fun k hk => ?_) ?_ (upd_same _ _ _)
  · rw [upd_ne (by omega), upd_ne (by omega)]
  · rw [upd_ne (by omega), upd_same, or_halves (by omega) (by omega)]

private theorem Has.pad {f : Nat → Nat} {n k v : Nat} {t : Nat → Nat} (h : Has f n t n)
    (hk : n + 2 ≤ k) : Has (upd f k v) n t n := by
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [upd_ne (by omega), upd_ne (by omega)]; exact h.size
  · rw [upd_ne (by omega)]; exact h.next
  · rw [upd_ne (by omega), upd_ne (by omega)]; exact h.letter j hj

/-- What `read` works out from the bytes `c`: the length, and letter number `j`. -/
private def lenOf (c : Nat → Nat) : Nat :=
  (c 0 % 16 * 16 % 256 ||| c 1 % 256 / 16 % 256) % 256
private def letterOf (c : Nat → Nat) (j : Nat) : Nat :=
  c (j + 1) * 16 % 256 ||| c (j + 2) % 256 / 16 % 256

private theorem Has.len_eq {f : Nat → Nat} {n : Nat} {t : Nat → Nat} (h : Has f n t n) (hn : n ≤ 17) :
    lenOf f = n := by
  have hs := h.size
  unfold lenOf
  rw [or_halves (by omega) (by omega)]; omega

private theorem Has.letter_eq {f : Nat → Nat} {n j : Nat} {t : Nat → Nat} (h : Has f n t n) (hj : j < n)
    (ht : t j < 256) : letterOf f j = t j := by
  have hs := h.letter j hj
  unfold letterOf
  rw [or_halves (by omega) (by omega)]; omega

/-! Part 6: walking through `write`. `x`: this variable is dead. `no`: it has no value yet. -/

private abbrev x : LocalSlot := .dead
private abbrev no : LocalSlot := .immediate none
private abbrev yes : LocalSlot := .immediate (some .unit)
private abbrev is (v : Val) : LocalSlot := .immediate (some v)
private abbrev arr (f : Nat → Nat) (n : Nat) : LocalSlot := is (.array (cells f 0 n))

private abbrev W0 (p : PtrVal) (len : UInt64) : List LocalSlot :=
  [no, is (.slicePtr p len), x, x, x, x, x, x, x, x, x, x, no, x, x, x, no, x, x, yes, x, x, x,
   x, x, x, no, no, x, x, no, x, x, no, no, x, x, no, no, x, no, x, x, x, x, x, x, x, x, no, no,
   x, no]

private abbrev W5 (p : PtrVal) (len : UInt64) (n : Nat) : List LocalSlot :=
  [no, is (.slicePtr p len), is (us n), no, x, x, x, x, x, x, x, x, no, x, x, x, no, x, x, yes,
   x, x, x, x, x, x, no, no, x, x, no, x, x, no, no, x, x, no, no, x, no, x, x, x, x, x, x, x, x,
   no, no, x, no]

/-- Before a lap of the letter loop. -/
private abbrev W8 (p : PtrVal) (len : UInt64) (n i : Nat) (f : Nat → Nat) (b c : Option Val) :
    List LocalSlot :=
  [no, is (.slicePtr p len), is (us n), x, x, x, x, arr f 19, x, x, x, x, no, x, x, x, no,
   is (us i), yes, yes, x, x, x, x, x, x, .immediate b, no, x, x, no, x, x, .immediate c, no, x,
   x, no, no, x, no, x, x, x, x, x, x, x, x, no, no, x, no]

/-- Before a lap of the filling loop. -/
private abbrev W15 (p : PtrVal) (len : UInt64) (n i k v : Nat) (f : Nat → Nat) (b c : Option Val) :
    List LocalSlot :=
  [no, is (.slicePtr p len), is (us n), x, x, x, x, arr f 19, x, x, x, x, no, x, x, x, no,
   is (us i), x, yes, x, x, x, x, x, x, .immediate b, no, x, x, no, x, x, .immediate c, no, x, x,
   no, no, x, no, is (u8 v), is (us k), x, yes, x, x, x, x, no, no, x, no]

private noncomputable abbrev Q0 : Program := entryProgForBody Captured.program 0
private theorem c0 : MirSemantics.getElem? Q0.bodies 0 = some Captured.body_0 := rfl

section Write

variable {cm : CallerMemory} {post : TerminalOut → Prop} {len : UInt64} {n : Nat} {t : Nat → Nat}

private theorem fill_loop {p : PtrVal} {i : Nat} (hcm : validCallerMemory cm = true)
    (done : ∀ f, Has f n t n → post (.returned ⟨.array (cells f 0 19), cm⟩)) :
    ∀ (laps k v : Nat) (f : Nat → Nat) (b c : Option Val),
      k + laps = 19 → n + 2 ≤ k → Has f n t n →
      Go Q0 0 cm (entryMemoryWithCaller cm) post 15 0 (W15 p len n i k v f b c) := by
  intro laps
  induction laps with
  | zero =>
    intro k v f b c hk hn h
    refine live c0 ?_
    refine live c0 ?_
    refine put c0 ?_
    refine put c0 ?_
    refine fork c0 (fun hy => ?_) (fun _ => ?_)
    · have := of_decide_eq_true hy; omega
    · refine dead c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine put c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      exact ret c0 hcm (done f h)
  | succ laps ih =>
    intro k v f b c hk hn h
    refine live c0 ?_
    refine live c0 ?_
    refine put c0 ?_
    refine put c0 ?_
    refine fork c0 (fun _ => ?_) (fun hy => ?_)
    · refine dead c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine check c0 ?_
      refine put_at c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine dead c0 ?_
      refine goto_ c0 ?_
      exact ih (k + 1) _ _ _ _ (by omega) (by omega) (h.pad hn)
    · have := of_decide_eq_false hy; omega

private theorem letter_loop {p : PtrVal} (hcm : validCallerMemory cm = true)
    (hv : refValidInMem (entryMemoryWithCaller cm) .shared (.slice T) (.slicePtr p len) = .ok ())
    (H : Holds (entryMemoryWithCaller cm) p len.toNat t) (h17 : n ≤ 17) (hlen : n ≤ len.toNat)
    (done : ∀ f, Has f n t n → post (.returned ⟨.array (cells f 0 19), cm⟩)) :
    ∀ (laps i : Nat) (f : Nat → Nat) (b c : Option Val),
      i + laps = n → Has f n t i →
      Go Q0 0 cm (entryMemoryWithCaller cm) post 8 0 (W8 p len n i f b c) := by
  have hbig : len.toNat < 18446744073709551616 := len.toNat_lt
  intro laps
  induction laps with
  | zero =>
    intro i f b c hi h
    refine live c0 ?_
    refine live c0 ?_
    refine put c0 ?_
    refine live c0 ?_
    refine put c0 ?_
    refine put c0 ?_
    refine fork c0 (fun hy => ?_) (fun _ => ?_)
    · have := of_decide_eq_true hy; omega
    · refine dead c0 ?_
      refine dead c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine live c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine dead c0 ?_
      refine live c0 ?_
      refine goto_ c0 ?_
      have h' : Has f n t n := by rw [show i = n by omega] at h; exact h
      exact fill_loop hcm done (17 - n) (n + 2) _ _ _ _ (by omega) (by omega) h'
  | succ laps ih =>
    intro i f b c hi h
    refine live c0 ?_
    refine live c0 ?_
    refine put c0 ?_
    refine live c0 ?_
    refine put c0 ?_
    refine put c0 ?_
    refine fork c0 (fun _ => ?_) (fun hy => ?_)
    · refine dead c0 ?_
      refine dead c0 ?_
      refine live c0 ?_
      refine live c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine check c0 ?_
      -- block 10: the first half of the letter
      refine put c0 ?_
      refine put c0 ?_
      refine dead c0 ?_
      refine live c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine dead c0 ?_
      refine put c0 ?_
      refine check c0 ?_
      -- block 11
      refine put_at c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine live c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine check c0 ?_
      -- block 12: the second half
      refine put c0 ?_
      refine live c0 ?_
      refine live c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine dead c0 ?_
      refine put c0 ?_
      refine check c0 ?_
      -- block 13
      refine put_at c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine dead c0 ?_
      refine put c0 ?_
      refine put c0 ?_
      refine dead c0 ?_
      refine goto_ c0 ?_
      exact ih (i + 1) _ _ _ (by omega) h.step
    · have := of_decide_eq_false hy; omega

private theorem write_from_5 {p : PtrVal} (hcm : validCallerMemory cm = true)
    (hv : refValidInMem (entryMemoryWithCaller cm) .shared (.slice T) (.slicePtr p len) = .ok ())
    (H : Holds (entryMemoryWithCaller cm) p len.toNat t) (h17 : n ≤ 17) (hlen : n ≤ len.toNat)
    (done : ∀ f, Has f n t n → post (.returned ⟨.array (cells f 0 19), cm⟩)) :
    Go Q0 0 cm (entryMemoryWithCaller cm) post 5 0 (W5 p len n) := by
  refine dead c0 ?_
  refine live c0 ?_
  refine put c0 ?_
  refine live c0 ?_
  refine live c0 ?_
  refine live c0 ?_
  refine put c0 ?_
  refine put c0 ?_
  refine dead c0 ?_
  refine put c0 ?_
  refine dead c0 ?_
  refine live c0 ?_
  refine put c0 ?_
  refine put c0 ?_
  refine check c0 ?_
  -- block 6
  refine put_at c0 ?_
  refine dead c0 ?_
  refine dead c0 ?_
  refine live c0 ?_
  refine live c0 ?_
  refine put c0 ?_
  refine put c0 ?_
  refine dead c0 ?_
  refine live c0 ?_
  refine put c0 ?_
  refine put c0 ?_
  refine check c0 ?_
  -- block 7
  refine put_at c0 ?_
  refine dead c0 ?_
  refine dead c0 ?_
  refine live c0 ?_
  refine put c0 ?_
  refine live c0 ?_
  refine goto_ c0 ?_
  exact letter_loop hcm hv H h17 hlen done n 0 _ _ _ (by omega) (Has.start h17)

/-- `write` always returns 19 bytes that hold the first `n` letters, where `n` is the length of the
text, or `ROOM` when the text is longer. -/
private theorem write_walk {a : Option AllocId} {o : UInt64} (hcm : validCallerMemory cm = true)
    (hv : refValidInMem (entryMemoryWithCaller cm) .shared (.slice T) (.slicePtr ⟨a, o, .isize⟩ len) =
      .ok ())
    (H : Holds (entryMemoryWithCaller cm) ⟨a, o, .isize⟩ len.toNat t)
    (done : ∀ f n, n ≤ 17 → n ≤ len.toNat → (n = len.toNat ∨ n = room) → Has f n t n →
      post (.returned ⟨.array (cells f 0 19), cm⟩)) :
    Go Q0 0 cm (entryMemoryWithCaller cm) post 0 0 (W0 ⟨a, o, .isize⟩ len) := by
  have hbig : len.toNat < 18446744073709551616 := len.toNat_lt
  refine live c0 ?_
  refine live c0 ?_
  refine live c0 ?_
  refine live c0 ?_
  refine put c0 ?_
  refine len_ c0 hv ?_
  refine dead c0 ?_
  refine put c0 ?_
  refine fork c0 (fun hy => ?_) (fun hy => ?_)
  · have hy := of_decide_eq_true hy
    refine dead c0 ?_
    refine live c0 ?_
    refine put c0 ?_
    refine len_ c0 hv ?_
    refine dead c0 ?_
    refine goto_ c0 ?_
    refine write_from_5 hcm hv H ?_ ?_ fun f h => done f _ ?_ ?_ (.inl ?_) h <;> first | omega | rfl
  · have hy := of_decide_eq_false hy
    refine dead c0 ?_
    refine put c0 ?_
    refine goto_ c0 ?_
    refine write_from_5 hcm hv H ?_ ?_ fun f h => done f _ ?_ ?_ (.inr ?_) h <;> first | omega | rfl

end Write

/-! Part 7: walking through `read`. -/

private abbrev R0 (p : PtrVal) : List LocalSlot :=
  [no, is (.ptr p), x, x, x, x, x, x, x, no, x, x, x, no, x, x, x, x, x, yes, x, x, x, x, x, x,
   x, no, x, x, x, x, no, x, no, no, x, no, x, x]

private noncomputable abbrev R5 (p : PtrVal) (n : Nat) : List LocalSlot :=
  [no, is (.ptr p), arr (fun _ => 0) room, is (us n), x, x, x, x, x, no, x, x, x, no, is .unit,
   no, x, x, x, yes, x, x, x, x, x, x, x, no, x, x, x, x, no, x, no, no, x, no, x, x]

/-- Before a lap of the loop in `read`. -/
private noncomputable abbrev R6 (p : PtrVal) (n i : Nat) (g : Nat → Nat) : List LocalSlot :=
  [no, is (.ptr p), arr g room, is (us n), x, x, x, x, x, no, x, x, x, no, x, x, x, is (us i),
   yes, yes, x, x, x, x, x, x, x, no, x, x, x, x, no, x, no, no, x, no, x, x]

private noncomputable abbrev Q1 : Program := entryProgForBody Captured.program 1
private theorem c1 : MirSemantics.getElem? Q1.bodies 1 = some Captured.body_1 := rfl
private theorem room_small : room < 100 ∧ room ≤ 17 := by decide

private theorem args_cons {L : List MirTy} {l l1 l2 : List LocalSlot} {m : MemoryState} {o : Operand}
    {ty : MirTy} {v : Val} {r : List Operand} {vs : List (MirTy × Val)} (h : Gives L l m o ty v l1)
    (hr : evalArgOperandsV2 L l1 m r = .ok (vs, l2, m)) :
    evalArgOperandsV2 L l m (o :: r) = .ok ((ty, v) :: vs, l2, m) := by
  show (match evalOperandToSlotV2 L l m o with
    | .error k => Except.error k
    | .ok (_, none, _, _) => Except.error FaultKind.undefined
    | .ok (ty, some v, l1, m1) =>
      match evalArgOperandsV2 L l1 m1 r with
      | .error k => Except.error k
      | .ok (vs, l2, m2) => Except.ok ((ty, v) :: vs, l2, m2)) = _
  rw [h.eq]
  dsimp only
  rw [hr]

/-- `(n, text)` -/
private theorem rv_pair {C : Body} {l l1 l2 : List LocalSlot} {m : MemoryState} {o o' : Operand}
    {s : StructLayout} {r n : Nat} {g : Nat → Nat}
    (h1 : Gives C.locals l m o Z (us n) l1)
    (h2 : Gives C.locals l1 m o' (.array T r) (.array (cells g 0 r)) l2) :
    Rv C l m (.struct_ s [Z, .array T r]) (.aggregateStruct (.struct_ s [Z, .array T r]) [o, o'])
      (.tuple [us n, .array (cells g 0 r)]) l2 := by
  have e2 : checkValV2List [us n, .array (cells g 0 r)] [Z, .array T r] = true := by
    show (checkValV2 (us n) Z && (checkValV2 (.array (cells g 0 r)) (.array T r) && true)) = true
    rw [ok64, cells_ok]; rfl
  have e1 : typedArgsMatchV2 [(Z, us n), (.array T r, .array (cells g 0 r))] [Z, .array T r] = true := by
    show (MirTy.beq Z Z && (MirTy.beq (.array T r) (.array T r) && true)) = true
    rw [mirTy_beq_refl, mirTy_beq_refl]; rfl
  refine ⟨?_, e2⟩
  unfold evalRvalueV2
  dsimp only
  rw [mirTy_beq_refl, pass1, args_cons h1 (args_cons h2 rfl)]
  show (if !typedArgsMatchV2 [(Z, us n), (.array T r, .array (cells g 0 r))] [Z, .array T r] ||
      !checkValV2List [us n, .array (cells g 0 r)] [Z, .array T r] then Except.error FaultKind.unsupported
    else Except.ok (Val.tuple [us n, .array (cells g 0 r)], l2, m)) = _
  rw [e1, e2]
  rfl

section Read

variable {cm : CallerMemory} {post : TerminalOut → Prop} {n : Nat} {c : Nat → Nat} {p : PtrVal}

private theorem read_loop (hcm : validCallerMemory cm = true)
    (H : Holds (entryMemoryWithCaller cm) p 19 c) (hn : n ≤ room)
    (done : ∀ g, (∀ j, j < n → g j = letterOf c j) →
      post (.returned ⟨.tuple [us n, .array (cells g 0 room)], cm⟩)) :
    ∀ (laps i : Nat) (g : Nat → Nat),
      i + laps = n → (∀ j, j < i → g j = letterOf c j) →
      Go Q1 1 cm (entryMemoryWithCaller cm) post 6 0 (R6 p n i g) := by
  have hr := room_small
  intro laps
  induction laps with
  | zero =>
    intro i g hi h
    refine live c1 ?_
    refine live c1 ?_
    refine put c1 ?_
    refine live c1 ?_
    refine put c1 ?_
    refine put c1 ?_
    refine fork c1 (fun hy => ?_) (fun _ => ?_)
    · have := of_decide_eq_true hy; omega
    · refine dead c1 ?_
      refine dead c1 ?_
      refine live c1 ?_
      refine put c1 ?_
      refine dead c1 ?_
      refine dead c1 ?_
      refine dead c1 ?_
      refine live c1 ?_
      refine put c1 ?_
      refine live c1 ?_
      refine put c1 ?_
      refine put c1 (hv := rv_pair op_move op_move) ?_
      refine dead c1 ?_
      refine dead c1 ?_
      refine dead c1 ?_
      refine dead c1 ?_
      refine dead c1 ?_
      exact ret c1 hcm (done g fun j hj => h j (by omega))
  | succ laps ih =>
    intro i g hi h
    refine live c1 ?_
    refine live c1 ?_
    refine put c1 ?_
    refine live c1 ?_
    refine put c1 ?_
    refine put c1 ?_
    refine fork c1 (fun _ => ?_) (fun hy => ?_)
    · refine dead c1 ?_
      refine dead c1 ?_
      refine live c1 ?_
      refine live c1 ?_
      refine live c1 ?_
      refine live c1 ?_
      refine put c1 ?_
      refine put c1 ?_
      refine dead c1 ?_
      refine put c1 ?_
      refine check c1 ?_
      -- block 8
      refine put c1 ?_
      refine put c1 ?_
      refine dead c1 ?_
      refine live c1 ?_
      refine live c1 ?_
      refine live c1 ?_
      refine live c1 ?_
      refine put c1 ?_
      refine put c1 ?_
      refine dead c1 ?_
      refine put c1 ?_
      refine check c1 ?_
      -- block 9
      refine put c1 ?_
      refine put c1 ?_
      refine dead c1 ?_
      refine live c1 ?_
      refine put c1 ?_
      refine put c1 ?_
      have hroom : i % 18446744073709551616 < room % 18446744073709551616 := by omega
      refine check c1 (hc := decide_eq_true hroom) ?_
      -- block 10
      refine put_at c1 ?_
      refine dead c1 ?_
      refine dead c1 ?_
      refine dead c1 ?_
      refine dead c1 ?_
      refine dead c1 ?_
      refine put c1 ?_
      refine put c1 ?_
      refine dead c1 ?_
      refine goto_ c1 ?_
      refine ih (i + 1) _ (by omega) fun j hj => ?_
      by_cases e : j = i
      · subst e; rw [upd_same]; rfl
      · rw [upd_ne e]; exact h j (by omega)
    · have := of_decide_eq_false hy; omega

private theorem read_from_5 (hcm : validCallerMemory cm = true)
    (H : Holds (entryMemoryWithCaller cm) p 19 c) (hn : n ≤ room)
    (done : ∀ g, (∀ j, j < n → g j = letterOf c j) →
      post (.returned ⟨.tuple [us n, .array (cells g 0 room)], cm⟩)) :
    Go Q1 1 cm (entryMemoryWithCaller cm) post 5 0 (R5 p n) := by
  refine dead c1 ?_
  refine dead c1 ?_
  refine live c1 ?_
  refine put c1 ?_
  refine live c1 ?_
  refine goto_ c1 ?_
  exact read_loop hcm H hn done n 0 _ (by omega) fun j hj => by omega

/-- `read` always returns a length `n` and its letters, where `n` is what the bytes say, but at most
`ROOM`. -/
private theorem read_walk (hcm : validCallerMemory cm = true)
    (H : Holds (entryMemoryWithCaller cm) p 19 c)
    (done : ∀ g n, n ≤ room → (n = lenOf c ∨ room < lenOf c) → (∀ j, j < n → g j = letterOf c j) →
      post (.returned ⟨.tuple [us n, .array (cells g 0 room)], cm⟩)) :
    Go Q1 1 cm (entryMemoryWithCaller cm) post 0 0 (R0 p) := by
  have hr := room_small
  have hsmall : lenOf c < 256 := Nat.mod_lt _ (by decide)
  refine live c1 ?_
  refine put c1 ?_
  refine live c1 ?_
  refine live c1 ?_
  refine live c1 ?_
  refine live c1 ?_
  refine live c1 ?_
  refine live c1 ?_
  refine put c1 ?_
  refine put c1 ?_
  refine check c1 ?_
  -- block 1
  refine put c1 ?_
  refine put c1 ?_
  refine dead c1 ?_
  refine put c1 ?_
  refine dead c1 ?_
  refine live c1 ?_
  refine live c1 ?_
  refine live c1 ?_
  refine put c1 ?_
  refine put c1 ?_
  refine check c1 ?_
  -- block 2
  refine put c1 ?_
  refine put c1 ?_
  refine dead c1 ?_
  refine put c1 ?_
  refine dead c1 ?_
  refine dead c1 ?_
  refine put c1 ?_
  refine dead c1 ?_
  refine dead c1 ?_
  refine dead c1 ?_
  refine live c1 ?_
  refine live c1 ?_
  refine live c1 ?_
  refine put c1 ?_
  refine put c1 ?_
  refine fork c1 (fun hy => ?_) (fun hy => ?_)
  · have hy : room % 18446744073709551616 < lenOf c % 18446744073709551616 := of_decide_eq_true hy
    refine dead c1 ?_
    refine put c1 ?_
    refine put c1 ?_
    refine goto_ c1 ?_
    exact read_from_5 (n := room) hcm H (by omega) fun g h => done g _ (by omega) (.inr (by omega)) h
  · have hy : ¬ room % 18446744073709551616 < lenOf c % 18446744073709551616 := of_decide_eq_false hy
    refine dead c1 ?_
    refine put c1 ?_
    refine goto_ c1 ?_
    exact read_from_5 (n := lenOf c) hcm H (by omega) fun g h => done g _ (by omega) (.inl rfl) h

end Read

/-! Part 8: both walks together give the promise. -/

private theorem write_ok (q : Query) (hq : ValidEntryArgsV2 Captured.body_0 q) :
    ∃ (p : PtrVal) (len : UInt64) (t : Nat → Nat), q.args = [.slicePtr p len] ∧
      Holds (entryMemoryWithCaller q.callerMem) p len.toNat t ∧
      ∃ fuel, execProgV2 Q0 fuel q fun out => ∃ f n, n ≤ 17 ∧ n ≤ len.toNat ∧
        (n = len.toNat ∨ n = room) ∧ Has f n t n ∧
        out = .returned ⟨.array (cells f 0 19), q.callerMem⟩ := by
  obtain ⟨a, o, len, ha, hcm, hv⟩ := validEntryArgsV2_slice_u8_inv (reqMut := .shared) rfl hq
  obtain ⟨args, cm⟩ := q
  dsimp only at ha hcm hv
  subst ha
  obtain ⟨t, H⟩ := text_holds hcm hv
  refine ⟨_, len, t, rfl, H, ?_⟩
  have hL : initLocalsLoop Captured.body_0 [.slicePtr ⟨a, o, .isize⟩ len] 0 Captured.body_0.locals =
      W0 ⟨a, o, .isize⟩ len := rfl
  have hInit : initStateV2 Q0 ⟨[.slicePtr ⟨a, o, .isize⟩ len], cm⟩ =
      .ok (stateV2 (frameV2 0 0 0 (W0 ⟨a, o, .isize⟩ len)) cm (entryMemoryWithCaller cm)) := by
    rw [← hL]
    exact BodyCtx.initStateV2_ok_frameV2 ⟨Captured.program, 0, Captured.body_0⟩ rfl rfl hq
  refine execProgV2_of_runsV2 hInit ?_
  exact write_walk hcm hv H fun f n h1 h2 h3 h4 => ⟨f, n, h1, h2, h3, h4, rfl⟩

private theorem ptr_inv {v : Val} (h : checkValV2 v (.ref .shared (.array T 19)) = true) :
    ∃ p, v = .ptr p := by
  cases v <;> first | exact ⟨_, rfl⟩ | cases h | (rename_i a; cases a <;> cases h)

private theorem read_ok (q : Query) (hq : ValidEntryArgsV2 Captured.body_1 q) :
    ∃ (p : PtrVal) (c : Nat → Nat), q.args = [.ptr p] ∧
      Holds (entryMemoryWithCaller q.callerMem) p 19 c ∧
      ∃ fuel, execProgV2 Q1 fuel q fun out => ∃ g n, n ≤ room ∧ (n = lenOf c ∨ room < lenOf c) ∧
        (∀ j, j < n → g j = letterOf c j) ∧
        out = .returned ⟨.tuple [us n, .array (cells g 0 room)], q.callerMem⟩ := by
  have hq' := hq
  obtain ⟨args, cm⟩ := q
  obtain ⟨hcm, hargs, hrefs, _⟩ := hq
  obtain ⟨v, rfl, hv⟩ := checkArgsMatchV2_singleton_inv
    (show checkArgsMatchV2 args [.ref .shared (.array T 19)] = true from hargs)
  obtain ⟨p, rfl⟩ := ptr_inv hv
  have hm : refValidInMem (entryMemoryWithCaller cm) .shared (.array T 19) (.ptr p) = .ok () := by
    have h : ((match refValidInMem (entryMemoryWithCaller cm) .shared (.array T 19) (.ptr p) with
      | .ok () => true
      | .error _ => false) && true) = true := hrefs
    cases hr : refValidInMem (entryMemoryWithCaller cm) .shared (.array T 19) (.ptr p) with
    | ok _ => rfl
    | error e => rw [hr] at h; cases h
  obtain ⟨c, H⟩ := code_holds hcm hm
  refine ⟨p, c, rfl, H, ?_⟩
  have hL : initLocalsLoop Captured.body_1 [.ptr p] 0 Captured.body_1.locals = R0 p := rfl
  have hInit : initStateV2 Q1 ⟨[.ptr p], cm⟩ =
      .ok (stateV2 (frameV2 1 0 0 (R0 p)) cm (entryMemoryWithCaller cm)) := by
    rw [← hL]
    exact BodyCtx.initStateV2_ok_frameV2 ⟨Captured.program, 1, Captured.body_1⟩ rfl rfl hq'
  refine execProgV2_of_runsV2 hInit ?_
  exact read_walk hcm H fun g n h1 h2 h3 => ⟨g, n, h1, h2, h3, rfl⟩

private theorem item_cells {f : Nat → Nat} {n k : Nat} (hk : k < n) :
    Spec.item (.array (cells f 0 n)) k = some (f k % 256) := by
  unfold Spec.item
  dsimp only
  rw [cells_get f n 0 k hk, Nat.zero_add]
  dsimp only [u8]
  rw [b8]

private def raw (f : Nat → Nat) : Nat → Nat → List AllocByte
  | _, 0 => []
  | s, n + 1 => .init (UInt8.ofNat (f s)) none :: raw f (s + 1) n

private theorem u8_byte (v : Nat) : u8 (UInt8.ofNat v).toNat = u8 v := by
  unfold u8
  rw [show (UInt8.ofNat v).toNat = v % 256 from UInt8.toNat_ofNat', Nat.mod_mod]

private theorem raw_get (f : Nat → Nat) : ∀ n s k, k < n →
    (raw f s n)[k]? = some (.init (UInt8.ofNat (f (s + k))) none)
  | 0, _, _, h => by omega
  | _ + 1, _, 0, _ => rfl
  | n + 1, s, k + 1, h => by
    show (raw f (s + 1) n)[k]? = _
    rw [raw_get f n (s + 1) k (by omega), show s + 1 + k = s + (k + 1) by omega]

private theorem raw_cells (f : Nat → Nat) : ∀ n s,
    decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian T) n (raw f s n) =
      .ok (some (cells f s n))
  | 0, _ => rfl
  | n + 1, s => by
    rw [chunks_next, show (raw f s (n + 1)).drop 1 = raw f (s + 1) n from rfl, raw_cells f n (s + 1),
      show (raw f s (n + 1)).take 1 = [.init (UInt8.ofNat (f s)) none] from rfl, decode_byte, u8_byte]
    rfl

/-- There really is a call of `read` on any 19 bytes, so the promise is never empty. -/
private theorem bytes_call (f : Nat → Nat) :
    ∃ r, Spec.OnBytes Captured.body_1 (.array (cells f 0 19)) r := by
  let a : Allocation := ⟨1, 0, .mut, raw f 0 19, true⟩
  have hd : decodeValV2 profileV2TargetEndian (.array T 19) (raw f 0 19) =
      .ok (some (.array (cells f 0 19))) := by
    show (match decodeFixedChunks 1 (decodeValV2 profileV2TargetEndian T) 19 (raw f 0 19) with
      | .error k => Except.error k
      | .ok none => Except.ok none
      | .ok (some vs) => Except.ok (some (Val.array vs))) = _
    rw [raw_cells]
  have hm : refValidInMem (entryMemoryWithCaller ⟨[a]⟩) .shared (.array T 19) (.ptr ⟨some 1, 0, .isize⟩) =
      .ok () := by
    show (match decodeValV2 profileV2TargetEndian (.array T 19) (raw f 0 19) with
      | .ok (some v) => recOwnedValidFromV2 (entryMemoryWithCaller ⟨[a]⟩) false [1] (.array T 19) v
      | .ok none => Except.error FaultKind.undefined
      | .error k => Except.error k) = _
    rw [hd]; rfl
  refine ⟨⟨[.ptr ⟨some 1, 0, .isize⟩], ⟨[a]⟩⟩, ⟨rfl, rfl, ?_, rfl, ?_⟩, _, rfl, fun k hk => ?_⟩
  · show ((match refValidInMem (entryMemoryWithCaller ⟨[a]⟩) .shared (.array T 19)
        (.ptr ⟨some 1, 0, .isize⟩) with
      | .ok () => true
      | .error _ => false) && true) = true
    rw [hm]; rfl
  · show ownedTreeOkV2 _ _ _ = true
    rfl
  · have hi : (raw f 0 19)[0 + k]? = some (.init (UInt8.ofNat (f k)) none) := by
      rw [Nat.zero_add, raw_get f 19 0 k hk, Nat.zero_add]
    have h : loadIndirectV2 (entryMemoryWithCaller ⟨[a]⟩) T ⟨1, (0 : UInt64).toNat + k⟩ =
        .ok (some (u8 (f k))) := by
      rw [← u8_byte]; exact byte_at (a := a) rfl rfl hi
    rw [item_cells hk]
    show (match loadIndirectV2 (entryMemoryWithCaller ⟨[a]⟩) T ⟨1, (0 : UInt64).toNat + k⟩ with
      | .ok (some (.scalar s)) => some s.bits.toNat
      | _ => none) = _
    rw [h]; dsimp only [u8]; rw [b8]

/-- `ROOM` must be at least 17, or the last letters are lost. -/
private theorem every_letter_fits : 17 ≤ room := by decide

/-- The arithmetic of the round trip only looks at each byte's value, `f k % 256`. -/
private theorem Has.same {f c : Nat → Nat} {n : Nat} {t : Nat → Nat} (h : Has f n t n) (hn : n ≤ 17)
    (hc : ∀ k, k < 19 → c k = f k % 256) : Has c n t n := by
  have hs := h.size
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [hc 0 (by omega), hc 1 (by omega)]; omega
  · rw [hc (n + 1) (by omega)]; have := h.next; omega
  · rw [hc (j + 1) (by omega), hc (j + 2) (by omega)]; have := h.letter j hj; omega

private theorem text_comes_back : Spec.textComesBack Captured.program := by
  intro w hw
  obtain ⟨p, len, t, ha, Ht, fuel, hrun⟩ := write_ok w hw
  refine ⟨p, len, ha, fun h17 => ?_⟩
  obtain ⟨hpost, hterm, out, hout, _⟩ := wellFormed_and_spec_of_execV2 _ _ fuel _ hrun
  refine ⟨⟨out, hout⟩, hterm, fun out hout => ?_⟩
  obtain ⟨f, n, hn, hnl, hroom, hf, rfl⟩ := hpost.2 out hout
  have fits := every_letter_fits
  have hsize : n = len.toNat := by omega
  subst hsize
  refine ⟨_, rfl, bytes_call f, ?_⟩
  intro r ⟨hr, ptr, hptr, hsame⟩
  obtain ⟨p', c, ha', Hc, fuel', hrun'⟩ := read_ok r hr
  rw [ha'] at hptr
  have hp : ptr = p' := by cases hptr; rfl
  rw [hp] at hsame
  obtain ⟨hpost', hterm', out', hout', _⟩ := wellFormed_and_spec_of_execV2 _ _ fuel' _ hrun'
  refine ⟨⟨out', hout'⟩, hterm', fun out' hout' => ?_⟩
  obtain ⟨g, k, hk, hlen, hg, rfl⟩ := hpost'.2 out' hout'
  have hc : ∀ k, k < 19 → c k = f k % 256 := by
    intro k hk
    have : Spec.byteAt r.callerMem p' k = Spec.item (.array (cells f 0 19)) k := hsame k hk
    rw [Hc.byteAt hk, item_cells hk] at this
    exact Option.some.inj this
  have hcode := hf.same hn hc
  have hl : lenOf c = len.toNat := hcode.len_eq hn
  have hkl : k = len.toNat := by omega
  subst hkl
  refine ⟨_, rfl, _, _, rfl, ?_, fun j hj => ⟨t j, Ht.byteAt hj, ?_⟩⟩
  · show us len.toNat = _
    unfold us; rw [Nat.mod_eq_of_lt (show len.toNat < 18446744073709551616 from len.toNat_lt)]
  · rw [item_cells (by omega), hg j hj, hcode.letter_eq hj (Ht.small j hj),
      Nat.mod_eq_of_lt (Ht.small j hj)]

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, text_comes_back⟩
  intro defId body hFound
  match defId, hFound with
  | 0, hFound =>
    cases (Option.some.inj hFound : Captured.body_0 = body)
    refine ⟨hFound, rfl, fun q hq _ => ?_⟩
    obtain ⟨_, _, _, _, _, fuel, h⟩ := write_ok q hq
    exact (wellFormed_and_spec_of_execV2 _ _ fuel _ h).1.1
  | 1, hFound =>
    cases (Option.some.inj hFound : Captured.body_1 = body)
    refine ⟨hFound, rfl, fun q hq _ => ?_⟩
    obtain ⟨_, _, _, _, fuel, h⟩ := read_ok q hq
    exact (wellFormed_and_spec_of_execV2 _ _ fuel _ h).1.1
  | _ + 2, hFound => cases hFound

end Proof
