import Qr
open Aeneas Aeneas.Std Result

/-- What a scanner sees: the length in the first bytes, and the letter at place `j`. -/
def sizeIn (c : Array U8 19#usize) := ((c.val[0]!.bv &&& (15#u8).bv) <<< 4) ||| (c.val[1]!.bv >>> 4)
def letterIn (c : Array U8 19#usize) (j : Nat) := (c.val[j+1]!.bv <<< 4) ||| (c.val[j+2]!.bv >>> 4)

theorem bits1 (a t : BitVec 8) : (a ||| t >>> 4) >>> 4 = a >>> 4 := by
  have h : (t >>> 4) >>> 4 = 0#8 := by decide +revert
  rw [BitVec.ushiftRight_or_distrib, h, BitVec.or_zero]
theorem bits2 (a t : BitVec 8) (h : a <<< 4 = 0#8) : (a ||| t >>> 4) <<< 4 ||| (t <<< 4) >>> 4 = t := by
  rw [BitVec.shiftLeft_or_distrib, h, BitVec.zero_or]; decide +revert
theorem bits3 (t : BitVec 8) : (t <<< 4) <<< 4 = 0#8 := by decide +revert
theorem bits4 (n : BitVec 8) : ((64#8 ||| n >>> 4) &&& 15#8) <<< 4 ||| (n <<< 4) >>> 4 = n := by decide +revert

theorem f1 (a t : U8) : (a.bv ||| t.bv >>> 4) >>> 4 = a.bv >>> 4 := bits1 a.bv t.bv
theorem f2 (a t : U8) (h : a.bv <<< 4 = 0#8) : (a.bv ||| t.bv >>> 4) <<< 4 ||| (t.bv <<< 4) >>> 4 = t.bv :=
  bits2 a.bv t.bv h
theorem f3 (t : U8) : (t.bv <<< 4) <<< 4 = 0#8 := bits3 t.bv
theorem f4 (n : U8) : (((64#u8).bv ||| n.bv >>> 4) &&& (15#u8).bv) <<< 4 ||| (n.bv <<< 4) >>> 4 = n.bv := bits4 n.bv

@[step]
theorem pick {c : Prop} [Decidable c] (a b : Usize) :
    (if c then ok a else ok b) ⦃ r => r = if c then a else b ⦄ := by split <;> simp

@[step]
theorem write_loop0_spec (text : Slice U8) (n i : Usize) (out : Array U8 19#usize)
    (hn : n.val ≤ text.length) (h17 : n.val ≤ 17) (hi : i.val ≤ n.val)
    (h0 : out.val[i.val+1]!.bv <<< 4 = 0#8) (hl : ∀ j < i.val, letterIn out j = text.val[j]!.bv) :
    qr.write_loop0 text n out i ⦃ out' => sizeIn out' = sizeIn out ∧
      ∀ j < n.val, letterIn out' j = text.val[j]!.bv ⦄ := by
  unfold qr.write_loop0
  apply loop.spec_decr_nat (fun (_, i) => n.val - i.val) (fun (o, i) => i.val ≤ n.val ∧
    sizeIn o = sizeIn out ∧ o.val[i.val+1]!.bv <<< 4 = 0#8 ∧ ∀ j < i.val, letterIn o j = text.val[j]!.bv)
  · rintro ⟨o, i⟩ ⟨hi, hs, h0, hl⟩
    unfold qr.write_loop0.body
    step*
    have g1 : a.val[i.val+1]!.bv = o.val[i.val+1]!.bv ||| text.val[i.val]!.bv >>> 4 := by grind
    have g2 : a.val[i.val+2]!.bv = text.val[i.val]!.bv <<< 4 := by grind
    have g3 : ∀ j, j ≠ i.val+1 → j ≠ i.val+2 → a.val[j]! = o.val[j]! := by grind
    refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
    · rw [← hs]; unfold sizeIn; rw [g3 0 (by omega) (by omega)]
      by_cases h : i.val = 0
      · simp only [h, Nat.zero_add] at g1; rw [g1, f1]
      · rw [g3 1 (by omega) (by omega)]
    · rw [i3_post, g2, f3]
    · intro j hj
      rcases (by omega : j = i.val ∨ j + 1 = i.val ∨ j + 1 < i.val) with h | h | h
      · subst h; unfold letterIn; rw [g1, g2, f2 _ _ h0]
      · rw [← hl j (by omega)]; unfold letterIn
        rw [g3 (j+1) (by omega) (by omega), show j + 2 = i.val + 1 by omega, g1, f1]
      · rw [← hl j (by omega)]; unfold letterIn
        rw [g3 (j+1) (by omega) (by omega), g3 (j+2) (by omega) (by omega)]
  · grind

@[step]
theorem write_loop1_spec (out : Array U8 19#usize) (pad : U8) (k : Usize) :
    qr.write_loop1 out pad k ⦃ out' => ∀ j < k.val, out'.val[j]! = out.val[j]! ⦄ := by
  unfold qr.write_loop1
  apply loop.spec_decr_nat (fun (_, _, k) => 19 - k.val)
    (fun (o, _, k') => k.val ≤ k'.val ∧ ∀ j < k.val, o.val[j]! = out.val[j]!)
  · rintro ⟨o, p, k'⟩ ⟨hk, ho⟩
    unfold qr.write_loop1.body qr.SIZE
    step*
    grind
  · grind

@[step]
theorem read_loop_spec (code : Array U8 19#usize) (buf : Array U8 _) (n i : Usize)
    (hi : i.val ≤ n.val) (hn : n.val ≤ 17) (hb : n.val ≤ buf.val.length)
    (hl : ∀ j < i.val, buf.val[j]!.bv = letterIn code j) :
    qr.read_loop code buf n i ⦃ buf' => ∀ j < n.val, buf'.val[j]!.bv = letterIn code j ⦄ := by
  unfold qr.read_loop
  apply loop.spec_decr_nat (fun (_, i) => n.val - i.val)
    (fun (b, i) => i.val ≤ n.val ∧ ∀ j < i.val, b.val[j]!.bv = letterIn code j)
  · rintro ⟨b, i⟩ ⟨hi, hl⟩
    unfold qr.read_loop.body
    step*
    grind [letterIn]
  · grind

theorem same_text {N : Usize} (buf : Array U8 N) (text : Slice U8) (n : Nat) (hn : n = text.length)
    (hb : n ≤ buf.val.length) (h : ∀ j < n, buf.val[j]!.bv = text.val[j]!.bv) :
    buf.val.take n = text.val := by
  apply List.ext_getElem
  · grind
  · intro j h1 h2
    have := h j (by grind)
    rw [UScalar.eq_equiv_bv_eq]
    grind

theorem text_comes_back (text : Slice U8) (short : text.length ≤ 17) :
    (do let code ← qr.write text; qr.read code)
      ⦃ n buf => n.val = text.length ∧ buf.val.take n.val = text.val ⦄ := by
  unfold qr.write qr.read qr.ROOM qr.SIZE
  step*
  all_goals trace_state
  all_goals trace "-------- next goal"
  all_goals sorry

#print axioms write_loop0_spec
#print axioms write_loop1_spec
#print axioms read_loop_spec
#print axioms same_text
