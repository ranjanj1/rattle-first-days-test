import Qr
open Aeneas Aeneas.Std Result

/-- The length that stands in the first bytes, and the letter at place `j`, read off the stored bytes. -/
def sizeIn (c : Array U8 19#usize) : BitVec 8 := ((c.val[0]!.bv &&& 15#8) <<< 4) ||| (c.val[1]!.bv >>> 4)
def letterIn (c : Array U8 19#usize) (j : Nat) : BitVec 8 := (c.val[j+1]!.bv <<< 4) ||| (c.val[j+2]!.bv >>> 4)

theorem f1 (a t : BitVec 8) : (a ||| t >>> 4) >>> 4 = a >>> 4 := by
  have h : (t >>> 4) >>> 4 = 0#8 := by decide +revert
  rw [BitVec.ushiftRight_or_distrib, h, BitVec.or_zero]
theorem f2 (a t : BitVec 8) (h : a <<< 4 = 0#8) : (a ||| t >>> 4) <<< 4 ||| (t <<< 4) >>> 4 = t := by
  rw [BitVec.shiftLeft_or_distrib, h, BitVec.zero_or]; decide +revert
theorem f3 (t : BitVec 8) : (t <<< 4) <<< 4 = 0#8 := by decide +revert
theorem f4 (n : BitVec 8) : ((64#8 ||| n >>> 4) &&& 15#8) <<< 4 ||| (n <<< 4) >>> 4 = n := by decide +revert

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
    step* <;> grind [sizeIn, letterIn, f1, f2, f3]
  · grind

@[step]
theorem write_loop1_spec (out : Array U8 19#usize) (pad : U8) (k : Usize) :
    qr.write_loop1 out pad k ⦃ out' => ∀ j < k.val, out'.val[j]! = out.val[j]! ⦄ := by
  unfold qr.write_loop1
  apply loop.spec_decr_nat (fun (_, _, k) => 19 - k.val)
    (fun (o, _, k') => k.val ≤ k'.val ∧ ∀ j < k.val, o.val[j]! = out.val[j]!)
  · rintro ⟨o, p, k'⟩ ⟨hk, ho⟩
    unfold qr.write_loop1.body qr.SIZE
    step* <;> grind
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
    step* <;> grind [letterIn]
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
  all_goals sorry

#print axioms write_loop0_spec
#print axioms write_loop1_spec
#print axioms read_loop_spec
#print axioms same_text
