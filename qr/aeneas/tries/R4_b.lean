import Qr
open Aeneas Aeneas.Std Result

/-- What a scanner sees: the length in the first bytes, and the letter at place `j`. -/
def sizeIn (c : Array U8 19#usize) : Nat := (c.val[0]!.val &&& 15) <<< 4 % 256 ||| c.val[1]!.val >>> 4
def letterIn (c : Array U8 19#usize) (j : Nat) : Nat := c.val[j+1]!.val <<< 4 % 256 ||| c.val[j+2]!.val >>> 4

theorem size8 : U8.size = 256 := by simp [U8.size, U8.numBits]
theorem f1 (a : Nat) (t : U8) : (a ||| t.val >>> 4) >>> 4 = a >>> 4 := by
  have := t.lt_succ_max
  rw [Nat.shiftRight_or_distrib, show t.val >>> 4 >>> 4 = 0 by simp only [Nat.shiftRight_eq_div_pow]; omega, Nat.or_zero]
theorem f2 (a t : U8) (h : a.val <<< 4 % 256 = 0) :
    (a.val ||| t.val >>> 4) <<< 4 % 256 ||| (t.val <<< 4 % 256) >>> 4 = t.val := by
  have ha := a.lt_succ_max
  have ht := t.lt_succ_max
  obtain ⟨k, hk⟩ : ∃ k, a.val = 16 * k := ⟨a.val / 16, by simp only [Nat.shiftLeft_eq] at h; omega⟩
  have e1 := Nat.two_pow_add_eq_or_of_lt (i := 4) (b := t.val >>> 4) (by simp only [Nat.shiftRight_eq_div_pow]; omega) k
  have e2 := Nat.two_pow_add_eq_or_of_lt (i := 4) (b := t.val % 16) (by omega) (t.val / 16)
  have e3 : (t.val <<< 4 % 256) >>> 4 = t.val % 16 := by
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have e4 : (a.val ||| t.val >>> 4) <<< 4 % 256 = 2 ^ 4 * (t.val / 16) := by
    rw [hk, show 16 * k = 2 ^ 4 * k by omega, ← e1]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [e3, e4, ← e2]; omega
theorem f3 (t : Nat) : (t <<< 4 % 256) <<< 4 % 256 = 0 := by simp only [Nat.shiftLeft_eq]; omega
set_option maxRecDepth 10000 in
theorem f4 : ∀ n < 256, ((64 ||| n >>> 4) &&& 15) <<< 4 % 256 ||| (n <<< 4 % 256) >>> 4 = n := by decide

@[step]
theorem pick {c : Prop} [Decidable c] (a b : Usize) :
    (if c then ok a else ok b) ⦃ r => r = if c then a else b ⦄ := by split <;> simp

@[step]
theorem write_loop0_spec (text : Slice U8) (n i : Usize) (out : Array U8 19#usize)
    (hn : n.val ≤ text.length) (h17 : n.val ≤ 17) (hi : i.val ≤ n.val)
    (h0 : out.val[i.val+1]!.val <<< 4 % 256 = 0) (hl : ∀ j < i.val, letterIn out j = text.val[j]!.val) :
    qr.write_loop0 text n out i ⦃ out' => sizeIn out' = sizeIn out ∧
      ∀ j < n.val, letterIn out' j = text.val[j]!.val ⦄ := by
  unfold qr.write_loop0
  apply loop.spec_decr_nat (fun (_, i) => n.val - i.val) (fun (o, i) => i.val ≤ n.val ∧
    sizeIn o = sizeIn out ∧ o.val[i.val+1]!.val <<< 4 % 256 = 0 ∧ ∀ j < i.val, letterIn o j = text.val[j]!.val)
  · rintro ⟨o, i⟩ ⟨hi, hs, h0, hl⟩
    unfold qr.write_loop0.body
    step*
    have g1 : a.val[i.val+1]!.val = o.val[i.val+1]!.val ||| text.val[i.val]!.val >>> 4 := by grind
    have g2 : a.val[i.val+2]!.val = text.val[i.val]!.val <<< 4 % 256 := by grind [size8]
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
    (hi : i.val ≤ n.val) (hb : n.val ≤ buf.val.length) (hl : ∀ j < i.val, buf.val[j]!.val = letterIn code j) :
    qr.read_loop code buf n i ⦃ buf' => ∀ j < n.val, buf'.val[j]!.val = letterIn code j ⦄ := by
  unfold qr.read_loop
  apply loop.spec_decr_nat (fun (_, i) => n.val - i.val)
    (fun (b, i) => i.val ≤ n.val ∧ ∀ j < i.val, b.val[j]!.val = letterIn code j)
  · rintro ⟨b, i⟩ ⟨hi, hl⟩
    unfold qr.read_loop.body
    step*
    grind [letterIn, size8]
  · grind

theorem same_text {N : Usize} (buf : Array U8 N) (text : Slice U8) (n : Nat) (hn : n = text.length)
    (hb : n ≤ buf.val.length) (h : ∀ j < n, buf.val[j]!.val = text.val[j]!.val) :
    buf.val.take n = text.val := by
  apply List.ext_getElem
  · grind
  · intro j h1 h2
    have := h j (by grind)
    apply UScalar.eq_of_val_eq
    grind

@[step]
theorem write_spec (text : Slice U8) (short : text.length ≤ 17) :
    qr.write text ⦃ code => sizeIn code = text.length ∧
      ∀ j < text.length, letterIn code j = text.val[j]!.val ⦄ := by
  unfold qr.write qr.ROOM qr.SIZE
  step as ⟨room, hroom⟩
  step as ⟨n, hn⟩
  have all_fit : n.val = text.length := by
    simp only [hn]; split <;> scalar_tac
  step*
  all_goals try (grind [UScalar.cast_val_eq, size8, f3])
  constructor
  · have a0 : a.val[0]!.val = 64 ||| n.val >>> 4 := by grind [UScalar.cast_val_eq]
    have a1 : a.val[1]!.val = n.val <<< 4 % 256 := by grind [UScalar.cast_val_eq, size8]
    rw [← all_fit]; unfold sizeIn at *
    rw [code_post 0 (by scalar_tac), code_post 1 (by scalar_tac), out2_post, a0, a1]
    exact f4 _ (by omega)
  · intro j hj
    rw [← out2_post1 j (by omega)]; unfold letterIn
    rw [code_post (j+1) (by scalar_tac), code_post (j+2) (by scalar_tac)]

@[step]
theorem read_spec (code : Array U8 19#usize) (short : sizeIn code ≤ 17) :
    qr.read code ⦃ n buf => n.val = sizeIn code ∧ n.val ≤ buf.val.length ∧
      ∀ j < n.val, buf.val[j]!.val = letterIn code j ⦄ := by
  unfold qr.read qr.ROOM qr.SIZE
  step*
  all_goals try (grind [sizeIn, size8])
  have h5 : i5.val = sizeIn code := by
    unfold sizeIn; rw [i5_post, UScalar.val_or, i2_post, i4_post, i1_post, UScalar.val_and, size8]; grind
  have hn : n.val = i5.val := by rw [n_post]; exact U8.cast_Usize_val_eq i5
  have h1 : n1.val = n.val := by simp only [n1_post]; split <;> scalar_tac
  exact ⟨by omega, by scalar_tac, text1_post⟩

theorem text_comes_back (text : Slice U8) (short : text.length ≤ 17) :
    (do let code ← qr.write text; qr.read code)
      ⦃ n buf => n.val = text.length ∧ buf.val.take n.val = text.val ⦄ := by
  step*
  exact ⟨by omega, same_text buf text n (by omega) (by omega) (by grind)⟩
#print axioms write_spec
#print axioms read_spec
#print axioms text_comes_back

#print axioms f4
