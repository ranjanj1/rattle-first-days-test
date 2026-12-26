import Qr
open Aeneas Aeneas.Std Result

/-! The same file is checked against every version. Only `Qr.lean`, which Aeneas writes from the Rust, differs. -/

-- What a scanner sees in the stored bytes: the length, and the letter at place `j`.
def sizeIn (c : Array U8 19#usize) : Nat := (c.val[0]!.val &&& 15) <<< 4 % 256 ||| c.val[1]!.val >>> 4
def letterIn (c : Array U8 19#usize) (j : Nat) : Nat := c.val[j+1]!.val <<< 4 % 256 ||| c.val[j+2]!.val >>> 4

-- Facts about half bytes.
theorem size8 : U8.size = 256 := by simp [U8.size, U8.numBits]

theorem high_half_stays (a : Nat) (t : U8) : (a ||| t.val >>> 4) >>> 4 = a >>> 4 := by
  have := t.lt_succ_max
  rw [Nat.shiftRight_or_distrib, show t.val >>> 4 >>> 4 = 0 by simp only [Nat.shiftRight_eq_div_pow]; omega, Nat.or_zero]

theorem low_half_empty (t : Nat) : (t <<< 4 % 256) <<< 4 % 256 = 0 := by simp only [Nat.shiftLeft_eq]; omega

theorem letter_comes_back (a t : U8) (h : a.val <<< 4 % 256 = 0) :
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

set_option maxRecDepth 10000 in
theorem length_comes_back : ∀ n < 256, ((64 ||| n >>> 4) &&& 15) <<< 4 % 256 ||| (n <<< 4 % 256) >>> 4 = n := by decide

-- An `if` that only picks one of two numbers.
@[step]
theorem pick {c : Prop} [Decidable c] (a b : Usize) :
    (if c then ok a else ok b) ⦃ r => r = if c then a else b ⦄ := by split <;> simp

-- The loop that writes the letters: the length stays, and the first `n` letters are in the bytes.
@[step]
theorem write_loop0_spec (text : Slice U8) (n i : Usize) (out : Array U8 19#usize)
    (hn : n.val ≤ text.length) (h17 : n.val ≤ 17) (hi : i.val ≤ n.val)
    (h0 : out.val[i.val+1]!.val <<< 4 % 256 = 0) (hl : ∀ j < i.val, letterIn out j = text.val[j]!.val) :
    qr.write_loop0 (text := text) (n := n) out i ⦃ out' => sizeIn out' = sizeIn out ∧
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
      · simp only [h, Nat.zero_add] at g1; rw [g1, high_half_stays]
      · rw [g3 1 (by omega) (by omega)]
    · rw [i3_post, g2, low_half_empty]
    · intro j hj
      rcases (by omega : j = i.val ∨ j + 1 = i.val ∨ j + 1 < i.val) with h | h | h
      · subst h; unfold letterIn; rw [g1, g2, letter_comes_back _ _ h0]
      · rw [← hl j (by omega)]; unfold letterIn
        rw [g3 (j+1) (by omega) (by omega), show j + 2 = i.val + 1 by omega, g1, high_half_stays]
      · rw [← hl j (by omega)]; unfold letterIn
        rw [g3 (j+1) (by omega) (by omega), g3 (j+2) (by omega) (by omega)]
  · grind

-- The loop that fills the rest: it changes neither the length nor a letter.
@[step]
theorem write_loop1_spec (out : Array U8 19#usize) (pad : U8) (k : Usize) (hk : 2 ≤ k.val) :
    qr.write_loop1 out pad k ⦃ out' => sizeIn out' = sizeIn out ∧
      ∀ j, j + 2 < k.val → letterIn out' j = letterIn out j ⦄ := by
  unfold qr.write_loop1
  apply loop.spec_decr_nat (fun (_, _, k) => 19 - k.val)
    (fun (o, _, k') => k.val ≤ k'.val ∧ ∀ j < k.val, o.val[j]! = out.val[j]!)
  · rintro ⟨o, p, k'⟩ ⟨hk, ho⟩
    unfold qr.write_loop1.body qr.SIZE
    step* <;> grind [sizeIn, letterIn]
  · grind

-- The loop in `read`: it copies out exactly what the bytes hold.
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

-- Same length and same letters means same text.
theorem same_text {N : Usize} (buf : Array U8 N) (text : Slice U8) (n : Nat) (hn : n = text.length)
    (hb : n ≤ buf.val.length) (h : ∀ j < n, buf.val[j]!.val = text.val[j]!.val) :
    buf.val.take n = text.val := by
  apply List.ext_getElem
  · grind
  · intro j h1 h2
    have := h j (by grind)
    apply UScalar.eq_of_val_eq
    grind

-- PROMISE: for every text of 0 to 17 bytes, `read(&write(text))` finishes without panicking
-- (that is what `⦃ ... ⦄` says), gives the length of the text, and the first `n` bytes are the text.
theorem text_comes_back (text : Slice U8) (short : text.length ≤ 17) :
    (do let code ← qr.write text; qr.read code)
      ⦃ n buf => n.val = text.length ∧ buf.val.take n.val = text.val ⦄ := by
  -- PROOF
  unfold qr.write qr.read qr.ROOM qr.SIZE
  step as ⟨room, hroom⟩
  step as ⟨stored, hstored⟩
  have in_room : stored.val ≤ room.val := by grind
  have all_letters_stored : stored.val = text.length := by grind
  have h8 : (UScalar.cast .U8 stored).val = stored.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  have h4 := length_comes_back stored.val (by omega)
  step*
  case h0 => simp [*, size8, low_half_empty]
  case hb => simp only [Array.repeat_val, List.length_replicate, n1_post]; split <;> scalar_tac
  have back : i5.val = stored.val := by
    clear text1_post code_post1; simp_all [sizeIn, size8]
  have hn : n1.val = text.length := by
    rw [n1_post, n_post]; split <;> scalar_tac
  refine ⟨hn, same_text text1 text n1 hn (by scalar_tac) ?_⟩
  intro j hj
  have : j < stored.val := by omega
  rw [text1_post j hj, code_post1 j (by scalar_tac)]
  solve_by_elim

#print axioms text_comes_back
