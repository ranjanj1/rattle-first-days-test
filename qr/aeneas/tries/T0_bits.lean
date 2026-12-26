import Aeneas
/-! Which plain tactics close the bit facts, without `bv_decide`? Not a proof of the promise. -/
theorem f1 (a t : BitVec 8) : (a ||| t >>> 4) >>> 4 = a >>> 4 := by
  ext i hi; simp; intro h; apply BitVec.getLsbD_of_ge; omega
theorem f1g (a t : BitVec 8) : (a ||| t >>> 4) >>> 4 = a >>> 4 := by grind
theorem f3 (t : BitVec 8) : (t <<< 4) <<< 4 = 0#8 := by decide +revert
theorem f3g (t : BitVec 8) : (t <<< 4) <<< 4 = 0#8 := by grind
theorem f2 (a t : BitVec 8) (h : a <<< 4 = 0#8) : (a ||| t >>> 4) <<< 4 ||| (t <<< 4) >>> 4 = t := by
  rw [BitVec.shiftLeft_or_distrib, h, BitVec.zero_or]; decide +revert
theorem f2g (a t : BitVec 8) (h : a <<< 4 = 0#8) : (a ||| t >>> 4) <<< 4 ||| (t <<< 4) >>> 4 = t := by grind
theorem f4 (n : BitVec 8) : ((0x40#8 ||| n >>> 4) &&& 0x0F#8) <<< 4 ||| (n <<< 4) >>> 4 = n := by decide +revert
theorem f2b (a t : BitVec 8) (h : a <<< 4 = 0#8) : (a ||| t >>> 4) <<< 4 ||| (t <<< 4) >>> 4 = t := by bv_decide
#print axioms f1
#print axioms f2
#print axioms f3
#print axioms f4
#print axioms f2b
