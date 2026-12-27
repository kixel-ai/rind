module
public import Rind.Portable.Curve25519.Comb
public import Rind.MontgomeryEdwards
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `low::portable::curve25519`'s Montgomery ladder

`curve25519_x25519` is RFC 7748's `X25519` on the clamped scalar. Its loop is
RFC 7748 §5's, one bit at a time from bit 254, with `BB + 121666 * E` for that
document's `AA + 121665 * E`.
-/

namespace rind.portable

local notation "F" => ZMod p25519

/-! ## The conditional swap -/

theorem cswap_loop_spec (b : Bool) (x y : Fe) (m : Limb)
    (hm : m.bv = if b then BitVec.allOnes _ else 0#_) :
    low.portable.curve25519.cswap_loop x y m 0#usize ⦃ x' y' =>
      x' = (if b then y else x) ∧ y' = (if b then x else y) ⦄ := by
  unfold low.portable.curve25519.cswap_loop
  apply loop.spec_decr_nat (fun s => nLimbs - s.2.2.val)
    (fun s => s.2.2.val ≤ nLimbs ∧
      (∀ j < nLimbs, s.1.val[j]! = if j < s.2.2.val then (if b then y else x).val[j]! else x.val[j]!) ∧
      ∀ j < nLimbs, s.2.1.val[j]! = if j < s.2.2.val then (if b then x else y).val[j]! else y.val[j]!)
  · rintro ⟨x', y', i⟩ ⟨hi, hx, hy⟩
    dsimp only at hi hx hy ⊢
    unfold low.portable.curve25519.cswap_loop.body low.portable.curve25519.N
    have lx : x'.val.length = nLimbs := x'.property
    have ly : y'.val.length = nLimbs := y'.property
    split
    · have hlt : i.val < nLimbs := by scalar_tac
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      have e1 := hx i.val hlt
      have e2 := hy i.val hlt
      rw [ite_eq_right (lt_irrefl _), getElem!_pos _ _ (by scalar_tac), ← h1] at e1
      rw [ite_eq_right (lt_irrefl _), getElem!_pos _ _ (by scalar_tac), ← h2] at e2
      obtain ⟨m1, m2⟩ := xor_and_mask b m i1 i2 hm
      simp only [lift, bind_ok, m1, m2]
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step as ⟨i6, h6⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [ha, Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set, h6]
        split
        · rename_i h
          subst h
          rw [ite_eq_left (Nat.lt_succ_self _)]
          cases b <;> simp [e1, e2]
        · rw [← getElem!_pos, hx j hj]
          simp only [show (j < i.val + 1) = (j < i.val) by apply propext; omega]
      · intro j hj
        rw [ha1, Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set, h6]
        split
        · rename_i h
          subst h
          rw [ite_eq_left (Nat.lt_succ_self _)]
          cases b <;> simp [e1, e2]
        · rw [← getElem!_pos, hy j hj]
          simp only [show (j < i.val + 1) = (j < i.val) by apply propext; omega]
    · have hge : i.val = nLimbs := Nat.le_antisymm hi (by scalar_tac)
      rw [hge] at hx hy
      simp only [WP.spec_ok]
      exact ⟨fe_ext fun j hj => by rw [hx j hj, ite_eq_left hj],
        fe_ext fun j hj => by rw [hy j hj, ite_eq_left hj]⟩
  · exact ⟨by scalar_tac, by simp, by simp⟩

@[step]
theorem cswap_spec (bit : U8) (x y : Fe) (hb : bit.val < 2) :
    low.portable.curve25519.cswap bit x y ⦃ x' y' =>
      x' = (if bit.val = 1 then y else x) ∧ y' = (if bit.val = 1 then x else y) ⦄ := by
  unfold low.portable.curve25519.cswap
  simp only [lift, bind_ok, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  obtain h | h : bit.val = 0 ∨ bit.val = 1 := by omega
  · obtain rfl : bit = 0#u8 := UScalar.eq_of_val_eq h
    exact cswap_loop_spec false x y _ (by decide)
  · obtain rfl : bit = 1#u8 := UScalar.eq_of_val_eq h
    exact cswap_loop_spec true x y _ (by decide)

/-! ## The scalar -/

theorem and_not_seven (x : BitVec 64) : (x &&& ~~~7#64).toNat = 8 * (x.toNat / 8) := by
  have h : x &&& ~~~7#64 = (x >>> 3) <<< 3 := by
    ext i hi
    by_cases h : i < 3
    · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      all_goals simp
    · have h7 : (7#64)[i] = false := by
        rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ i))), Bool.and_false]
      simp only [BitVec.getElem_and, BitVec.getElem_not, h7, BitVec.getElem_shiftLeft, h,
        BitVec.getElem_ushiftRight, decide_false, Bool.not_false, Bool.and_true, Bool.true_and,
        show 3 + (i - 3) = i by omega, BitVec.getLsbD_eq_getElem hi]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem and_or_top (x : Nat) :
    x &&& (2 ^ 63 - 1) ||| 2 ^ 62 = 2 ^ 62 + x % 2 ^ 62 := by
  have h := Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt x (by norm_num : 0 < 2 ^ 62)) 1
  rw [mul_one] at h
  rw [h]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow]
  by_cases h : 62 = i
  · simp [h]
  · by_cases h' : i < 62
    · simp [h, h', show i < 63 by omega]
    · simp [h, h', show ¬ i < 63 by omega]

@[step]
theorem clamp_spec (k : Std.Array U64 4#usize) :
    low.portable.curve25519.clamp k ⦃ r => wordsNat r.val = montgomery.clamp (wordsNat k.val) ⦄ := by
  unfold low.portable.curve25519.clamp
  have hl : k.val.length = 4 := k.property
  step*
  have h0 : i2.val = 8 * (i.val / 8) := by
    rw [← UScalar.bv_toNat, i2_post1, i1_post, UScalar.bv_not]
    exact and_not_seven i.bv
  have h3 : i9.val = 2 ^ 62 + i5.val % 2 ^ 62 := by
    rw [i9_post, UScalar.val_or, i7_post, UScalar.val_and, i6_post, i8_post,
      show U64.rMax >>> 1 = 2 ^ 63 - 1 by decide, show 1 <<< 62 % U64.size = 2 ^ 62 by simp [U64.size, U64.numBits]]
    exact and_or_top i5.val
  change wordsNat [i2, i3, i4, i9] = _
  rw [wordsNat_four _ rfl, wordsNat_four _ hl]
  rw [getElem!_pos k.val 0 (by omega), getElem!_pos k.val 1 (by omega),
    getElem!_pos k.val 2 (by omega), getElem!_pos k.val 3 (by omega)]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, h0, h3, i_post, i3_post, i4_post,
    i5_post, montgomery.clamp]
  have b0 := k.val[0].hBounds
  have b1 := k.val[1].hBounds
  have b2 := k.val[2].hBounds
  have b3 := k.val[3].hBounds
  simp only [UScalarTy.numBits] at b0 b1 b2 b3
  omega

/-! ## The ladder -/

/-- The loop's variables hold the ladder's state `s`. -/
structure Holds (x2 z2 x3 z3 : Fe) (swap : U8) (s : montgomery.XZ.LadderState F) : Prop where
  x2 : Tight x2 ∧ fe x2 = s.R₀.U
  z2 : Tight z2 ∧ fe z2 = s.R₀.W
  x3 : Tight x3 ∧ fe x3 = s.R₁.U
  z3 : Tight z3 ∧ fe z3 = s.R₁.W
  swap : swap.val = s.swap.toNat

open montgomery in
theorem x25519_loop_spec (k : Std.Array U64 4#usize) (x1 x2 z2 x3 z3 : Fe) (h1 : Tight x1)
    (s0 : XZ.LadderState F) (h0 : Holds x2 z2 x3 z3 0#u8 s0) :
    low.portable.curve25519.curve25519_x25519_loop k x1 x2 z2 x3 z3 0#u8 255#usize
      ⦃ x2' z2' x3' z3' swap =>
        Holds x2' z2' x3' z3' swap (XZ.ladderLoop 121665 (fe x1) (wordsNat k.val) 255 s0) ⦄ := by
  unfold low.portable.curve25519.curve25519_x25519_loop
  apply loop.spec_decr_nat (fun s => s.2.2.2.2.2.2.val)
    (fun s => s.1 = x1 ∧ s.2.2.2.2.2.2.val ≤ 255 ∧
      ∃ t, Holds s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 t ∧
        XZ.ladderLoop 121665 (fe x1) (wordsNat k.val) s.2.2.2.2.2.2.val t =
          XZ.ladderLoop 121665 (fe x1) (wordsNat k.val) 255 s0)
  · rintro ⟨x1', x2, z2, x3, z3, swap, pos⟩ ⟨rfl, hp, t, ⟨⟨tx2, ex2⟩, ⟨tz2, ez2⟩, ⟨tx3, ex3⟩, ⟨tz3, ez3⟩, hs⟩, ht⟩
    dsimp only at *
    unfold low.portable.curve25519.curve25519_x25519_loop.body
    have hl : k.val.length = 4 := k.property
    split
    · step as ⟨pos1, hpos⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨b, hb⟩
      have hbit : b.val = ((wordsNat k.val).testBit pos1.val).toNat := by
        rw [testBit_words _ hl _ (by scalar_tac), Nat.toNat_testBit, hb, UScalar.cast_val_eq, hi4,
          UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hi3,
          Nat.shiftRight_eq_div_pow, hi1, hi2, ← hi, getElem!_pos k.val i.val (by scalar_tac),
          UScalarTy.numBits]
        omega
      have hx : (swap ^^^ b).val = (t.swap ^^ (wordsNat k.val).testBit pos1.val).toNat := by
        rw [UScalar.val_xor, hs, hbit]
        cases t.swap <;> cases (wordsNat k.val).testBit pos1.val <;> rfl
      have hlt : (swap ^^^ b).val < 2 := hx ▸ Bool.toNat_lt _
      have hsw : (swap ^^^ b).val = 1 ↔ (t.swap ^^ (wordsNat k.val).testBit pos1.val) = true := by
        rw [hx, Bool.toNat_eq_one]
      rw [show pos.val = pos1.val + 1 by omega, XZ.ladderLoop] at ht
      generalize (wordsNat k.val).testBit pos1.val = kt at *
      simp only [lift, bind_ok]
      step as ⟨x21, x31, hx21, hx31⟩
      step as ⟨z21, z31, hz21, hz31⟩
      simp only [hsw] at hx21 hx31 hz21 hz31
      obtain ⟨P, Q, hPQ⟩ : ∃ P Q, XZ.cswap (t.swap ^^ kt) t.R₀ t.R₁ = (P, Q) := ⟨_, _, rfl⟩
      have ⟨⟨ax, ex⟩, ⟨az, ez⟩, ⟨bx, fx⟩, ⟨bz, fz⟩⟩ : (Tight x21 ∧ fe x21 = P.U) ∧
          (Tight z21 ∧ fe z21 = P.W) ∧ (Tight x31 ∧ fe x31 = Q.U) ∧ (Tight z31 ∧ fe z31 = Q.W) := by
        subst hx21 hx31 hz21 hz31
        unfold XZ.cswap at hPQ
        split at hPQ <;> rename_i h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPQ <;>
          simp only [h, Bool.false_eq_true, ↓reduceIte]
        · exact ⟨⟨tx3, ex3⟩, ⟨tz3, ez3⟩, ⟨tx2, ex2⟩, ⟨tz2, ez2⟩⟩
        · exact ⟨⟨tx2, ex2⟩, ⟨tz2, ez2⟩, ⟨tx3, ex3⟩, ⟨tz3, ez3⟩⟩
      clear hx21 hx31 hz21 hz31
      step as ⟨d, _, hd⟩
      step as ⟨b1, _, hb1⟩
      step as ⟨a, _, ha⟩
      step as ⟨c, _, hc⟩
      step as ⟨da, _, hda⟩
      step as ⟨cb, _, hcb⟩
      step as ⟨bb, _, hbb⟩
      step as ⟨aa, _, haa⟩
      step as ⟨s1, _, hs1⟩
      step as ⟨x32, tx32, hx32⟩
      step as ⟨s2, _, hs2⟩
      step as ⟨s3, ts3, hs3⟩
      step with mul_spec _ _ h1.loose ts3.loose as ⟨z32, tz32, hz32⟩
      step as ⟨x22, tx22, hx22⟩
      step as ⟨e, _, he⟩
      step as ⟨e24, _, he24⟩
      step as ⟨s4, _, hs4⟩
      step as ⟨z22, tz22, hz22⟩
      refine ⟨by omega, ⟨_, ⟨⟨tx22, ?_⟩, ⟨tz22, ?_⟩, ⟨tx32, ?_⟩, ⟨tz32, ?_⟩, hbit⟩, ht⟩, by omega⟩
      · simp only [XZ.ladderStep, XZ.dbl, *]
      · simp only [XZ.ladderStep, XZ.dbl, *]
        ring
      · simp only [XZ.ladderStep, XZ.add, *]
      · simp only [XZ.ladderStep, XZ.add, *]
    · obtain h : pos.val = 0 := by scalar_tac
      rw [h, XZ.ladderLoop] at ht
      subst ht
      simp only [WP.spec_ok]
      exact ⟨⟨tx2, ex2⟩, ⟨tz2, ez2⟩, ⟨tx3, ex3⟩, ⟨tz3, ez3⟩, hs⟩
  · exact ⟨rfl, by simp, s0, h0, rfl⟩

/-- `curve25519_x25519` is RFC 7748's `X25519`. -/
@[step]
theorem x25519_spec (res k u : Std.Array U64 4#usize) :
    low.portable.curve25519.curve25519_x25519 res k u ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat k.val) (wordsNat u.val) ⦄ := by
  unfold low.portable.curve25519.curve25519_x25519
  step as ⟨k', hk⟩
  step as ⟨x1, t1, e1⟩
  step as ⟨x2, t2, e2⟩
  step with x25519_loop_spec k' x1 x2 low.portable.curve25519.ZERO x1 x2 t1 ⟨⟨1, 0⟩, ⟨fe x1, 1⟩, false⟩
    ⟨⟨t2, e2⟩, ⟨zero_tight, fe_zero⟩, ⟨t1, rfl⟩, ⟨t2, e2⟩, rfl⟩
    as ⟨x21, z2, x3, z3, swap, hs⟩
  generalize ht : montgomery.XZ.ladderLoop 121665 (fe x1) (wordsNat k'.val) 255 _ = t at hs
  obtain ⟨⟨tx2, ex2⟩, ⟨tz2, ez2⟩, ⟨tx3, ex3⟩, ⟨tz3, ez3⟩, hs⟩ := hs
  have hlt : swap.val < 2 := hs ▸ Bool.toNat_lt _
  have hsw : swap.val = 1 ↔ t.swap = true := by rw [hs, Bool.toNat_eq_one]
  step as ⟨x22, _, hx, _⟩
  step as ⟨z21, _, hz, _⟩
  simp only [hsw] at hx hz
  obtain ⟨P, hP⟩ : ∃ P, montgomery.XZ.ladderXZ 121665 255 (wordsNat k'.val) (fe x1) = P := ⟨_, rfl⟩
  have ⟨⟨ax, ex⟩, az, ez⟩ : (Tight x22 ∧ fe x22 = P.U) ∧ Tight z21 ∧ fe z21 = P.W := by
    rw [montgomery.XZ.ladderXZ, ht] at hP
    unfold montgomery.XZ.cswap at hP
    subst hx hz hP
    split
    · exact ⟨⟨tx3, ex3⟩, tz3, ez3⟩
    · exact ⟨⟨tx2, ex2⟩, tz2, ez2⟩
  step as ⟨zi, _, hzi⟩
  step as ⟨r, _, hr⟩
  step as ⟨w, hw⟩
  rw [hw, rfcx25519_eq_ladder, hr, hzi, ex, ez, montgomery.XZ.ladder, ← hk, ← e1, hP, montgomery.XZ.toU,
    div_eq_mul_inv]

/-! ## The base point -/

/-- `curve25519_x25519base` is RFC 7748's `X25519` on its base point. -/
@[step]
theorem x25519base_spec (res k : Std.Array U64 4#usize) :
    low.portable.curve25519.curve25519_x25519base res k ⦃ r => wordsNat r.val = rfcx25519 (wordsNat k.val) 9 ⦄ := by
  unfold low.portable.curve25519.curve25519_x25519base
  step as ⟨a, ha⟩
  have hlt : wordsNat a.val < 2 ^ 255 := ha ▸ montgomery.clamp_lt _
  step as ⟨p, hp⟩
  obtain ⟨hx, hy, hz, ht, hZ, eX, eY, eT⟩ := hp
  step as ⟨n, _, hn⟩
  step as ⟨d', _, hd'⟩
  step as ⟨d, _, hd⟩
  step as ⟨i, ti, hi⟩
  have ti' := ti.loose
  step as ⟨u, _, hu⟩
  step as ⟨w, hw⟩
  rw [hw, rfcx25519_base, hu, hi, hd, hd', hn, eY, ← ha]
  congr 1
  rw [← mul_one_add, ← mul_one_sub, ← div_eq_mul_inv, mul_div_mul_left _ _ hZ]

end rind.portable
