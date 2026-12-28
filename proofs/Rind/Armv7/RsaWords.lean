module
public import Rind.Armv7.Bignum
public import Rind.Armv7.CtEqual
public import Rind.Armv7.Limbs
public import Rind.Armv7.LimbMont
public import Rind.Armv7.LimbWords
public import Rind.Armv7.RsaWindow
public import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.armv7.rsa

/-!
# The word routines RSA's private key runs on armv7

`low::generic::bignum` and `low::generic::mont` stand where x86_64 and
aarch64 run s2n-bignum. Each theorem here states what those targets state of
the routine of the same name, for the Rust Aeneas translates with 32-bit
pointers, so the proofs above them are shared. They rest on no axiom beyond
Lean's own, and state results, not timing.
-/

namespace rind.armv7

/-! ## `bignum_eq` on words of any lengths

`PosInt::equals` compares integers of different widths, where
`bignum_eq_spec` takes equal ones. -/

private def pad (l : List U64) (n : Nat) : List U64 := l ++ List.replicate (n - l.length) 0#u64

private theorem pad_length (l : List U64) (n : Nat) (h : l.length ≤ n) : (pad l n).length = n := by
  simp only [pad, List.length_append, List.length_replicate]; omega

private theorem pad_value (l : List U64) (n : Nat) : wordsNat (pad l n) = wordsNat l := by
  rw [pad, wordsNat_append, rind.spec.rsa.wordsNat_replicate_zero, mul_zero, add_zero]

private theorem pad_get (l : List U64) (n j : Nat) (hj : j < n) : (pad l n)[j]? = some (l[j]?.getD 0#u64) := by
  unfold pad
  rcases Nat.lt_or_ge j l.length with h | h
  · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h, Option.getD_some]
  · rw [List.getElem?_append_right h, List.getElem?_replicate, List.getElem?_eq_none h, Option.getD_none]
    simp only [ite_eq_left_iff]
    omega

/-- `bignum_eq`'s `word`: the `i`th word of `x`, or zero past its end. -/
private theorem word_eq (x : Slice U64) (i : Usize) :
    low.portable.bignum_eq.word x i = ok (x.val[i.val]?.getD 0#u64) := by
  simp only [low.portable.bignum_eq.word, core.slice.Slice.get, core.slice.index.Usize.get, bind_ok,
    Slice.getElem?_Usize_eq]
  cases x.val[i.val]? <;> rfl

private theorem eq_loop_any (x y : Slice U64) (n : Usize) :
    low.portable.bignum_eq.bignum_eq_loop { start := 0#usize, «end» := n } x y 0#u64 ⦃ d =>
      d = 0#u64 ↔ ∀ j < n.val, x.val[j]?.getD 0#u64 = y.val[j]?.getD 0#u64 ⦄ := by
  unfold low.portable.bignum_eq.bignum_eq_loop
  apply rind.Loop.range_loop n.val
    (fun i (d : U64) => d = 0#u64 ↔ ∀ j < i, x.val[j]?.getD 0#u64 = y.val[j]?.getD 0#u64)
    _ ?_ _ _ rfl (by simp) (by simp)
  rintro it d he hs hd
  simp only [low.portable.bignum_eq.bignum_eq_loop.body]
  step as ⟨op, it', hop, hend⟩
  cases op with
  | none =>
    have heq : it.start.val = n.val := by split at hop <;> simp at hop <;> omega
    simp only [WP.spec_ok]
    rw [heq] at hd; exact hd
  | some i =>
    have hlt : it.start.val < it.end.val := by by_contra hc; simp [hc] at hop
    simp only [hlt, ite_true, Option.some.injEq] at hop
    obtain ⟨hi, hstep⟩ := hop
    subst i
    simp only [word_eq, bind_ok, lift, WP.spec_ok]
    refine ⟨by rw [hend]; exact he, hstep, by omega, ?_⟩
    rw [hstep, or_xor_eq_zero, hd]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h1 j hj
      · exact h2
    · intro h
      exact ⟨fun j hj => h j (by omega), h _ (by omega)⟩

/-- `bignum_eq` compares the values of `x` and `y`, whatever their lengths. -/
theorem bignum_eq_any_spec (x y : Slice U64) :
    low.portable.bignum_eq.bignum_eq x y ⦃ b => b = decide (wordsNat x.val = wordsNat y.val) ⦄ := by
  unfold low.portable.bignum_eq.bignum_eq
  simp only [lift, bind_ok]
  have hmax : (core.cmp.impls.OrdUsize.max (Slice.len x) (Slice.len y)).val = max x.length y.length := by simp
  step with eq_loop_any x y (core.cmp.impls.OrdUsize.max (Slice.len x) (Slice.len y)) as ⟨d, hd⟩
  rw [hmax] at hd
  step as ⟨z, hz⟩
  simp only [low.ct.flag, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64,
    lift, bind_ok, WP.spec_ok]
  have hz1 : z &&& 1#u64 = 1#u64 ↔ d = 0#u64 := by
    have hd0 : d = 0#u64 ↔ d.val = 0 :=
      ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    rw [hd0]
    by_cases h0 : d.val = 0
    · have : z = 1#u64 := UScalar.eq_of_val_eq (by simp [hz, h0])
      simp [this, h0]; decide
    · have : z = 0#u64 := UScalar.eq_of_val_eq (by simp [hz, h0])
      simp [this, h0]
  have hxl : x.val.length ≤ max x.length y.length := le_max_left _ _
  have hyl : y.val.length ≤ max x.length y.length := le_max_right _ _
  rw [decide_eq_decide, hz1, hd, ← pad_value x.val (max x.length y.length),
    ← pad_value y.val (max x.length y.length),
    wordsNat_inj _ _ ((pad_length _ _ hxl).trans (pad_length _ _ hyl).symm)]
  constructor
  · intro h
    apply List.ext_getElem?
    intro j
    by_cases hj : j < max x.length y.length
    · rw [pad_get _ _ _ hj, pad_get _ _ _ hj, h j hj]
    · rw [List.getElem?_eq_none (by rw [pad_length _ _ hxl]; omega),
        List.getElem?_eq_none (by rw [pad_length _ _ hyl]; omega)]
  · intro h j hj
    have := congrArg (·[j]?) h
    simp only [pad_get _ _ _ hj, Option.some.injEq] at this
    exact this

/-! ## Bits and masks -/

private theorem opaque_eq (x : U64) : low.ct.opaque U64.Insts.RindLowCtOpaque x = ok x := by
  simp only [low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]

private theorem top_bit (x : BitVec 64) : x >>> (63 : Nat) = if x.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  have := x.isLt
  split <;> simp_all only [BitVec.toNat_ofNat, decide_eq_true_eq, not_le] <;> omega

private theorem carry_bit (x y c : BitVec 64) (hc : c.toNat ≤ 1) :
    (((x &&& y) ||| ((x ||| y) &&& ~~~(x + y + c))) >>> (63 : Nat)) =
      if 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat then 1#64 else 0#64 := by
  rw [top_bit, BitVec.msb_or, BitVec.msb_and, BitVec.msb_and, BitVec.msb_or, BitVec.msb_not]
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.msb_eq_decide, BitVec.toNat_add, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  split_ifs <;> first | rfl | omega

/-- The top-bit formula for the carry out of two words' sum. -/
theorem word_carry_val (x y h : U64)
    (hh : h.bv = ((x.bv &&& y.bv) ||| ((x.bv ||| y.bv) &&& ~~~(x.bv + y.bv))) >>> (63 : Nat)) :
    h.val = if 2 ^ 64 ≤ x.val + y.val then 1 else 0 := by
  have h0 := carry_bit x.bv y.bv 0#64 (by simp)
  rw [BitVec.add_zero] at h0
  have h1 := congrArg BitVec.toNat (hh.trans h0)
  change h.val = _ at h1
  rw [h1]
  change (if 2 ^ 64 ≤ x.val + y.val + 0 then 1#64 else 0#64).toNat = _
  rw [Nat.add_zero]
  split <;> rfl

/-- The top-bit formula returns the carry out of one word. -/
@[step]
theorem bignum_add_carry_spec (x y c : U64) (hc : c.val ≤ 1) :
    low.generic.bignum.add_carry x y c ⦃ r =>
      r.2.val ≤ 1 ∧ x.val + y.val + c.val = r.1.val + 2 ^ 64 * r.2.val ⦄ := by
  simp only [low.generic.bignum.add_carry, lift, bind_ok, opaque_eq]
  step as ⟨hi, _, hhi⟩
  have hh : hi.bv = if 2 ^ 64 ≤ x.val + y.val + c.val then 1#64 else 0#64 :=
    hhi.trans (carry_bit x.bv y.bv c.bv hc)
  have hx : x.val < 2 ^ 64 := x.hBounds
  have hy : y.val < 2 ^ 64 := y.hBounds
  have hval : hi.val = if 2 ^ 64 ≤ x.val + y.val + c.val then 1 else 0 := by
    have h := congrArg BitVec.toNat hh
    change hi.val = _ at h
    rw [h]
    split <;> rfl
  simp only [core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits, hval]
  split <;> omega

/-- The mask of a bit keeps a word or clears it. -/
@[step]
theorem bignum_mask_spec (b : U64) (hb : b.val ≤ 1) :
    low.generic.bignum.mask b ⦃ m => ∀ y : U64, (y &&& m).val = b.val * y.val ⦄ := by
  simp only [low.generic.bignum.mask, lift, bind_ok, opaque_eq, WP.spec_ok]
  intro y
  have hm : (core.num.U64.wrapping_sub 0#u64 b).val = if b.val = 1 then 2 ^ 64 - 1 else 0 := by
    simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits]
    rcases (by omega : b.val = 0 ∨ b.val = 1) with h | h <;> simp [h]
  have hy : y.val < 2 ^ 64 := y.hBounds
  rw [UScalar.val_and, hm]
  rcases (by omega : b.val = 0 ∨ b.val = 1) with h | h
  · simp [h]
  · rw [h, ite_eq_left rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy, one_mul]

private theorem nonzero_bit (x : BitVec 64) :
    ((x ||| -x) >>> (63 : Nat)) = if x.toNat = 0 then 0#64 else 1#64 := by
  rw [top_bit, BitVec.msb_or]
  have hx := x.isLt
  simp only [BitVec.msb_eq_decide, BitVec.toNat_neg, Bool.or_eq_true, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

@[step]
theorem bignum_nonzero_spec (x : U64) :
    low.generic.bignum.nonzero x ⦃ r => r.val = if x.val = 0 then 0 else 1 ⦄ := by
  simp only [low.generic.bignum.nonzero, core.num.U64.wrapping_neg, lift, bind_ok, opaque_eq]
  step as ⟨hi, _, hhi⟩
  have hh : hi.bv = if x.val = 0 then 0#64 else 1#64 := hhi.trans (nonzero_bit x.bv)
  have h := congrArg BitVec.toNat hh
  change hi.val = _ at h
  rw [h]
  split <;> rfl

@[step]
theorem bignum_select_spec (b x y : U64) (hb : b.val ≤ 1) :
    low.generic.bignum.select b x y ⦃ r => r = if b.val = 1 then x else y ⦄ := by
  simp only [low.generic.bignum.select, lift, bind_ok]
  step as ⟨m, hm⟩
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_xor, hm, UScalar.val_xor]
  rcases (by omega : b.val = 0 ∨ b.val = 1) with h | h
  · simp [h]
  · rw [h, ite_eq_left rfl, one_mul, Nat.xor_comm x.val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! ## Loops over words -/

/-- Splits a counted loop's step: the range is done, or yields its start. -/
macro "word_next " it:ident n:term:max hn:ident hi:ident hstep:ident heq:ident : tactic =>
  `(tactic| (
    step as ⟨op, it', hop, hend⟩
    cases op
    case' none =>
      have $heq : ($it).start.val = $n := by split at hop <;> simp at hop <;> omega
      simp only [WP.spec_ok]
    case' some i =>
      have hlt : ($it).start.val < ($it).end.val := by by_contra hc; simp [hc] at hop
      simp only [hlt, ite_true, Option.some.injEq] at hop
      obtain ⟨hi, $hstep⟩ := hop
      subst i
      have $hn : it'.end.val = $n := by rw [hend]; assumption
      have $hi : ($it).start.val < $n := by omega
      skip
    rotate_left ))

private theorem take_set_step (z : Slice U64) (i : Usize) (v : U64) (hi : i.val < z.length) :
    wordsNat ((z.set i v).val.take (i.val + 1)) = wordsNat (z.val.take i.val) + 2 ^ (64 * i.val) * v.val := by
  have hl : z.val.length = z.length := rfl
  rw [Slice.set_val_eq, limb32.take_set_succ' _ _ _ (by omega), wordsNat_append, wordsNat_cons, wordsNat_nil,
    List.length_take, Nat.min_eq_left (by omega)]
  ring

private theorem read (s : Slice U64) (i : Nat) (h : i < s.val.length) : s.val[i] = s.val[i]! := by
  rw [getElem!_pos]

/-- `bignum_add`: the sum truncated to `z`'s width, and its carry. -/
@[step]
theorem bignum_add_spec (z x y : Slice U64) :
    low.generic.bignum.bignum_add z x y ⦃ r =>
      r.2.length = z.length ∧
        wordsNat r.2.val = (wordsNat x.val + wordsNat y.val) % 2 ^ (64 * z.length) ∧
        2 ^ (64 * z.length) * r.1.val + wordsNat r.2.val =
          wordsNat x.val % 2 ^ (64 * z.length) + wordsNat y.val % 2 ^ (64 * z.length) ⦄ := by
  unfold low.generic.bignum.bignum_add low.generic.bignum.bignum_add_loop
  simp only [opaque_eq, bind_ok]
  apply WP.spec_bind (rind.Loop.range_loop z.length
    (fun i (s : Slice U64 × U64) => s.1.length = z.length ∧ s.2.val ≤ 1 ∧
      2 ^ (64 * i) * s.2.val + wordsNat (s.1.val.take i) = wordsNat (x.val.take i) + wordsNat (y.val.take i))
    _ ?_ _ (z, 0#u64) (by simp) (by simp) (by simp [wordsNat_nil]))
  · rintro ⟨r, c⟩ ⟨hl, hc, h⟩
    simp only at hl hc h
    rw [List.take_of_length_le (show r.val.length ≤ z.length from hl.le), wordsNat_take_mod, wordsNat_take_mod] at h
    have hr := wordsNat_lt' r.val
    rw [show r.val.length = z.length from hl] at hr
    show WP.spec (ok (c, r)) _
    simp only [WP.spec_ok]
    refine ⟨hl, ?_, h⟩
    rw [Nat.add_mod, ← h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rintro it ⟨s, c⟩ he hs ⟨hl, hc, h⟩
    simp only at hl hc h
    simp only [low.generic.bignum.bignum_add_loop.body]
    word_next it z.length hnext hlt hstep heq
    · rw [heq] at h; exact ⟨hl, hc, h⟩
    · step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨d, c', hc', hd⟩
      step as ⟨s', hs'⟩
      rw [hstep]
      refine ⟨hnext, rfl, hlt, by simp [hs', hl], hc', ?_⟩
      rw [hs', take_set_step _ _ _ (by omega), wordsNat_take_succ_word, wordsNat_take_succ_word, ← hu, ← hv,
        show 64 * (it.start.val + 1) = 64 * it.start.val + 64 by ring, pow_add]
      linear_combination h - 2 ^ (64 * it.start.val) * hd

/-- How many words `n` fills. -/
private theorem size_words {n i : Nat} (h1 : 2 ^ (64 * i) ≤ n) (h2 : n < 2 ^ (64 * (i + 1))) :
    (n.size + 63) / 64 = i + 1 := by
  have a := Nat.lt_size.mpr h1
  have b := Nat.size_le.mpr h2
  omega

/-- `bignum_digitsize`: the words up to the highest that is not zero. -/
@[step]
theorem bignum_digitsize_spec (x : Slice U64) :
    low.generic.bignum.bignum_digitsize x ⦃ r => r.val = ((wordsNat x.val).size + 63) / 64 % 2 ^ 64 ⦄ := by
  unfold low.generic.bignum.bignum_digitsize low.generic.bignum.bignum_digitsize_loop
  have hx : x.length ≤ Usize.max := x.property
  have hmax : Usize.max < 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  apply WP.spec_bind (rind.Loop.range_loop x.length
    (fun i (d : U64) => d.val ≤ i ∧ d.val = ((wordsNat (x.val.take i)).size + 63) / 64)
    _ ?_ _ 0#u64 (by simp) (by simp) (by simp [wordsNat_nil]))
  · rintro d ⟨hd, h⟩
    rw [List.take_of_length_le (show x.val.length ≤ x.length from le_rfl)] at h
    simp only [WP.spec_ok]
    rw [← h, Nat.mod_eq_of_lt (by omega)]
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  · rintro it d he hs ⟨hd, h⟩
    simp only [low.generic.bignum.bignum_digitsize_loop.body]
    word_next it x.length hnext hlt hstep heq
    · rw [heq] at hd h; exact ⟨hd, h⟩
    · step as ⟨u, hu⟩
      step as ⟨b, hb⟩
      step as ⟨k, hk⟩
      have hk' : k.val = it.start.val := by
        rw [hk, UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (show it.start.val < 2 ^ 64 by omega)
      step as ⟨k1, hk1⟩
      step with bignum_select_spec b k1 d (by rw [hb]; split <;> omega) as ⟨d', hd'⟩
      have hu' : x.val[it.start.val]!.val = u.val := by rw [hu, ← getElem!_pos]
      have hlow := wordsNat_lt' (x.val.take it.start.val)
      rw [List.length_take, Nat.min_eq_left (show it.start.val ≤ x.val.length from hs)] at hlow
      have hlt64 : u.val < 2 ^ 64 := u.hBounds
      refine ⟨hnext, hstep, hlt, ?_, ?_⟩
      · rw [hd', hstep]; split <;> omega
      · rw [hd', hstep, wordsNat_take_succ' _ _ hlt, hu']
        by_cases hz : u.val = 0
        · rw [hb, ite_eq_left hz, ite_eq_right (by decide), hz, mul_zero, add_zero]; exact h
        · rw [hb, ite_eq_right hz, ite_eq_left rfl, size_words (i := it.start.val), hk1, hk']
          · exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_left _ _)
          · rw [show 64 * (it.start.val + 1) = 64 * it.start.val + 64 by ring, pow_add]
            have : 2 ^ (64 * it.start.val) * (u.val + 1) ≤ 2 ^ (64 * it.start.val) * 2 ^ 64 :=
              Nat.mul_le_mul_left _ hlt64
            rw [mul_add, mul_one] at this
            omega

/-! ## Masked sums and differences -/

/-- What a mask of the bit `b` does to a word. -/
def Keeps (keep : U64) (b : Nat) : Prop := ∀ y : U64, (y &&& keep).val = b * y.val

private theorem keeps_max : Keeps core.num.U64.MAX 1 := by
  intro y
  have hy : y.val < 2 ^ 64 := y.hBounds
  have hm : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    simp [core.num.U64.MAX, U64.rMax]
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy, one_mul]

/-- A loop that overwrites `x0` in place has reached word `i`. -/
private def Rest (x0 : Slice U64) (i : Nat) (s : Slice U64) : Prop :=
  s.length = x0.length ∧ ∀ j, i ≤ j → s.val[j]! = x0.val[j]!

private theorem Rest.next {x0 s : Slice U64} {i : Usize} (h : Rest x0 i.val s) (v : U64) :
    Rest x0 (i.val + 1) (s.set i v) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [Slice.set_val_eq, limb32.getElem!_set_ne' _ _ _ _ (by omega), h.2 j (by omega)]

@[step]
theorem add_masked_spec (x y : Slice U64) (keep : U64) (b : Nat) (hb : b ≤ 1) (hk : Keeps keep b)
    (hy : y.length = x.length) :
    low.generic.bignum.add_masked x y keep ⦃ r =>
      r.2.length = x.length ∧ r.1.val ≤ 1 ∧
        2 ^ (64 * x.length) * r.1.val + wordsNat r.2.val = wordsNat x.val + b * wordsNat y.val ⦄ := by
  unfold low.generic.bignum.add_masked low.generic.bignum.add_masked_loop
  simp only [opaque_eq, bind_ok]
  step as ⟨y1, hy1, hy1l⟩
  rw [show (Slice.len x).val = x.length by simp, List.slice, List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (show y.val.length ≤ x.length from hy.le)] at hy1
  apply WP.spec_bind (rind.Loop.range_loop x.length
    (fun i (s : Slice U64 × U64) => Rest x i s.1 ∧ s.2.val ≤ 1 ∧
      2 ^ (64 * i) * s.2.val + wordsNat (s.1.val.take i) = wordsNat (x.val.take i) + b * wordsNat (y.val.take i))
    _ ?_ _ (x, 0#u64) (by simp) (by simp) ⟨⟨rfl, fun _ _ => rfl⟩, by simp, by simp [wordsNat_nil]⟩)
  · rintro ⟨r, c⟩ ⟨⟨hl, -⟩, hc, h⟩
    simp only at hl hc h
    rw [List.take_of_length_le (show r.val.length ≤ x.length from hl.le),
      List.take_of_length_le (show x.val.length ≤ x.length from le_rfl),
      List.take_of_length_le (show y.val.length ≤ x.length from hy.le)] at h
    show WP.spec (ok (c, r)) _
    simp only [WP.spec_ok]
    exact ⟨hl, hc, h⟩
  · rintro it ⟨s, c⟩ he hs ⟨hr, hc, h⟩
    simp only at hr hc h
    have hl := hr.1
    simp only [low.generic.bignum.add_masked_loop.body]
    word_next it x.length hnext hlt hstep heq
    · rw [heq] at h hr; exact ⟨hr, hc, h⟩
    · step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      simp only [lift, bind_ok]
      step as ⟨d, c', hc', hd⟩
      step as ⟨s', hs'⟩
      have hu' : x.val[it.start.val]!.val = u.val := by
        rw [← hr.2 _ le_rfl, hu, ← getElem!_pos]
      have hv' : y.val[it.start.val]!.val = v.val := by rw [hv, ← getElem!_pos, hy1]
      rw [hstep, hs']
      refine ⟨hnext, rfl, hlt, hr.next d, hc', ?_⟩
      rw [take_set_step _ _ _ (by omega), wordsNat_take_succ' _ _ hlt,
        wordsNat_take_succ' _ _ (by simp only [Slice.length] at hy hlt; omega), hu', hv',
        show 64 * (it.start.val + 1) = 64 * it.start.val + 64 by ring, pow_add]
      rw [hk v] at hd
      linear_combination h - 2 ^ (64 * it.start.val) * hd

@[step]
theorem sub_masked_spec (x y : Slice U64) (keep : U64) (b : Nat) (hb : b ≤ 1) (hk : Keeps keep b)
    (hy : y.length = x.length) :
    low.generic.bignum.sub_masked x y keep ⦃ r =>
      r.2.length = x.length ∧ r.1.val ≤ 1 ∧
        (wordsNat r.2.val : Int) - 2 ^ (64 * x.length) * r.1.val = wordsNat x.val - b * wordsNat y.val ⦄ := by
  unfold low.generic.bignum.sub_masked low.generic.bignum.sub_masked_loop
  simp only [opaque_eq, bind_ok]
  step as ⟨y1, hy1, hy1l⟩
  rw [show (Slice.len x).val = x.length by simp, List.slice, List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (show y.val.length ≤ x.length from hy.le)] at hy1
  apply WP.spec_bind (rind.Loop.range_loop x.length
    (fun i (s : Slice U64 × U64) => Rest x i s.1 ∧ s.2.val ≤ 1 ∧
      (wordsNat (s.1.val.take i) : Int) - 2 ^ (64 * i) * s.2.val =
        wordsNat (x.val.take i) - b * wordsNat (y.val.take i))
    _ ?_ _ (x, 0#u64) (by simp) (by simp) ⟨⟨rfl, fun _ _ => rfl⟩, by simp, by simp [wordsNat_nil]⟩)
  · rintro ⟨r, c⟩ ⟨⟨hl, -⟩, hc, h⟩
    simp only at hl hc h
    rw [List.take_of_length_le (show r.val.length ≤ x.length from hl.le),
      List.take_of_length_le (show x.val.length ≤ x.length from le_rfl),
      List.take_of_length_le (show y.val.length ≤ x.length from hy.le)] at h
    show WP.spec (ok (c, r)) _
    simp only [WP.spec_ok]
    exact ⟨hl, hc, h⟩
  · rintro it ⟨s, c⟩ he hs ⟨hr, hc, h⟩
    simp only at hr hc h
    have hl := hr.1
    simp only [low.generic.bignum.sub_masked_loop.body]
    word_next it x.length hnext hlt hstep heq
    · rw [heq] at h hr; exact ⟨hr, hc, h⟩
    · step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      simp only [lift, bind_ok]
      step as ⟨d, c', hc', hd⟩
      step as ⟨s', hs'⟩
      have hu' : x.val[it.start.val]!.val = u.val := by
        rw [← hr.2 _ le_rfl, hu, ← getElem!_pos]
      have hv' : y.val[it.start.val]!.val = v.val := by rw [hv, ← getElem!_pos, hy1]
      rw [hstep, hs']
      refine ⟨hnext, rfl, hlt, hr.next d, hc', ?_⟩
      rw [take_set_step _ _ _ (by omega), wordsNat_take_succ' _ _ hlt,
        wordsNat_take_succ' _ _ (by simp only [Slice.length] at hy hlt; omega), hu', hv',
        show 64 * (it.start.val + 1) = 64 * it.start.val + 64 by ring, pow_add]
      rw [hk v] at hd
      push_cast at hd ⊢
      linear_combination h - 2 ^ (64 * it.start.val) * hd

/-- `bignum_modsub`: `x - y` modulo `m`, for `x` and `y` below `m`. -/
@[step]
theorem bignum_modsub_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.generic.bignum.bignum_modsub z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % wordsNat m.val ⦄ := by
  unfold low.generic.bignum.bignum_modsub low.generic.bignum.mod_sub_masked
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 z x hx.symm as ⟨z1, hz1⟩
  subst z1
  step with sub_masked_spec x y core.num.U64.MAX 1 le_rfl keeps_max (by omega) as ⟨bw, d, hdl, hbw, hd⟩
  step with bignum_mask_spec bw hbw as ⟨keep, hkeep⟩
  step with add_masked_spec d m keep bw.val hbw hkeep (by omega) as ⟨c, r, hrl, hc, hr⟩
  refine ⟨by omega, ?_⟩
  have hdlt := wordsNat_lt' d.val
  have hrlt := wordsNat_lt' r.val
  have hmlt := wordsNat_lt' m.val
  rw [show d.val.length = x.length from hdl] at hdlt
  rw [show r.val.length = x.length from hrl.trans hdl] at hrlt
  rw [show m.val.length = x.length from hm.trans hx.symm] at hmlt
  rw [hdl] at hr
  rw [Nat.cast_one, one_mul, show (2 : Int) ^ (64 * x.length) = ((2 ^ (64 * x.length) : Nat) : Int) by push_cast; rfl] at hd
  generalize 2 ^ (64 * x.length) = K at *
  rcases (by omega : bw.val = 0 ∨ bw.val = 1) with h0 | h0 <;> rw [h0] at hd hr <;>
    rcases (by omega : c.val = 0 ∨ c.val = 1) with h1 | h1 <;> rw [h1] at hr <;>
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_mul, one_mul, sub_zero, add_zero, zero_add]
      at hd hr
  · rw [← hd, hr, Int.emod_eq_of_lt (by omega) (by omega)]
  · omega
  · omega
  · have e : (wordsNat r.val : Int) = (wordsNat x.val : Int) - wordsNat y.val + wordsNat m.val := by omega
    rw [e, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

/-! ## The masked table lookup -/

private theorem row_loop_spec (z entry : Slice U64) (keep : U64) (b : Nat) (hk : Keeps keep b) (w : Usize)
    (hz : z.length = w.val) (he : entry.length = w.val) :
    low.generic.bignum.bignum_copy_row_from_table_loop0_loop0 { start := 0#usize, «end» := w } z entry keep
      ⦃ r => r.length = w.val ∧
        ∀ j < w.val, r.val[j]!.val = z.val[j]!.val ||| b * entry.val[j]!.val ⦄ := by
  unfold low.generic.bignum.bignum_copy_row_from_table_loop0_loop0
  apply WP.spec_mono (rind.Loop.range_loop w.val
    (fun i (s : Slice U64) => Rest z i s ∧ ∀ j < i, s.val[j]!.val = z.val[j]!.val ||| b * entry.val[j]!.val)
    _ ?_ _ z rfl (by simp) ⟨⟨rfl, fun _ _ => rfl⟩, by simp⟩)
  · rintro r ⟨⟨hl, -⟩, h⟩
    exact ⟨hl.trans hz, h⟩
  · rintro it s hen hs ⟨hr, h⟩
    have hl := hr.1
    simp only [low.generic.bignum.bignum_copy_row_from_table_loop0_loop0.body]
    word_next it w.val hnext hlt hstep heq
    · rw [heq] at h hr; exact ⟨hr, h⟩
    · step as ⟨u, hu⟩
      simp only [lift, bind_ok]
      step as ⟨v, hv⟩
      step as ⟨s', hs'⟩
      rw [hstep, hs']
      refine ⟨hnext, rfl, hlt, hr.next _, fun j hj => ?_⟩
      have hsl : it.start.val < s.val.length := by simp only [Slice.length] at hl hz; omega
      by_cases hji : j = it.start.val
      · subst hji
        rw [Slice.set_val_eq, rind.Loop.getElem!_set_self _ _ _ hsl, UScalar.val_or, hk u, hv, read, hr.2 _ le_rfl,
          hu, read]
      · rw [Slice.set_val_eq, limb32.getElem!_set_ne' _ _ _ _ (by omega)]
        exact h j (by omega)

/-- `bignum_copy_row_from_table` reads every row and returns the one at
`index`. This states the row, not that every row was read. -/
theorem copy_row_spec (z table : Slice U64) (width index : U64)
    (hz : z.length = width.val) (ht : table.length = 32 * width.val) (hi : index.val < 32) :
    low.generic.bignum.bignum_copy_row_from_table z table 32#u64 width index ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = wordsNat (rowOf table.val width.val index.val) ⦄ := by
  unfold low.generic.bignum.bignum_copy_row_from_table
  have hzm : z.length ≤ Usize.max := z.property
  have htm : table.length ≤ Usize.max := table.property
  step with UScalar.cast_inBounds_spec .Usize width (by scalar_tac) as ⟨w, hw⟩
  step as ⟨z1, back, _, hpl, hback⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU64 z1 0#u64 (by simp [WP.spec_ok]) as ⟨z2, hz2l, hz2⟩
  step with UScalar.cast_inBounds_spec .Usize 32#u64 (by scalar_tac) as ⟨h, hh⟩
  have hh' : h.val = 32 := hh
  have hz2l' : z2.length = w.val := by omega
  have key : low.generic.bignum.bignum_copy_row_from_table_loop0 { start := 0#usize, «end» := h }
      table index w z2 ⦃ r => r.length = w.val ∧
        ∀ j < w.val, r.val[j]!.val = table.val[index.val * w.val + j]!.val ⦄ := by
    unfold low.generic.bignum.bignum_copy_row_from_table_loop0
    apply WP.spec_mono (rind.Loop.range_loop 32
      (fun i (s : Slice U64) => s.length = w.val ∧ ∀ j < w.val,
        s.val[j]!.val = if index.val < i then table.val[index.val * w.val + j]!.val else 0)
      _ ?_ _ z2 hh' (by simp) ⟨hz2l', fun j hj => ?_⟩)
    · rintro r ⟨hl, h⟩
      refine ⟨hl, fun j hj => ?_⟩
      rw [h j hj, ite_eq_left hi]
    · rintro it s hen hs ⟨hl, h⟩
      simp only [low.generic.bignum.bignum_copy_row_from_table_loop0.body]
      word_next it 32 hnext hlt hstep heq
      · rw [heq] at h; exact ⟨hl, h⟩
      · have hrow : it.start.val * w.val + w.val ≤ 32 * w.val := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
        step as ⟨a, ha⟩
        step as ⟨s1, hs1, hs1l⟩
        have hs1w : w.val ≤ s1.length := by rw [← hw] at ht; omega
        step as ⟨e, he1, hel⟩
        step with UScalar.cast_inBounds_spec .U64 it.start (by scalar_tac) as ⟨r1, hr1⟩
        simp only [lift, bind_ok]
        step as ⟨nz, hnz⟩
        have hbit : (nz ^^^ 1#u64).val = if it.start.val = index.val then 1 else 0 := by
          rw [UScalar.val_xor, hnz, UScalar.val_xor, hr1]
          by_cases heq : it.start.val = index.val
          · simp [heq]
          · have hne : it.start.val ^^^ index.val ≠ 0 := fun e =>
              heq (by simpa [Nat.xor_assoc] using congrArg (· ^^^ index.val) e)
            rw [ite_eq_right hne, ite_eq_right heq]; rfl
        step with bignum_mask_spec (nz ^^^ 1#u64) (by rw [hbit]; split <;> omega) as ⟨keep, hkeep⟩
        step with row_loop_spec s e keep _ hkeep w hl (by omega) as ⟨s2, hs2l, hs2⟩
        rw [hstep]
        refine ⟨hnext, rfl, hlt, hs2l, fun j hj => ?_⟩
        have hej : e.val[j]! = table.val[it.start.val * w.val + j]! := by
          rw [he1, hs1, ← ha]
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, hj, List.getElem?_drop]
        rw [hs2 j hj, h j hj, hbit, hej]
        by_cases h1 : it.start.val = index.val
        · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left (by omega), h1]; simp
        · rw [ite_eq_right h1, zero_mul, Nat.or_zero]
          by_cases h2 : index.val < it.start.val
          · rw [ite_eq_left h2, ite_eq_left (by omega)]
          · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · have : j < z2.val.length := by simp only [Slice.length] at hz2l'; omega
      rw [getElem!_pos z2.val j this]
      simp [hz2]
  step with key as ⟨z3, hz3l, hz3⟩
  have hbv : (back z3).val = z3.val := by
    rw [hback, limb32.setSlice_zero_full _ _ (by simp only [Slice.length] at hz hz3l; omega)]
  have hrl : (rowOf table.val width.val index.val).length = width.val := by
    have : index.val * width.val + width.val ≤ 32 * width.val := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    apply rowOf_length
    simp only [Slice.length] at ht; omega
  refine ⟨by simp only [Slice.length] at *; rw [hbv]; omega, ?_⟩
  rw [hbv]
  congr 1
  apply List.ext_getElem (by rw [hrl]; simp only [Slice.length] at hz3l; omega)
  intro j h1 h2
  have hj : j < w.val := by simp only [Slice.length] at hz3l; omega
  apply UScalar.eq_of_val_eq
  rw [← getElem!_pos z3.val j h1, hz3 j hj, ← getElem!_pos (rowOf table.val width.val index.val) j h2, hw]
  simp [rowOf, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show j < width.val by omega]

end rind.armv7
