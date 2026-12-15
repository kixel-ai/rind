module
public import Rind.Curve448
public import Rind.Bytes
public import Rind.X86_64.Curve448.Funs
public import Mathlib.Data.Nat.Log
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.spec
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-!
# Curve448 / Ed448 scalar arithmetic, half-GCD split, NAF, and signed comb recoding

Formally verifies all scalar routines in `low::generic::curve448` translated by
Charon + Aeneas in `Rind.X86_64.Curve448.Funs`:

- Serialization: `bytes56_to_words7`, `words7_to_bytes56`
- Constant-time reduction & arithmetic mod `n448`: `ct_sub_if_ge`, `scalar_reduce_u448`,
  `reduce_wide15_mod_l`, `scalar_reduce_wide_114`, `scalar_madd`, `scalar_mul_mod_l`,
  `scalar_neg_mod_l`, `scalar_div_by_2_words`, `scalar_div_by_4`, `scalar_is_canonical`
- Half-size scalar decomposition (`half_gcd_split_448`) matching `half_gcd_verify_iff`
- Windowed NAF (`non_adjacent_form_224`) and signed comb recoding (`recode_signed_comb`)
-/

namespace rind.x86_64.curve448.Scalar

open low.generic.curve448

/-! ## `wordsNat`, byte-chunk, slice, and range helpers -/

theorem wordsNat_nil : wordsNat [] = 0 := rfl

theorem wordsNat_cons (w : U64) (ws : List U64) :
    wordsNat (w :: ws) = w.val + 2 ^ 64 * wordsNat ws := by
  simp [wordsNat, Nat.ofDigits]

theorem wordsNat_append (a b : List U64) :
    wordsNat (a ++ b) = wordsNat a + 2 ^ (64 * a.length) * wordsNat b := by
  induction a with
  | nil => simp [wordsNat_nil]
  | cons x xs ih =>
    simp only [List.cons_append, wordsNat_cons, ih, List.length_cons]
    have : 2 ^ (64 * (xs.length + 1)) = 2 ^ 64 * 2 ^ (64 * xs.length) := by
      rw [mul_add, mul_one, pow_add]; ring
    rw [this]; ring

theorem wordsNat_lt (ws : List U64) : wordsNat ws < 2 ^ (64 * ws.length) := by
  induction ws with
  | nil => simp [wordsNat_nil]
  | cons x xs ih =>
    rw [wordsNat_cons, List.length_cons]
    have hx := x.hBounds; simp only [UScalarTy.numBits] at hx
    have : 2 ^ (64 * (xs.length + 1)) = 2 ^ 64 * 2 ^ (64 * xs.length) := by
      rw [mul_add, mul_one, pow_add]; ring
    rw [this]; nlinarith

theorem wordsNat_replicate_zero (n : Nat) : wordsNat (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, wordsNat_cons, ih]; rfl

theorem wordsNat_take_succ (ws : List U64) (k : Nat) (hk : k < ws.length) :
    wordsNat (ws.take (k + 1)) = wordsNat (ws.take k) + 2 ^ (64 * k) * ws[k]!.val := by
  rw [List.take_succ_eq_append_getElem hk, wordsNat_append]
  have hlen : (ws.take k).length = k := by simp; omega
  rw [hlen, wordsNat_cons, wordsNat_nil, mul_zero, add_zero, getElem!_pos ws k hk]

theorem wordsNat_set (ws : List U64) (k : Nat) (hk : k < ws.length) (v : U64) :
    wordsNat (ws.set k v) + 2 ^ (64 * k) * ws[k]!.val = wordsNat ws + 2 ^ (64 * k) * v.val := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, wordsNat_cons, Nat.mul_zero, pow_zero, one_mul,
        List.getElem!_cons_zero]
      omega
    | succ k' =>
      simp only [List.set_cons_succ, wordsNat_cons, List.getElem!_cons_succ]
      have hk' : k' < xs.length := by simpa using hk
      have hrec := ih k' hk'
      have hpow : 2 ^ (64 * (k' + 1)) = 2 ^ 64 * 2 ^ (64 * k') := by
        rw [mul_add, mul_one, pow_add]; ring
      rw [hpow]
      linarith

theorem leNat_nil : leNat [] = 0 := rfl

theorem leNat_cons (b : U8) (bs : List U8) : leNat (b :: bs) = b.val + 256 * leNat bs := by
  simp [leNat, Nat.ofDigits]

theorem leNat_append (a b : List U8) :
    leNat (a ++ b) = leNat a + 2 ^ (8 * a.length) * leNat b := by
  induction a with
  | nil => simp [leNat_nil]
  | cons x xs ih =>
    simp only [List.cons_append, leNat_cons, ih, List.length_cons]
    have : 2 ^ (8 * (xs.length + 1)) = 256 * 2 ^ (8 * xs.length) := by
      rw [mul_add, mul_one, pow_add]; norm_num; ring
    rw [this]; ring

theorem leNat_lt (bs : List U8) : leNat bs < 2 ^ (8 * bs.length) := by
  induction bs with
  | nil => simp [leNat_nil]
  | cons x xs ih =>
    rw [leNat_cons, List.length_cons]
    have hx := x.hBounds; simp only [UScalarTy.numBits] at hx
    have : 2 ^ (8 * (xs.length + 1)) = 256 * 2 ^ (8 * xs.length) := by
      rw [mul_add, mul_one, pow_add]; norm_num; ring
    rw [this]; nlinarith

theorem leNat_replicate_zero (n : Nat) : leNat (List.replicate n 0#u8) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, leNat_cons, ih]; rfl

theorem ORDER_WORDS_val : wordsNat ORDER_WORDS.val = n448 := by
  unfold ORDER_WORDS n448 wordsNat; decide

theorem ORDER_C_val : wordsNat ORDER_C.val = 2 ^ 446 - n448 := by
  unfold ORDER_C n448 wordsNat; decide

theorem ORDER_C_lt : wordsNat ORDER_C.val < 2 ^ 224 := by
  rw [ORDER_C_val]; unfold n448; decide

theorem ORDER_X2_val : wordsNat ORDER_X2.val = 2 * n448 := by
  unfold ORDER_X2 n448 wordsNat; decide

theorem ORDER_X4_val : wordsNat ORDER_X4.val = 4 * n448 := by
  unfold ORDER_X4 n448 wordsNat; decide

theorem n448_pos : 0 < n448 := by unfold n448; decide
theorem n448_odd : n448 % 2 = 1 := by unfold n448; decide
theorem n448_lt_pow446 : n448 < 2 ^ 446 := by unfold n448; decide
theorem pow448_lt_8_n448 : 2 ^ 448 < 8 * n448 := by unfold n448; decide
theorem pow446_sub_n448_eq : 2 ^ 446 = n448 + wordsNat ORDER_C.val := by
  rw [ORDER_C_val]; have := n448_lt_pow446; omega

@[step]
theorem range_usize_next_spec (r : core.ops.range.Range Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r ⦃ res =>
      res.2.end = r.end ∧
      (if r.start.val < r.end.val then res.1 = some r.start ∧ res.2.start.val = r.start.val + 1
       else res.1 = none) ⦄ := by
  unfold core.iter.range.IteratorRange.next
  simp only [core.iter.range.StepUsize, core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked]
  by_cases hlt : r.start.val < r.end.val
  · have hb : liftFun2 core.cmp.impls.PartialOrdUsize.lt r.start r.end = ok true := by
      simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hlt]
    have hmax : r.start.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
      have hend := r.end.hBounds
      have h1 : (1#usize).val = 1 := rfl
      scalar_tac
    simp only [hb, bind_ok, ↓reduceIte, hlt]
    rw [dite_eq_left_of_eq_true (eq_true hmax)]
    simp [UScalar.ofNatCore_val_eq]
  · have hb : liftFun2 core.cmp.impls.PartialOrdUsize.lt r.start r.end = ok false := by
      simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hlt]
    simp [hb, hlt, WP.spec_ok]

/-- Constant-time boolean OR via `u64::from(a) | u64::from(b)` equals `u64::from(a || b)`. -/
private theorem from_u64_bool_or_eq (q1 q2 : Bool) :
    (core.convert.num.FromU64Bool.from q1 ||| core.convert.num.FromU64Bool.from q2) =
      core.convert.num.FromU64Bool.from (if q1 then true else q2) := by
  apply UScalar.eq_of_val_eq
  cases q1 <;> cases q2 <;> decide

/-- One limb of multi-word subtraction with borrow via two `overflowing_sub` calls. -/
theorem sub_word_u64 (a b br : U64) (hbr : br.val ≤ 1) :
    let (v1, b1) := core.num.U64.overflowing_sub a b
    let (v2, b2) := core.num.U64.overflowing_sub v1 br
    let b' : U64 := core.convert.num.FromU64Bool.from (if b1 then true else b2)
    b'.val ≤ 1 ∧ (a.val : Int) - b.val - br.val = v2.val - 2 ^ 64 * b'.val := by
  have h1 := core.num.U64.overflowing_sub_eq a b
  rcases h1eq : core.num.U64.overflowing_sub a b with ⟨v1, b1⟩
  rw [h1eq] at h1
  have h2 := core.num.U64.overflowing_sub_eq v1 br
  rcases h2eq : core.num.U64.overflowing_sub v1 br with ⟨v2, b2⟩
  rw [h2eq] at h2
  have ha := a.hBounds; have hb := b.hBounds; have hv1 := v1.hBounds
  simp only [UScalarTy.numBits] at ha hb hv1
  have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
  rw [hsz] at h1 h2
  dsimp only
  rw [h2eq]; dsimp only
  have hfrom : ∀ q : Bool, (core.convert.num.FromU64Bool.from q).val = q.toNat := by
    intro q; cases q <;> rfl
  rw [hfrom]
  cases b1 <;> cases b2 <;> simp at h1 h2 ⊢ <;> omega

/-- Constant-time variant of `sub_word_u64` using `u64::from(b1) | u64::from(b2)`. -/
theorem sub_word_u64_ct (a b br : U64) (hbr : br.val ≤ 1) :
    let (v1, b1) := core.num.U64.overflowing_sub a b
    let (v2, b2) := core.num.U64.overflowing_sub v1 br
    let b' : U64 := core.convert.num.FromU64Bool.from b1 ||| core.convert.num.FromU64Bool.from b2
    b'.val ≤ 1 ∧ (a.val : Int) - b.val - br.val = v2.val - 2 ^ 64 * b'.val := by
  have h := sub_word_u64 a b br hbr
  rcases h1eq : core.num.U64.overflowing_sub a b with ⟨v1, b1⟩
  rcases h2eq : core.num.U64.overflowing_sub v1 br with ⟨v2, b2⟩
  simp only [h1eq, h2eq] at h ⊢
  simpa only [from_u64_bool_or_eq] using h

/-- One limb of multi-word addition with carry via two `overflowing_add` calls. -/
theorem add_word_u64 (a b cr : U64) (hcr : cr.val ≤ 1) :
    let (s1, c1) := core.num.U64.overflowing_add a b
    let (s2, c2) := core.num.U64.overflowing_add s1 cr
    let c' : U64 := core.convert.num.FromU64Bool.from (if c1 then true else c2)
    c'.val ≤ 1 ∧ a.val + b.val + cr.val = s2.val + 2 ^ 64 * c'.val := by
  have h1 := core.num.U64.overflowing_add_eq a b
  rcases h1eq : core.num.U64.overflowing_add a b with ⟨s1, c1⟩
  rw [h1eq] at h1
  have h2 := core.num.U64.overflowing_add_eq s1 cr
  rcases h2eq : core.num.U64.overflowing_add s1 cr with ⟨s2, c2⟩
  rw [h2eq] at h2
  have ha := a.hBounds; have hb := b.hBounds; have hs1 := s1.hBounds
  simp only [UScalarTy.numBits] at ha hb hs1
  have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
  rw [hsz] at h1 h2
  dsimp only
  rw [h2eq]; dsimp only
  have hfrom : ∀ q : Bool, (core.convert.num.FromU64Bool.from q).val = q.toNat := by
    intro q; cases q <;> rfl
  rw [hfrom]
  cases c1 <;> cases c2 <;> simp at h1 h2 ⊢ <;> omega

/-- Constant-time variant of `add_word_u64` using `u64::from(c1) | u64::from(c2)`. -/
theorem add_word_u64_ct (a b cr : U64) (hcr : cr.val ≤ 1) :
    let (s1, c1) := core.num.U64.overflowing_add a b
    let (s2, c2) := core.num.U64.overflowing_add s1 cr
    let c' : U64 := core.convert.num.FromU64Bool.from c1 ||| core.convert.num.FromU64Bool.from c2
    c'.val ≤ 1 ∧ a.val + b.val + cr.val = s2.val + 2 ^ 64 * c'.val := by
  have h := add_word_u64 a b cr hcr
  rcases h1eq : core.num.U64.overflowing_add a b with ⟨s1, c1⟩
  rcases h2eq : core.num.U64.overflowing_add s1 cr with ⟨s2, c2⟩
  simp only [h1eq, h2eq] at h ⊢
  simpa only [from_u64_bool_or_eq] using h

/-- Array slice read `&a[lo..hi]`. -/
theorem array_index_range_spec {α : Type} {N : Usize} (a : Std.Array α N) (lo hi : Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice α)) a
      { start := lo, «end» := hi } ⦃ s =>
      s.val = a.val.slice lo.val hi.val ∧ s.length = hi.val - lo.val ⦄ := by
  have hl : a.val.length = N.val := a.property
  unfold core.array.Array.index
  simp only [core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left (by simp [Slice.length, hl]; omega)]
  simp only [WP.spec_ok]
  refine ⟨?_, ?_⟩
  · simp [Array.val_to_slice]
  · simp [Slice.length, List.slice, Array.val_to_slice, hl]; omega

/-- Direct slice range indexing `&a[lo..hi]` on `a.to_slice`. -/
theorem slice_index_range_spec {α : Type} {N : Usize} (a : Std.Array α N) (lo hi : Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ N.val) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := lo, «end» := hi } a.to_slice ⦃ s =>
      s.val = a.val.slice lo.val hi.val ∧ s.length = hi.val - lo.val ⦄ :=
  array_index_range_spec a lo hi h1 h2

/-- Carry-preserving word-update algebra helper for symbolic radix `w`. -/
private theorem step_carry_nat {S S' w old new c c' extra : Nat}
    (hset : S' + w * old = S + w * new)
    (hdiv : new + c' = old + extra + c) :
    S' + w * c' = S + w * c + w * extra := by
  have h1 : w * new + w * c' = w * old + w * extra + w * c := by
    rw [← Nat.mul_add, hdiv, Nat.mul_add, Nat.mul_add]
  linarith

/-- Array slice read `&a[..hi]`. -/
theorem array_index_range_to_spec {α : Type} {N : Usize} (a : Std.Array α N) (hi : Usize)
    (h2 : hi.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice α)) a
      { «end» := hi } ⦃ s =>
      s.val = a.val.take hi.val ∧ s.length = hi.val ⦄ := by
  have hl : a.val.length = N.val := a.property
  unfold core.array.Array.index
  simp only [core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left (by simp [Slice.length, hl]; omega)]
  simp only [WP.spec_ok]
  refine ⟨?_, ?_⟩
  · simp [List.slice, Array.val_to_slice]
  · simp [Slice.length, List.slice, Array.val_to_slice, hl]; omega

/-- Direct slice range-to indexing `&a[..hi]` on `a.to_slice`. -/
theorem slice_index_range_to_spec {α : Type} {N : Usize} (a : Std.Array α N) (hi : Usize)
    (h2 : hi.val ≤ N.val) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := hi } a.to_slice ⦃ s =>
      s.val = a.val.take hi.val ∧ s.length = hi.val ⦄ :=
  array_index_range_to_spec a hi h2

/-- Array mutable slice `&mut a[lo..hi]` with write-back. -/
theorem array_index_mut_range_spec {α : Type} {N : Usize} (a : Std.Array α N) (lo hi : Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice α)) a
      { start := lo, «end» := hi } ⦃ s back =>
      s.length = hi.val - lo.val ∧
      ∀ t : Slice α, t.length = hi.val - lo.val →
        (back t).val = a.val.take lo.val ++ t.val ++ a.val.drop hi.val ⦄ := by
  have hl : a.val.length = N.val := a.property
  unfold core.array.Array.index_mut
  simp only [core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  rw [ite_eq_left (by simp [Slice.length, hl]; omega)]
  simp only [Std.bind_tc_ok, WP.spec_ok]
  refine ⟨by simp [Slice.length, List.slice, Array.val_to_slice, hl]; omega, fun t ht => ?_⟩
  have ht' : t.val.length = hi.val - lo.val := ht
  rw [Array.from_slice_val _ _ (by simp [List.length_setSlice!, hl])]
  simp only [Array.val_to_slice, Slice.from_val, List.setSlice!]
  have hmin : min t.val.length (a.val.length - lo.val) = hi.val - lo.val := by omega
  rw [hmin, show lo.val + (hi.val - lo.val) = hi.val by omega,
      List.take_of_length_le (show t.val.length ≤ hi.val - lo.val by omega), List.append_assoc]

/-- `copy_from_slice` returns the source slice when lengths match. -/
theorem copy_from_slice_spec {α : Type} (inst : core.marker.Copy α) (dst src : Slice α)
    (hlen : dst.length = src.length) :
    core.slice.Slice.copy_from_slice inst dst src ⦃ r => r = src ⦄ := by
  step with core.slice.Slice.copy_from_slice.step_spec inst dst src (by simpa [Slice.len_val] using hlen) as ⟨r, hr⟩
  exact hr

/-- Mask-select helper: `((x &&& mask) ||| (y &&& ~~~mask))`. -/
private theorem u64_mask_select (x y mask : U64) :
    (mask.val = 0 → ((x &&& mask) ||| (y &&& ~~~mask)) = y) ∧
    (mask.val = 2 ^ 64 - 1 → ((x &&& mask) ||| (y &&& ~~~mask)) = x) := by
  have eq_of_bv : ∀ a b : U64, a.bv = b.bv → a = b := fun a b h =>
    UScalar.eq_of_val_eq (by rw [← UScalar.bv_toNat a, ← UScalar.bv_toNat b]; exact congrArg BitVec.toNat h)
  constructor
  · intro hm; apply eq_of_bv
    have hbv : mask.bv = 0#64 := BitVec.eq_of_toNat_eq (by simpa [UScalar.bv_toNat] using hm)
    simp [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, hbv]
  · intro hm; apply eq_of_bv
    have hbv : mask.bv = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by simpa [UScalar.bv_toNat] using hm)
    simp [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, hbv]

private theorem u64_wrapping_sub_zero_bit (b : U64) (_hb : b.val ≤ 1) :
    (b.val = 0 → (core.num.U64.wrapping_sub 0#u64 b).val = 0) ∧
    (b.val = 1 → (core.num.U64.wrapping_sub 0#u64 b).val = 2 ^ 64 - 1) := by
  have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
  have hz : (0#u64).val = 0 := rfl
  simp only [core.num.U64.wrapping_sub_val_eq, hsz, hz]
  constructor <;> intro h <;> rw [h] <;> norm_num

/-! ## `bytes56_to_words7` and `words7_to_bytes56` -/

@[step]
theorem bytes56_to_words7_spec (b : Array U8 56#usize) :
    bytes56_to_words7 b ⦃ w => wordsNat w.val = leNat b.val ⦄ := by
  unfold bytes56_to_words7 bytes56_to_words7_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 7 - i.val)
    (inv := fun (w, i) =>
      i.val ≤ 7 ∧ wordsNat (w.val.take i.val) = leNat (b.val.take (8 * i.val)))
  rotate_left 1
  · exact ⟨by scalar_tac, by simp [wordsNat_nil, leNat_nil]⟩
  · rintro ⟨w, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv ⊢
    unfold bytes56_to_words7_loop.body
    by_cases hlt : i < 7#usize
    · simp only [hlt, ↓reduceIte, lift, bind_ok]
      have hiv : i.val < 7 := by scalar_tac
      step as ⟨o, ho⟩
      step as ⟨b0, hb0⟩
      step as ⟨o1, ho1⟩
      step as ⟨b1, hb1⟩
      step as ⟨o2, ho2⟩
      step as ⟨b2, hb2⟩
      step as ⟨o3, ho3⟩
      step as ⟨b3, hb3⟩
      step as ⟨o4, ho4⟩
      step as ⟨b4, hb4⟩
      step as ⟨o5, ho5⟩
      step as ⟨b5, hb5⟩
      step as ⟨o6, ho6⟩
      step as ⟨b6, hb6⟩
      step as ⟨o7, ho7⟩
      step as ⟨b7, hb7⟩
      step as ⟨w1, hw1⟩
      step as ⟨i1, hi1⟩
      set chunk := [b0, b1, b2, b3, b4, b5, b6, b7]
      set word := core.num.U64.from_le_bytes (Array.make 8#usize chunk (by rfl))
      have hword_val : word.val = leNat chunk := by
        apply val_of_fromLEBytes chunk word (h := by simp [chunk])
        rfl
      have htake_b : b.val.take (8 * (i.val + 1)) = b.val.take (8 * i.val) ++ chunk := by
        have hlen_b : b.val.length = 56 := b.property
        apply List.ext_getElem (by simp [chunk, hlen_b]; omega)
        intro k hk1 hk2
        have htk : (b.val.take (8 * i.val)).length = 8 * i.val := by simp [hlen_b]; omega
        by_cases hkl : k < 8 * i.val
        · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by omega), List.getElem_take]
          have hrem : k - 8 * i.val < 8 := by simp [hlen_b] at hk1; omega
          have hidx : k = 8 * i.val + (k - 8 * i.val) := by omega
          have hbo : o.val = 8 * i.val := by omega
          interval_cases hr : k - 8 * i.val
          · simp only [htk, hr]; simp [chunk, hb0, show k = o.val by omega]
          · simp only [htk, hr]; simp [chunk, hb1, show k = o1.val by omega]
          · simp only [htk, hr]; simp [chunk, hb2, show k = o2.val by omega]
          · simp only [htk, hr]; simp [chunk, hb3, show k = o3.val by omega]
          · simp only [htk, hr]; simp [chunk, hb4, show k = o4.val by omega]
          · simp only [htk, hr]; simp [chunk, hb5, show k = o5.val by omega]
          · simp only [htk, hr]; simp [chunk, hb6, show k = o6.val by omega]
          · simp only [htk, hr]; simp [chunk, hb7, show k = o7.val by omega]
      have htake_w : w1.val.take (i.val + 1) = w.val.take i.val ++ [word] := by
        have hlen_w : w.val.length = 7 := w.property
        rw [hw1, Std.Array.set_val_eq]
        apply List.ext_getElem (by simp [hlen_w]; omega)
        intro k hk1 hk2
        have htk : (w.val.take i.val).length = i.val := by simp [hlen_w]; omega
        by_cases hkl : k < i.val
        · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take,
              List.getElem_set_ne (by omega)]
        · have hki : k = i.val := by simp [hlen_w] at hk1; omega
          subst hki
          rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_set_self]
          simp [htk, word, chunk]
      refine ⟨by omega, ?_, by omega⟩
      rw [hi1, htake_w, htake_b, wordsNat_append, leNat_append, hinv, wordsNat_cons, wordsNat_nil,
          mul_zero, add_zero, hword_val]
      have h1 : (w.val.take i.val).length = i.val := by simp [w.property]; omega
      have h2 : (b.val.take (8 * i.val)).length = 8 * i.val := by simp [b.property]; omega
      rw [h1, h2, show 8 * (8 * i.val) = 64 * i.val by ring]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hi7 : i.val = 7 := by scalar_tac
      rw [hi7, List.take_of_length_le (by rw [w.property]; scalar_tac),
          List.take_of_length_le (by rw [b.property]; scalar_tac)] at hinv
      exact hinv

@[step]
theorem words7_to_bytes56_spec (w : Array U64 7#usize) :
    words7_to_bytes56 w ⦃ out => leNat out.val = wordsNat w.val ⦄ := by
  unfold words7_to_bytes56 words7_to_bytes56_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 7 - i.val)
    (inv := fun (out, i) =>
      i.val ≤ 7 ∧ leNat (out.val.take (8 * i.val)) = wordsNat (w.val.take i.val))
  rotate_left 1
  · exact ⟨by scalar_tac, by simp [leNat_nil, wordsNat_nil]⟩
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv ⊢
    unfold words7_to_bytes56_loop.body
    by_cases hlt : i < 7#usize
    · simp only [hlt, ↓reduceIte, lift, bind_ok]
      have hiv : i.val < 7 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with array_index_mut_range_spec out i1 i2 (by omega) (by scalar_tac) as ⟨s, back, hslen, hback⟩
      step as ⟨wi, hwi⟩
      step with copy_from_slice_spec core.marker.CopyU8 s (Array.to_slice (core.num.U64.to_le_bytes wi))
        (by rw [hslen]; simp [Slice.length, Array.val_to_slice, (core.num.U64.to_le_bytes wi).property]; omega)
        as ⟨s2, hs2⟩
      step as ⟨i4, hi4⟩
      have hback_val := hback s2 (by rw [hs2]; simp [Slice.length, Array.val_to_slice, (core.num.U64.to_le_bytes wi).property]; omega)
      have htake_out : (back s2).val.take (8 * (i.val + 1)) =
          out.val.take (8 * i.val) ++ (core.num.U64.to_le_bytes wi).val := by
        rw [hback_val, hs2, Array.val_to_slice]
        have hlen1 : (out.val.take i1.val).length = 8 * i.val := by simp [out.property]; omega
        have hlen2 : (core.num.U64.to_le_bytes wi).val.length = 8 := (core.num.U64.to_le_bytes wi).property
        rw [show i1.val = 8 * i.val by omega,
            show 8 * (i.val + 1) = (out.val.take (8 * i.val) ++ (core.num.U64.to_le_bytes wi).val).length by simp [out.property, hlen2]; omega,
            List.take_left]
      have hle_wi : leNat (core.num.U64.to_le_bytes wi).val = wi.val := by
        simpa [core.num.U64.to_le_bytes] using leNat_toLEBytes wi
      refine ⟨by omega, ?_, by omega⟩
      rw [hi4, htake_out, leNat_append, hinv, hle_wi, wordsNat_take_succ w.val i.val (by rw [w.property]; exact hiv)]
      have h1 : (out.val.take (8 * i.val)).length = 8 * i.val := by simp [out.property]; omega
      rw [h1, show 8 * (8 * i.val) = 64 * i.val by ring, hwi, ← getElem!_pos w.val i.val (by rw [w.property]; exact hiv)]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hi7 : i.val = 7 := by scalar_tac
      rw [hi7, List.take_of_length_le (by rw [out.property]; scalar_tac),
          List.take_of_length_le (by rw [w.property]; scalar_tac)] at hinv
      exact hinv

/-! ## `ct_sub_if_ge` and `scalar_reduce_u448` -/

@[step]
theorem ct_sub_if_ge_spec (x m : Array U64 7#usize) :
    ct_sub_if_ge x m ⦃ out =>
      wordsNat out.val = if wordsNat m.val ≤ wordsNat x.val then wordsNat x.val - wordsNat m.val else wordsNat x.val ⦄ := by
  unfold ct_sub_if_ge
  have hloop0 :
      ct_sub_if_ge_loop0 x m (Array.repeat 7#usize 0#u64) 0#u64 0#usize ⦃ res =>
        res.2.val ≤ 1 ∧
        (wordsNat x.val : Int) - wordsNat m.val = wordsNat res.1.val - 2 ^ 448 * res.2.val ⦄ := by
    unfold ct_sub_if_ge_loop0
    apply loop.spec_decr_nat
      (measure := fun (_, _, i) => 7 - i.val)
      (inv := fun (diff, br, i) =>
        i.val ≤ 7 ∧ br.val ≤ 1 ∧
        (wordsNat (x.val.take i.val) : Int) - wordsNat (m.val.take i.val) =
          wordsNat (diff.val.take i.val) - 2 ^ (64 * i.val) * br.val)
    rotate_left 1
    · exact ⟨by scalar_tac, by scalar_tac, by simp [wordsNat_nil]⟩
    · rintro ⟨diff, br, i⟩ ⟨hi, hbr, hinv⟩
      dsimp only at hi hbr hinv ⊢
      unfold ct_sub_if_ge_loop0.body
      by_cases hlt : i < 7#usize
      · simp only [hlt, ↓reduceIte, lift, bind_ok]
        have hiv : i.val < 7 := by scalar_tac
        step as ⟨xi, hxi⟩
        step as ⟨mi, hmi⟩
        have hsw := sub_word_u64_ct xi mi br hbr
        obtain ⟨v1, b1, h1⟩ : ∃ a b, core.num.U64.overflowing_sub xi mi = (a, b) := ⟨_, _, rfl⟩
        simp only [h1, uncurry] at hsw ⊢
        obtain ⟨v2, b2, h2⟩ : ∃ a b, core.num.U64.overflowing_sub v1 br = (a, b) := ⟨_, _, rfl⟩
        simp only [h2] at hsw ⊢
        step as ⟨diff1, hdiff1⟩
        step as ⟨i3, hi3⟩
        have htake_d : diff1.val.take (i.val + 1) = diff.val.take i.val ++ [v2] := by
          have hlen : diff.val.length = 7 := diff.property
          rw [hdiff1, Std.Array.set_val_eq]
          apply List.ext_getElem (by simp [hlen]; omega)
          intro k hk1 hk2
          have htk : (diff.val.take i.val).length = i.val := by simp [hlen]; omega
          by_cases hkl : k < i.val
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take,
                List.getElem_set_ne (by omega)]
          · have hki : k = i.val := by simp [hlen] at hk1; omega
            subst hki
            rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_set_self]
            simp [htk]
        refine ⟨by omega, hsw.1, ?_, by omega⟩
        rw [hi3, htake_d, wordsNat_append, wordsNat_cons, wordsNat_nil, mul_zero, add_zero,
            show (diff.val.take i.val).length = i.val by simp [diff.property]; omega,
            wordsNat_take_succ x.val i.val (by rw [x.property]; exact hiv),
            wordsNat_take_succ m.val i.val (by rw [m.property]; exact hiv),
            show 64 * (i.val + 1) = 64 * i.val + 64 by ring, pow_add]
        have hxi' : x.val[i.val]!.val = xi.val := by rw [hxi, getElem!_pos x.val i.val (by rw [x.property]; exact hiv)]
        have hmi' : m.val[i.val]!.val = mi.val := by rw [hmi, getElem!_pos m.val i.val (by rw [m.property]; exact hiv)]
        rw [hxi', hmi']
        push_cast
        linear_combination hinv + (2 : Int) ^ (64 * i.val) * hsw.2
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hi7 : i.val = 7 := by scalar_tac
        rw [hi7, List.take_of_length_le (by rw [x.property]; scalar_tac),
            List.take_of_length_le (by rw [m.property]; scalar_tac),
            List.take_of_length_le (by rw [diff.property]; scalar_tac)] at hinv
        exact ⟨hbr, hinv⟩
  step with hloop0 as ⟨diff1, br, hbr_le, hsub_eq⟩
  simp only [lift, core.hint.black_box, bind_ok]
  set keep := core.num.U64.wrapping_sub 0#u64 br
  have hkeep := u64_wrapping_sub_zero_bit br hbr_le
  have hloop1 :
      ct_sub_if_ge_loop1 x diff1 keep 0#usize ⦃ out =>
        out = if br.val = 1 then x else diff1 ⦄ := by
    unfold ct_sub_if_ge_loop1
    apply loop.spec_decr_nat
      (measure := fun (_, i) => 7 - i.val)
      (inv := fun (cur, i) =>
        i.val ≤ 7 ∧
        (∀ j < i.val, cur.val[j]! = if br.val = 1 then x.val[j]! else diff1.val[j]!) ∧
        (∀ j, i.val ≤ j → j < 7 → cur.val[j]! = x.val[j]!))
    rotate_left 1
    · exact ⟨by scalar_tac, fun _ h => by scalar_tac, fun _ _ _ => rfl⟩
    · rintro ⟨cur, i⟩ ⟨hi, hlo, hhi⟩
      dsimp only at hi hlo hhi ⊢
      unfold ct_sub_if_ge_loop1.body
      by_cases hlt : i < 7#usize
      · simp only [hlt, ↓reduceIte, lift, bind_ok]
        have hiv : i.val < 7 := by scalar_tac
        step as ⟨xi, hxi⟩
        step as ⟨di, hdi⟩
        step as ⟨cur1, hcur1⟩
        step as ⟨i1, hi1⟩
        have hxi' : xi = x.val[i.val]! := by
          rw [hxi, ← getElem!_pos cur.val i.val (by rw [cur.property]; exact hiv), hhi i.val (le_refl _) hiv]
        have hdi' : di = diff1.val[i.val]! := by
          rw [hdi, ← getElem!_pos diff1.val i.val (by rw [diff1.property]; exact hiv)]
        have hsel : ((xi &&& keep) ||| (di &&& ~~~keep)) =
            if br.val = 1 then x.val[i.val]! else diff1.val[i.val]! := by
          rw [hxi', hdi']
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbr_le with hb0 | hb1
          · simp only [show br.val ≠ 1 by omega, ↓reduceIte]
            exact (u64_mask_select _ _ keep).1 (hkeep.1 hb0)
          · simp only [hb1, ↓reduceIte]
            exact (u64_mask_select _ _ keep).2 (hkeep.2 hb1)
        refine ⟨by omega, ?_, ?_, by omega⟩
        · intro j hj
          rw [hcur1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [cur.property]; omega)]
          by_cases hji : j = i.val
          · subst hji; rw [List.getElem_set_self, hsel]
          · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos cur.val j (by rw [cur.property]; scalar_tac)]
            exact hlo j (by omega)
        · intro j hj1 hj2
          rw [hcur1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [cur.property]; omega),
              List.getElem_set_ne (by omega), ← getElem!_pos cur.val j (by rw [cur.property]; scalar_tac)]
          exact hhi j (by omega) hj2
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hi7 : i.val = 7 := by scalar_tac
        apply Std.Array.ext
        apply List.ext_getElem
        · rw [cur.property]; split_ifs <;> simp [x.property, diff1.property]
        · intro j hj1 hj2
          have hj7 : j < 7 := by rw [cur.property] at hj1; scalar_tac
          have h1 := hlo j (by omega)
          rw [getElem!_pos cur.val j hj1] at h1
          rw [h1]
          split_ifs <;> rw [getElem!_pos _ j (by simp [x.property, diff1.property]; omega)]
  step with hloop1 as ⟨out, hout⟩
  have hx_lt : wordsNat x.val < 2 ^ 448 := by simpa [x.property] using wordsNat_lt x.val
  have hm_lt : wordsNat m.val < 2 ^ 448 := by simpa [m.property] using wordsNat_lt m.val
  have hd_lt : wordsNat diff1.val < 2 ^ 448 := by simpa [diff1.property] using wordsNat_lt diff1.val
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbr_le with hb0 | hb1
  · rw [hb0] at hsub_eq
    have hge : wordsNat m.val ≤ wordsNat x.val := by omega
    have hdiff_eq : wordsNat diff1.val = wordsNat x.val - wordsNat m.val := by omega
    simp [hout, hb0, hge, hdiff_eq]
  · rw [hb1] at hsub_eq
    have hlt_xm : ¬ (wordsNat m.val ≤ wordsNat x.val) := by omega
    simp [hout, hb1, hlt_xm]

@[step]
theorem scalar_reduce_u448_spec (bytes : Array U8 56#usize) :
    scalar_reduce_u448 bytes ⦃ out =>
      leNat out.val = leNat bytes.val % n448 ∧ leNat out.val < n448 ⦄ := by
  unfold scalar_reduce_u448
  step with bytes56_to_words7_spec bytes as ⟨w, hw⟩
  step with ct_sub_if_ge_spec w ORDER_X4 as ⟨w1, hw1⟩
  step with ct_sub_if_ge_spec w1 ORDER_X2 as ⟨w2, hw2⟩
  step with ct_sub_if_ge_spec w2 ORDER_WORDS as ⟨w3, hw3⟩
  step with words7_to_bytes56_spec w3 as ⟨out, hout⟩
  rw [ORDER_X4_val] at hw1; rw [ORDER_X2_val] at hw2; rw [ORDER_WORDS_val] at hw3
  have hlt : leNat bytes.val < 2 ^ 448 := by simpa [bytes.property] using leNat_lt bytes.val
  have h8 : 2 ^ 448 < 8 * n448 := pow448_lt_8_n448
  have hw3_lt : wordsNat w3.val < n448 := by
    rw [hw3]; split_ifs at hw1 hw2 ⊢ <;> omega
  have hw3_mod : wordsNat w3.val % n448 = leNat bytes.val % n448 := by
    have hsub_mod : ∀ a k : Nat, k * n448 ≤ a → (a - k * n448) % n448 = a % n448 := by
      intro a k hle
      have : a = (a - k * n448) + n448 * k := by
        have hk : k * n448 = n448 * k := mul_comm k n448
        omega
      conv_rhs => rw [this]
      rw [Nat.add_mul_mod_self_left]
    rw [hw3]
    have hm2 : wordsNat w2.val % n448 = wordsNat w1.val % n448 := by
      rw [hw2]; split_ifs with h
      · exact hsub_mod _ 2 h
      · rfl
    have hm1 : wordsNat w1.val % n448 = wordsNat w.val % n448 := by
      rw [hw1]; split_ifs with h
      · exact hsub_mod _ 4 h
      · rfl
    split_ifs with h
    · have h1 := hsub_mod (wordsNat w2.val) 1 (by simpa using h)
      rw [one_mul] at h1
      rw [h1, hm2, hm1, hw]
    · rw [hm2, hm1, hw]
  rw [hout]
  exact ⟨by rw [← Nat.mod_eq_of_lt hw3_lt, hw3_mod], hw3_lt⟩

/-! ## `reduce_wide15_mod_l`, `scalar_reduce_wide_114`, `scalar_madd`, `scalar_mul_mod_l` -/

@[step]
theorem MASK62_spec : reduce_wide15_mod_l.MASK62 ⦃ r => r.val = 2 ^ 62 - 1 ⦄ := by
  unfold reduce_wide15_mod_l.MASK62; step*

/-- Clean induction for `shift_right_446_words` (zero `sorry`!). -/
private theorem wordsNat_div_pow62 (ys hs : List U64) (hlen : hs.length = ys.length)
    (htop : ∀ _hne : ys.length > 0, ys[ys.length - 1]!.val < 2 ^ 62)
    (heq : ∀ i < ys.length, hs[i]!.val =
      ys[i]!.val / 2 ^ 62 +
        if i + 1 < ys.length then (ys[i + 1]!.val % 2 ^ 62) * 4 else 0) :
    wordsNat hs = wordsNat ys / 2 ^ 62 := by
  induction ys generalizing hs with
  | nil =>
    cases hs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons y ys' ih =>
    cases hs with
    | nil => simp at hlen
    | cons h hs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [wordsNat_cons, wordsNat_cons]
      have hh0 := heq 0 (by simp)
      simp only [List.getElem!_cons_zero, List.length_cons, zero_add] at hh0
      cases ys' with
      | nil =>
        cases hs' with
        | nil =>
          simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte, add_zero] at hh0
          simp [wordsNat_nil, hh0]
        | cons _ _ => simp at hlen
      | cons y1 ys'' =>
        have h1lt : 1 < (y1 :: ys'').length + 1 := by simp
        simp only [h1lt, ↓reduceIte, List.getElem!_cons_succ, List.getElem!_cons_zero] at hh0
        have ih' := ih hs' hlen
          (fun _ => by simpa using htop (by simp))
          (fun i hi => by
            have := heq (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
            simpa only [List.getElem!_cons_succ, List.length_cons, Nat.add_lt_add_iff_right] using this)
        rw [ih', hh0]
        have hy_lt := y.hBounds; simp only [UScalarTy.numBits] at hy_lt
        have htail : wordsNat (y1 :: ys'') = y1.val + 2 ^ 64 * wordsNat ys'' := wordsNat_cons y1 ys''
        have hdiv_cons : (y.val + 2 ^ 64 * wordsNat (y1 :: ys'')) / 2 ^ 62 =
            y.val / 2 ^ 62 + 4 * wordsNat (y1 :: ys'') := by
          have : 2 ^ 64 * wordsNat (y1 :: ys'') = 2 ^ 62 * (4 * wordsNat (y1 :: ys'')) := by ring
          rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
        rw [hdiv_cons, htail]
        have hdiv_y1 : (y1.val + 2 ^ 64 * wordsNat ys'') / 2 ^ 62 =
            y1.val / 2 ^ 62 + 4 * wordsNat ys'' := by
          have : 2 ^ 64 * wordsNat ys'' = 2 ^ 62 * (4 * wordsNat ys'') := by ring
          rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
        rw [hdiv_y1]
        have : 2 ^ 64 * (y1.val / 2 ^ 62) + (y1.val % 2 ^ 62) * 4 = 4 * y1.val := by
          have := Nat.div_add_mod y1.val (2 ^ 62); omega
        omega

private theorem wordsNat_div_pow446 (xs hs : List U64) (h6 : 6 ≤ xs.length)
    (hlen : hs.length = xs.length - 6)
    (htop : ∀ _hne : xs.length > 6, xs[xs.length - 1]!.val < 2 ^ 62)
    (heq : ∀ i < xs.length - 6, hs[i]!.val =
      xs[i + 6]!.val / 2 ^ 62 +
        if i + 7 < xs.length then (xs[i + 7]!.val % 2 ^ 62) * 4 else 0) :
    wordsNat hs = wordsNat xs / 2 ^ 446 := by
  have hlo_hi : wordsNat xs = wordsNat (xs.take 6) + 2 ^ 384 * wordsNat (xs.drop 6) := by
    conv_lhs => rw [← List.take_append_drop 6 xs]
    rw [wordsNat_append, show (xs.take 6).length = 6 by simp; omega]
  have hlo_lt : wordsNat (xs.take 6) < 2 ^ 384 := by
    simpa [show (xs.take 6).length = 6 by simp; omega] using wordsNat_lt (xs.take 6)
  rw [hlo_hi, show (2 ^ 446 : Nat) = 2 ^ 384 * 2 ^ 62 by norm_num,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlo_lt, zero_add]
  apply wordsNat_div_pow62 (xs.drop 6) hs (by simp [hlen])
  · intro hne
    have hgt : xs.length > 6 := by simp at hne; omega
    have hget : (xs.drop 6)[(xs.drop 6).length - 1]! = xs[xs.length - 1]! := by
      rw [getElem!_pos (xs.drop 6) _ (by simp; omega), List.getElem_drop,
          getElem!_pos xs _ (by omega)]
      congr 1; simp; omega
    rw [hget]; exact htop hgt
  · intro i hi
    simp only [List.length_drop] at hi ⊢
    have h1 := heq i hi
    have hg1 : (xs.drop 6)[i]! = xs[i + 6]! := by
      rw [getElem!_pos (xs.drop 6) i (by simp; omega), List.getElem_drop,
          ← getElem!_pos xs (6 + i) (by omega), Nat.add_comm]
    rw [hg1]
    by_cases h7 : i + 1 < xs.length - 6
    · have h7' : i + 7 < xs.length := by omega
      simp only [h7, h7', ↓reduceIte] at h1 ⊢
      have hg2 : (xs.drop 6)[i + 1]! = xs[i + 7]! := by
        rw [getElem!_pos (xs.drop 6) (i + 1) (by simp; omega), List.getElem_drop,
            ← getElem!_pos xs (6 + (i + 1)) (by omega), show 6 + (i + 1) = i + 7 by omega]
      rw [hg2]; exact h1
    · have h7' : ¬ (i + 7 < xs.length) := by omega
      simp only [h7, h7', ↓reduceIte] at h1 ⊢
      exact h1

/-- Modular identity for `2^446 ≡ c (mod n448)`: `x % 2^446 + (x / 2^446) * c ≡ x (mod n448)`. -/
private theorem fold_446_mod_n448 (x : Nat) :
    (x % 2 ^ 446 + (x / 2 ^ 446) * wordsNat ORDER_C.val) % n448 = x % n448 := by
  have hx : x = x % 2 ^ 446 + 2 ^ 446 * (x / 2 ^ 446) := (Nat.mod_add_div x (2 ^ 446)).symm
  have h1 : x = x % 2 ^ 446 + (x / 2 ^ 446) * wordsNat ORDER_C.val + n448 * (x / 2 ^ 446) := by
    have hmul : 2 ^ 446 * (x / 2 ^ 446) = (n448 + wordsNat ORDER_C.val) * (x / 2 ^ 446) :=
      congrArg (· * (x / 2 ^ 446)) pow446_sub_n448_eq
    linarith
  conv_rhs => rw [h1, Nat.add_mul_mod_self_left]

private theorem cast_u64_u128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  have hx := x.hBounds; simp only [UScalarTy.numBits] at hx
  rw [UScalar.cast_val_eq, show UScalarTy.U128.numBits = 128 by rfl]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cast_u128_u64_mod (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by
  rw [UScalar.cast_val_eq]; rfl

private theorem u128_max_val : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac

/-- Core multiply-accumulate step in `U128`: `y[k] + a * b + carry < 2^128` for `a, b, carry < 2^64`. -/
private theorem mac_u128_bound (y a b c : Nat)
    (hy : y < 2 ^ 64) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) :
    y + a * b + c < 2 ^ 128 ∧ (y + a * b + c) / 2 ^ 64 < 2 ^ 64 := by
  have h1 : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  constructor <;> omega

private theorem u128_wrapping_add_val (a b : U128) (h : a.val + b.val < 2 ^ 128) :
    (core.num.U128.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.U128.wrapping_add_val_eq]
  have hsz : UScalar.size UScalarTy.U128 = 2 ^ 128 := by scalar_tac
  rw [hsz, Nat.mod_eq_of_lt h]

private theorem u128_wrapping_mul_val (a b : U128) (h : a.val * b.val < 2 ^ 128) :
    (core.num.U128.wrapping_mul a b).val = a.val * b.val := by
  rw [core.num.U128.wrapping_mul_val_eq]
  have hsz : UScalar.size UScalarTy.U128 = 2 ^ 128 := by scalar_tac
  rw [hsz, Nat.mod_eq_of_lt h]

/-- General inner MAC loop: `y[i + j] += xi * ORDER_C[j] + carry` for `j ∈ start..4`. -/
private theorem mac_order_c_spec {N : Usize}
    (y0 : Array U64 N) (i : Usize) (xi : U128) (carry0 : U128)
    (hi : i.val + 4 ≤ N.val) (hxi : xi.val < 2 ^ 64) (_hc0 : carry0.val < 2 ^ 64) :
    ∀ (r : core.ops.range.Range Usize) (y : Array U64 N) (c : U128),
      r.start.val ≤ 4 → r.end = 4#usize → c.val < 2 ^ 64 →
      wordsNat y.val + 2 ^ (64 * (i.val + r.start.val)) * c.val =
        wordsNat y0.val + 2 ^ (64 * i.val) * (xi.val * wordsNat (ORDER_C.val.take r.start.val)) +
          2 ^ (64 * i.val) * carry0.val →
      (∀ (body_loop : core.ops.range.Range Usize → Array U64 N → U128 → Result (Array U64 N × U128)),
        (∀ it yy cc, body_loop it yy cc = loop (fun (it1, y1, c1) => do
          let (o, it2) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it1
          match o with
          | none => ok (done (y1, c1))
          | some j =>
            let i1 ← i + j
            let i2 ← Array.index_usize y1 i1
            let i3 ← lift (UScalar.cast .U128 i2)
            let i4 ← Array.index_usize ORDER_C j
            let i5 ← lift (UScalar.cast .U128 i4)
            let i6 ← lift (core.num.U128.wrapping_mul xi i5)
            let i7 ← lift (core.num.U128.wrapping_add i3 i6)
            let v ← lift (core.num.U128.wrapping_add i7 c1)
            let i8 ← lift (UScalar.cast .U64 v)
            let a ← Array.update y1 i1 i8
            let c2 ← v >>> 64#i32
            ok (cont (it2, a, c2))) (it, yy, cc)) →
        body_loop r y c ⦃ res =>
          res.2.val < 2 ^ 64 ∧
          wordsNat res.1.val + 2 ^ (64 * (i.val + 4)) * res.2.val =
            wordsNat y0.val + 2 ^ (64 * i.val) * (xi.val * wordsNat ORDER_C.val) +
              2 ^ (64 * i.val) * carry0.val ⦄) := by
  intro r y c hrs hre hc hinv body_loop hbl
  rw [hbl]
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => 4 - it.start.val)
    (inv := fun (it, yy, cc) =>
      it.start.val ≤ 4 ∧ it.end = 4#usize ∧ cc.val < 2 ^ 64 ∧
      wordsNat yy.val + 2 ^ (64 * (i.val + it.start.val)) * cc.val =
        wordsNat y0.val + 2 ^ (64 * i.val) * (xi.val * wordsNat (ORDER_C.val.take it.start.val)) +
          2 ^ (64 * i.val) * carry0.val)
  rotate_left 1
  · exact ⟨hrs, hre, hc, hinv⟩
  · rintro ⟨it, yy, cc⟩ ⟨hst, hit_end, hcc, hloop_inv⟩
    dsimp only at hst hit_end hcc hloop_inv ⊢
    step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
    rw [hit_end] at hit1_end hstep
    by_cases hlt : it.start.val < (4#usize).val
    · simp only [hlt, ↓reduceIte] at hstep
      obtain ⟨rfl, hst1⟩ := hstep
      set j := it.start
      have hjv : j.val < 4 := by scalar_tac
      simp only [lift, bind_ok]
      step as ⟨ij, hij⟩
      step as ⟨yij, hyij⟩
      step as ⟨cj, hcj⟩
      have hyij_lt := yij.hBounds; have hcj_lt := cj.hBounds
      simp only [UScalarTy.numBits] at hyij_lt hcj_lt
      have hmac := mac_u128_bound yij.val xi.val cj.val cc.val hyij_lt hxi hcj_lt hcc
      set prod := core.num.U128.wrapping_mul xi (UScalar.cast .U128 cj)
      set sum1 := core.num.U128.wrapping_add (UScalar.cast .U128 yij) prod
      set v := core.num.U128.wrapping_add sum1 cc
      step as ⟨yy1, hyy1⟩
      step as ⟨cc1, hcc1⟩
      have hprod : prod.val = xi.val * cj.val := by
        rw [u128_wrapping_mul_val _ _ (by rw [cast_u64_u128]; omega), cast_u64_u128]
      have hsum1 : sum1.val = yij.val + xi.val * cj.val := by
        rw [u128_wrapping_add_val _ _ (by rw [cast_u64_u128, hprod]; omega), cast_u64_u128, hprod]
      have hv_eq : v.val = yij.val + xi.val * cj.val + cc.val := by
        rw [u128_wrapping_add_val _ _ (by rw [hsum1]; exact hmac.1), hsum1]
      have hcc1_eq : cc1.val = v.val / 2 ^ 64 := by rw [hcc1, Nat.shiftRight_eq_div_pow]
      refine ⟨by omega, hit1_end, by rw [hcc1_eq, hv_eq]; exact hmac.2, ?_, by omega⟩
      have hset := wordsNat_set yy.val ij.val (by rw [yy.property]; omega) (UScalar.cast .U64 v)
      rw [hyy1, Std.Array.set_val_eq, hst1]
      have hyij_eq : yy.val[ij.val]!.val = yij.val := by
        rw [hyij, getElem!_pos yy.val ij.val (by rw [yy.property]; omega)]
      have hcj_eq : ORDER_C.val[j.val]!.val = cj.val := by
        rw [hcj, getElem!_pos ORDER_C.val j.val (by rw [ORDER_C.property]; exact hjv)]
      have hord_succ := wordsNat_take_succ ORDER_C.val j.val (by rw [ORDER_C.property]; exact hjv)
      have hpow1 : 2 ^ (64 * (i.val + (j.val + 1))) = 2 ^ (64 * (i.val + j.val)) * 2 ^ 64 := by
        rw [show 64 * (i.val + (j.val + 1)) = 64 * (i.val + j.val) + 64 by ring, pow_add]
      have hpow2 : 2 ^ (64 * i.val) * (xi.val * (2 ^ (64 * j.val) * cj.val)) =
          2 ^ (64 * i.val + 64 * j.val) * (xi.val * cj.val) := by
        rw [pow_add]; ring
      have hdiv_mod : (UScalar.cast .U64 v).val + 2 ^ 64 * cc1.val = yij.val + xi.val * cj.val + cc.val := by
        rw [cast_u128_u64_mod, hcc1_eq, hv_eq]; omega
      rw [hij] at hset hyij_eq ⊢
      rw [hyij_eq] at hset
      rw [hpow1, mul_assoc, step_carry_nat hset hdiv_mod, hloop_inv,
          hord_succ, hcj_eq, mul_add, mul_add, mul_add, hpow2]
      ring
    · simp only [hlt, ↓reduceIte] at hstep
      subst hstep
      simp only [WP.spec_ok]
      have h4 : it.start.val = 4 := by scalar_tac
      rw [h4, List.take_of_length_le (by rw [ORDER_C.property]; scalar_tac)] at hloop_inv
      exact ⟨hcc, hloop_inv⟩

/-- General carry-propagation tail loop: propagates `carry` through `y[start..N]`. -/
private theorem prop_carry_u128_spec {N : Usize}
    (y0 : Array U64 N) (start : Usize) (c0 : U128)
    (hstart : start.val ≤ N.val) (hc0 : c0.val < 2 ^ 64)
    (hfit : wordsNat y0.val + 2 ^ (64 * start.val) * c0.val < 2 ^ (64 * N.val)) :
    ∀ (body_loop : core.ops.range.Range Usize → Array U64 N → U128 → Result (Array U64 N)),
      (∀ it yy cc, body_loop it yy cc = loop (fun (it1, y1, c1) => do
        let (o, it2) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it1
        match o with
        | none => ok (done y1)
        | some k =>
          let i ← Array.index_usize y1 k
          let i1 ← lift (UScalar.cast .U128 i)
          let v ← lift (core.num.U128.wrapping_add i1 c1)
          let i2 ← lift (UScalar.cast .U64 v)
          let a ← Array.update y1 k i2
          let c2 ← v >>> 64#i32
          ok (cont (it2, a, c2))) (it, yy, cc)) →
      body_loop { start := start, «end» := N } y0 c0 ⦃ res =>
        wordsNat res.val = wordsNat y0.val + 2 ^ (64 * start.val) * c0.val ⦄ := by
  intro body_loop hbl
  rw [hbl]
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => N.val - it.start.val)
    (inv := fun (it, yy, cc) =>
      it.start.val ≤ N.val ∧ it.end = N ∧ cc.val < 2 ^ 64 ∧
      wordsNat yy.val + 2 ^ (64 * it.start.val) * cc.val =
        wordsNat y0.val + 2 ^ (64 * start.val) * c0.val)
  rotate_left 1
  · exact ⟨hstart, rfl, hc0, rfl⟩
  · rintro ⟨it, yy, cc⟩ ⟨hst, hit_end, hcc, hinv⟩
    dsimp only at hst hit_end hcc hinv ⊢
    step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
    rw [hit_end] at hit1_end hstep
    by_cases hlt : it.start.val < N.val
    · simp only [hlt, ↓reduceIte] at hstep
      obtain ⟨rfl, hst1⟩ := hstep
      set k := it.start
      simp only [lift, bind_ok]
      step as ⟨yk, hyk⟩
      have hyk_lt := yk.hBounds; simp only [UScalarTy.numBits] at hyk_lt
      set v := core.num.U128.wrapping_add (UScalar.cast .U128 yk) cc
      step as ⟨yy1, hyy1⟩
      step as ⟨cc1, hcc1⟩
      have hv_eq : v.val = yk.val + cc.val := by
        rw [u128_wrapping_add_val _ _ (by rw [cast_u64_u128]; omega), cast_u64_u128]
      have hcc1_eq : cc1.val = v.val / 2 ^ 64 := by rw [hcc1, Nat.shiftRight_eq_div_pow]
      refine ⟨by omega, hit1_end, by rw [hcc1_eq, hv_eq]; omega, ?_, by omega⟩
      have hset := wordsNat_set yy.val k.val (by rw [yy.property]; exact hlt) (UScalar.cast .U64 v)
      have hyk_eq : yy.val[k.val]!.val = yk.val := by
        rw [hyk, getElem!_pos yy.val k.val (by rw [yy.property]; exact hlt)]
      rw [hyk_eq] at hset
      have hpow : 2 ^ (64 * (k.val + 1)) = 2 ^ (64 * k.val) * 2 ^ 64 := by
        rw [mul_add, mul_one, pow_add]
      have hdiv : (UScalar.cast .U64 v).val + 2 ^ 64 * cc1.val = yk.val + 0 + cc.val := by
        rw [cast_u128_u64_mod, hcc1_eq, hv_eq]; omega
      rw [hyy1, Std.Array.set_val_eq, hst1, hpow, mul_assoc, step_carry_nat hset hdiv, mul_zero, add_zero, hinv]
    · simp only [hlt, ↓reduceIte] at hstep
      subst hstep
      simp only [WP.spec_ok]
      have hN : it.start.val = N.val := by omega
      rw [hN] at hinv
      have hcc0 : cc.val = 0 := by
        by_contra hne
        have h1 : 1 ≤ cc.val := by omega
        have := Nat.mul_le_mul_left (2 ^ (64 * N.val)) h1
        omega
      rw [hcc0, mul_zero, add_zero] at hinv
      exact hinv

/-- Helper: extracting the low `446` bits of an array into an `N`-word array (`N ≥ 7`). -/
private theorem low_446_words_eq {K N : Nat} (xs : List U64) (hK : 7 ≤ xs.length)
    (_hN : 7 ≤ N) (hxsK : xs.length = K) :
    wordsNat (xs.take 6 ++ [xs[6]! &&& (2 ^ 62 - 1)#u64] ++ List.replicate (N - 7) 0#u64) =
      wordsNat xs % 2 ^ 446 := by
  have h1 : wordsNat (xs.take 6 ++ [xs[6]! &&& (2 ^ 62 - 1)#u64] ++ List.replicate (N - 7) 0#u64) =
      wordsNat (xs.take 6) + 2 ^ 384 * (xs[6]!.val % 2 ^ 62) := by
    rw [wordsNat_append, wordsNat_replicate_zero, mul_zero, add_zero, wordsNat_append,
        show (xs.take 6).length = 6 by simp; omega, wordsNat_cons, wordsNat_nil, mul_zero, add_zero]
    have hm : (xs[6]! &&& (2 ^ 62 - 1)#u64).val = xs[6]!.val % 2 ^ 62 := by
      rw [UScalar.val_and, show ((2 ^ 62 - 1)#u64).val = 2 ^ 62 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
    rw [hm]
  rw [h1]
  have hsplit : wordsNat xs =
      wordsNat (xs.take 6) + 2 ^ 384 * (xs[6]!.val % 2 ^ 62) +
        2 ^ 446 * (xs[6]!.val / 2 ^ 62 + 4 * wordsNat (xs.drop 7)) := by
    have h7 : xs = xs.take 6 ++ [xs[6]!] ++ xs.drop 7 := by
      have : xs.take 7 = xs.take 6 ++ [xs[6]!] := by
        rw [List.take_succ_eq_append_getElem (by omega), getElem!_pos xs 6 (by omega)]
      rw [← this, List.take_append_drop]
    conv_lhs => rw [h7]
    rw [wordsNat_append, wordsNat_append, show (xs.take 6).length = 6 by simp; omega,
        show (xs.take 6 ++ [xs[6]!]).length = 7 by simp; omega,
        wordsNat_cons, wordsNat_nil, mul_zero, add_zero]
    have hdm := Nat.div_add_mod xs[6]!.val (2 ^ 62)
    have h448 : (2 ^ 448 : Nat) = 2 ^ 446 * 4 := by norm_num
    have h446 : (2 ^ 446 : Nat) = 2 ^ 384 * 2 ^ 62 := by norm_num
    rw [show 64 * 6 = 384 by norm_num, show 64 * 7 = 448 by norm_num, h448, h446]
    nlinarith
  have hlt : wordsNat (xs.take 6) + 2 ^ 384 * (xs[6]!.val % 2 ^ 62) < 2 ^ 446 := by
    have hlt6 : wordsNat (xs.take 6) < 2 ^ 384 := by
      simpa [show (xs.take 6).length = 6 by simp; omega] using wordsNat_lt (xs.take 6)
    have hmod : xs[6]!.val % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by positivity)
    have : (2 ^ 446 : Nat) = 2 ^ 384 * 2 ^ 62 := by norm_num
    nlinarith
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Direct Aeneas proof of `reduce_wide15_mod_l` for any 15-word input `< 2^912`. -/
@[step]
theorem reduce_wide15_mod_l_spec (x : Array U64 15#usize) (hx : wordsNat x.val < 2 ^ 912) :
    reduce_wide15_mod_l x ⦃ out =>
      wordsNat out.val = wordsNat x.val % n448 ∧ wordsNat out.val < n448 ⦄ := by
  unfold reduce_wide15_mod_l
  have hx14_lt : x.val[14]!.val < 2 ^ 16 := by
    have hsplit : x.val = x.val.take 14 ++ [x.val[14]!] := by
      have : x.val.take 15 = x.val.take 14 ++ [x.val[14]!] := by
        rw [List.take_succ_eq_append_getElem (by rw [x.property]; scalar_tac),
            getElem!_pos x.val 14 (by rw [x.property]; scalar_tac)]
      rw [← this, List.take_of_length_le (by rw [x.property]; scalar_tac)]
    rw [hsplit, wordsNat_append, show (x.val.take 14).length = 14 by simp [x.property],
        wordsNat_cons, wordsNat_nil, mul_zero, add_zero] at hx
    have : 2 ^ 896 * x.val[14]!.val < 2 ^ 896 * 2 ^ 16 := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  -- Loop 0: extract x_hi = x >> 446 (8 words)
  have hloop0 :
      reduce_wide15_mod_l_loop0 { start := 0#usize, «end» := 8#usize } x (Array.repeat 8#usize 0#u64) ⦃ x_hi =>
        wordsNat x_hi.val = wordsNat x.val / 2 ^ 446 ⦄ := by
    unfold reduce_wide15_mod_l_loop0
    apply loop.spec_decr_nat
      (measure := fun (it, _) => 8 - it.start.val)
      (inv := fun (it, xh) =>
        it.start.val ≤ 8 ∧ it.end = 8#usize ∧
        ∀ j < it.start.val, xh.val[j]!.val =
          x.val[j + 6]!.val / 2 ^ 62 + if j + 7 < 15 then (x.val[j + 7]!.val % 2 ^ 62) * 4 else 0)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, fun _ h => by scalar_tac⟩
    · rintro ⟨it, xh⟩ ⟨hst, hit_end, hinv⟩
      dsimp only at hst hit_end hinv ⊢
      unfold reduce_wide15_mod_l_loop0.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (8#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 8 := by scalar_tac
        step as ⟨i1, hi1⟩
        step as ⟨xi6, hxi6⟩
        step as ⟨lo_part, hlo⟩
        step as ⟨i3, hi3⟩
        have hhi_branch :
            (if i3 < 15#usize then do let i4 ← Array.index_usize x i3; i4 <<< 2#i32 else ok 0#u64)
            ⦃ hp => hp.val = if i.val + 7 < 15 then (x.val[i.val + 7]!.val % 2 ^ 62) * 4 else 0 ⦄ := by
          have hsz : U64.size = 2 ^ 64 := by scalar_tac
          by_cases h15 : i3 < 15#usize
          · have h15' : i.val + 7 < 15 := by scalar_tac
            simp only [h15, h15', ↓reduceIte]
            step as ⟨xi7, hxi7⟩
            step as ⟨sh, hsh⟩
            rw [hsh, Nat.shiftLeft_eq, hsz, hxi7,
                ← getElem!_pos x.val i3.val (by rw [x.property]; scalar_tac), hi3]
            omega
          · have h15' : ¬ (i.val + 7 < 15) := by scalar_tac
            simp [h15, h15']
        step with hhi_branch as ⟨hi_part, hhi⟩
        simp only [lift, bind_ok]
        step as ⟨xh1, hxh1⟩
        have hlo_eq : lo_part.val = x.val[i.val + 6]!.val / 2 ^ 62 := by
          rw [hlo, Nat.shiftRight_eq_div_pow, hxi6,
              ← getElem!_pos x.val i1.val (by rw [x.property]; scalar_tac), hi1]
        have hor_eq : (lo_part ||| hi_part).val = lo_part.val + hi_part.val := by
          have h1 : (lo_part ||| hi_part).val = lo_part.val ||| hi_part.val := by simp
          rw [h1]
          have hlo_lt : lo_part.val < 2 ^ 2 := by
            rw [hlo_eq]; have := (x.val[i.val + 6]!).hBounds; simp only [UScalarTy.numBits] at this; omega
          have hhi_div : hi_part.val = (hi_part.val / 2 ^ 2) * 2 ^ 2 := by
            rw [hhi]; split_ifs <;> omega
          rw [hhi_div, Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlo_lt, Nat.shiftLeft_eq]
          ring
        refine ⟨by omega, hit1_end, ?_, by omega⟩
        intro j hj
        rw [hxh1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [xh.property]; omega)]
        by_cases hji : j = i.val
        · subst hji; rw [List.getElem_set_self, hor_eq, hlo_eq, hhi]
        · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos xh.val j (by rw [xh.property]; scalar_tac)]
          exact hinv j (by omega)
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h8 : it.start.val = 8 := by scalar_tac
        have hpad : wordsNat (xh.val ++ [0#u64]) = wordsNat xh.val := by
          rw [wordsNat_append, wordsNat_cons, wordsNat_nil]; simp [show (0#u64).val = 0 by rfl]
        rw [← hpad]
        apply wordsNat_div_pow446 x.val (xh.val ++ [0#u64]) (by rw [x.property]; scalar_tac)
          (by simp [x.property, xh.property])
          (fun _ => by rw [x.property]; exact lt_trans hx14_lt (by norm_num))
          (fun j hj => by
            have hj' : j < 9 := by rw [x.property] at hj; scalar_tac
            by_cases hj8 : j < 8
            · have hg : (xh.val ++ [0#u64])[j]! = xh.val[j]! := by
                rw [getElem!_pos _ j (by simp [xh.property]; omega),
                    List.getElem_append_left (by rw [xh.property]; scalar_tac),
                    ← getElem!_pos xh.val j (by rw [xh.property]; scalar_tac)]
              rw [hg, hinv j (by omega)]; rw [x.property]; rfl
            · have hj8eq : j = 8 := by omega
              subst hj8eq
              have hg : (xh.val ++ [0#u64])[8]! = 0#u64 := by
                rw [getElem!_pos _ 8 (by simp [xh.property]),
                    List.getElem_append_right (by rw [xh.property]; scalar_tac)]
                simp [xh.property]
              rw [hg, x.property]
              simp only [show (0#u64).val = 0 by rfl, show ¬ (8 + 7 < (15#usize).val) by scalar_tac,
                ↓reduceIte, add_zero]
              change 0 = x.val[14]!.val / 2 ^ 62; omega)
  step with hloop0 as ⟨x_hi, hx_hi⟩
  -- Build y = x % 2^446 in 12 words
  step with array_index_mut_range_spec (Array.repeat 12#usize 0#u64) 0#usize 6#usize (by scalar_tac) (by scalar_tac)
    as ⟨s, back, hslen, hback⟩
  step with slice_index_range_spec x 0#usize 6#usize (by scalar_tac) (by scalar_tac) as ⟨s1, hs1_val, hs1_len⟩
  step with copy_from_slice_spec core.marker.CopyU64 s s1 (by omega) as ⟨s2, hs2⟩
  step as ⟨x6, hx6⟩
  step with MASK62_spec as ⟨m62, hm62⟩
  simp only [lift, bind_ok]
  step as ⟨y_init, hy_init⟩
  have hy_init_val : wordsNat y_init.val = wordsNat x.val % 2 ^ 446 := by
    have hb_eq : (back s2).val = x.val.take 6 ++ List.replicate 6 0#u64 := by
      have := hback s2 (by rw [hs2]; exact hs1_len)
      rw [this, hs2, hs1_val]
      simp [List.slice, Array.repeat]
    have hm62_eq : m62 = (2 ^ 62 - 1)#u64 := UScalar.eq_of_val_eq (by rw [hm62]; decide)
    have hyi_list : y_init.val = x.val.take 6 ++ [x.val[6]! &&& (2 ^ 62 - 1)#u64] ++ List.replicate 5 0#u64 := by
      rw [hy_init, Std.Array.set_val_eq, show (6#usize).val = 6 by rfl, hb_eq, hm62_eq, hx6,
          ← getElem!_pos x.val 6 (by rw [x.property]; scalar_tac)]
      apply List.ext_getElem (by simp [x.property])
      intro k hk1 hk2
      have hlen6 : (x.val.take 6).length = 6 := by simp [x.property]
      by_cases hkl : k < 6
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by simp [hlen6]; omega), List.getElem_append_left (by omega)]
      · by_cases hk6 : k = 6
        · subst hk6
          rw [List.getElem_set_self, List.getElem_append_left (by simp [hlen6]),
              List.getElem_append_right (by omega)]
          simp [hlen6]
        · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega),
              List.getElem_append_right (by simp [hlen6]; omega),
              List.getElem_replicate, List.getElem_replicate]
    rw [hyi_list]
    exact @low_446_words_eq _ 12 x.val (by rw [x.property]; scalar_tac) (by omega) x.property
  -- Loop 1: y += x_hi * ORDER_C (8 iterations)
  have hx_hi_lt : wordsNat x_hi.val < 2 ^ 466 := by
    rw [hx_hi]; exact Nat.div_lt_of_lt_mul (by linarith)
  have hloop1 :
      reduce_wide15_mod_l_loop1 { start := 0#usize, «end» := 8#usize } x_hi y_init ⦃ y =>
        wordsNat y.val = wordsNat x.val % 2 ^ 446 + wordsNat x_hi.val * wordsNat ORDER_C.val ⦄ := by
    unfold reduce_wide15_mod_l_loop1
    apply loop.spec_decr_nat
      (measure := fun (it, _) => 8 - it.start.val)
      (inv := fun (it, yy) =>
        it.start.val ≤ 8 ∧ it.end = 8#usize ∧
        wordsNat yy.val = wordsNat x.val % 2 ^ 446 + wordsNat (x_hi.val.take it.start.val) * wordsNat ORDER_C.val)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, by simp [wordsNat_nil, hy_init_val]⟩
    · rintro ⟨it, yy⟩ ⟨hst, hit_end, hinv⟩
      dsimp only at hst hit_end hinv ⊢
      unfold reduce_wide15_mod_l_loop1.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (8#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 8 := by scalar_tac
        step as ⟨xhi, hxhi⟩
        simp only [lift, bind_ok]
        have hxhi_lt := xhi.hBounds; simp only [UScalarTy.numBits] at hxhi_lt
        step with mac_order_c_spec yy i (UScalar.cast .U128 xhi) 0#u128 (by scalar_tac)
          (by rw [cast_u64_u128]; exact hxhi_lt) (by norm_num)
          { start := 0#usize, «end» := 4#usize } yy 0#u128 (by scalar_tac) rfl (by norm_num)
          (by simp [wordsNat_nil]) (fun it' y' c' => reduce_wide15_mod_l_loop1_loop0 it' y' i (UScalar.cast .U128 xhi) c')
          (fun _ _ _ => rfl)
          as ⟨y1, carry, hcarry_lt, hy1_eq⟩
        simp only [mul_zero, add_zero, cast_u64_u128] at hy1_eq
        step as ⟨i2, hi2⟩
        have htake_le : wordsNat (x_hi.val.take (i.val + 1)) ≤ wordsNat x_hi.val := by
          conv_rhs => rw [← List.take_append_drop (i.val + 1) x_hi.val]
          rw [wordsNat_append]; omega
        have hy1_fit : wordsNat y1.val + 2 ^ (64 * i2.val) * carry.val < 2 ^ (64 * 12) := by
          rw [hi2, hy1_eq, hinv]
          have hsucc := wordsNat_take_succ x_hi.val i.val (by rw [x_hi.property]; exact hiv)
          have hxhi' : x_hi.val[i.val]!.val = xhi.val := by
            rw [hxhi, getElem!_pos x_hi.val i.val (by rw [x_hi.property]; exact hiv)]
          have heq_sum : wordsNat (x_hi.val.take i.val) * wordsNat ORDER_C.val +
              2 ^ (64 * i.val) * (xhi.val * wordsNat ORDER_C.val) =
              wordsNat (x_hi.val.take (i.val + 1)) * wordsNat ORDER_C.val := by
            rw [hsucc, hxhi']; ring
          rw [add_assoc, heq_sum]
          have h1 : wordsNat x.val % 2 ^ 446 < 2 ^ 446 := Nat.mod_lt _ (by positivity)
          have h2 : wordsNat (x_hi.val.take (i.val + 1)) * wordsNat ORDER_C.val < 2 ^ 466 * 2 ^ 224 :=
            Nat.mul_lt_mul_of_lt_of_lt (lt_of_le_of_lt htake_le hx_hi_lt) ORDER_C_lt
          have h3 : 2 ^ 446 + 2 ^ 466 * 2 ^ 224 < 2 ^ (64 * 12) := by decide
          omega
        step with prop_carry_u128_spec y1 i2 carry (by scalar_tac) hcarry_lt hy1_fit
          reduce_wide15_mod_l_loop1_loop1 (fun _ _ _ => rfl) as ⟨y2, hy2⟩
        refine ⟨by omega, hit1_end, ?_, by omega⟩
        rw [hst1, hy2, hi2, hy1_eq, hinv,
            wordsNat_take_succ x_hi.val i.val (by rw [x_hi.property]; exact hiv),
            hxhi, getElem!_pos x_hi.val i.val (by rw [x_hi.property]; exact hiv)]
        ring
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h8 : it.start.val = 8 := by scalar_tac
        rw [h8, List.take_of_length_le (by rw [x_hi.property]; scalar_tac)] at hinv
        exact hinv
  step with hloop1 as ⟨y, hy_eq⟩
  have hy_lt : wordsNat y.val < 2 ^ 691 := by
    rw [hy_eq]
    have h1 : wordsNat x.val % 2 ^ 446 < 2 ^ 446 := Nat.mod_lt _ (by positivity)
    have h2 : wordsNat x_hi.val * wordsNat ORDER_C.val < 2 ^ 466 * 2 ^ 224 :=
      Nat.mul_lt_mul_of_lt_of_lt hx_hi_lt ORDER_C_lt
    have h3 : 2 ^ 446 + 2 ^ 466 * 2 ^ 224 < 2 ^ 691 := by decide
    omega
  have hy_mod : wordsNat y.val % n448 = wordsNat x.val % n448 := by
    rw [hy_eq, hx_hi]; exact fold_446_mod_n448 (wordsNat x.val)
  have hy11_zero : y.val[11]!.val = 0 := by
    have hsp : y.val = y.val.take 11 ++ [y.val[11]!] := by
      have : y.val.take 12 = y.val.take 11 ++ [y.val[11]!] := by
        rw [List.take_succ_eq_append_getElem (by rw [y.property]; scalar_tac),
            getElem!_pos y.val 11 (by rw [y.property]; scalar_tac)]
      rw [← this, List.take_of_length_le (by rw [y.property]; scalar_tac)]
    rw [hsp, wordsNat_append, show (y.val.take 11).length = 11 by simp [y.property],
        wordsNat_cons, wordsNat_nil, mul_zero, add_zero] at hy_lt
    have : 2 ^ 704 * y.val[11]!.val < 2 ^ 704 * 1 := by
      have h691 : (2 ^ 691 : Nat) < 2 ^ 704 := by decide
      omega
    have : y.val[11]!.val < 1 := Nat.lt_of_mul_lt_mul_left this
    omega
  -- Loop 2: extract y_hi = y >> 446 (5 words)
  have hloop2 :
      reduce_wide15_mod_l_loop2 { start := 0#usize, «end» := 5#usize } y (Array.repeat 5#usize 0#u64) ⦃ y_hi =>
        wordsNat y_hi.val = wordsNat y.val / 2 ^ 446 ⦄ := by
    unfold reduce_wide15_mod_l_loop2
    apply loop.spec_decr_nat
      (measure := fun (it, _) => 5 - it.start.val)
      (inv := fun (it, yh) =>
        it.start.val ≤ 5 ∧ it.end = 5#usize ∧
        ∀ j < it.start.val, yh.val[j]!.val =
          y.val[j + 6]!.val / 2 ^ 62 + if j + 7 < 12 then (y.val[j + 7]!.val % 2 ^ 62) * 4 else 0)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, fun _ h => by scalar_tac⟩
    · rintro ⟨it, yh⟩ ⟨hst, hit_end, hinv⟩
      dsimp only at hst hit_end hinv ⊢
      unfold reduce_wide15_mod_l_loop2.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (5#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 5 := by scalar_tac
        step as ⟨i1, hi1⟩
        step as ⟨yi6, hyi6⟩
        step as ⟨lo_part, hlo⟩
        step as ⟨i3, hi3⟩
        have hhi_branch :
            (if i3 < 12#usize then do let i4 ← Array.index_usize y i3; i4 <<< 2#i32 else ok 0#u64)
            ⦃ hp => hp.val = if i.val + 7 < 12 then (y.val[i.val + 7]!.val % 2 ^ 62) * 4 else 0 ⦄ := by
          have hsz : U64.size = 2 ^ 64 := by scalar_tac
          by_cases h12 : i3 < 12#usize
          · have h12' : i.val + 7 < 12 := by scalar_tac
            simp only [h12, h12', ↓reduceIte]
            step as ⟨yi7, hyi7⟩
            step as ⟨sh, hsh⟩
            rw [hsh, Nat.shiftLeft_eq, hsz, hyi7,
                ← getElem!_pos y.val i3.val (by rw [y.property]; scalar_tac), hi3]
            omega
          · have h12' : ¬ (i.val + 7 < 12) := by scalar_tac
            simp [h12, h12']
        step with hhi_branch as ⟨hi_part, hhi⟩
        simp only [lift, bind_ok]
        step as ⟨yh1, hyh1⟩
        have hlo_eq : lo_part.val = y.val[i.val + 6]!.val / 2 ^ 62 := by
          rw [hlo, Nat.shiftRight_eq_div_pow, hyi6,
              ← getElem!_pos y.val i1.val (by rw [y.property]; scalar_tac), hi1]
        have hor_eq : (lo_part ||| hi_part).val = lo_part.val + hi_part.val := by
          have h1 : (lo_part ||| hi_part).val = lo_part.val ||| hi_part.val := by simp
          rw [h1]
          have hlo_lt : lo_part.val < 2 ^ 2 := by
            rw [hlo_eq]; have := (y.val[i.val + 6]!).hBounds; simp only [UScalarTy.numBits] at this; omega
          have hhi_div : hi_part.val = (hi_part.val / 2 ^ 2) * 2 ^ 2 := by
            rw [hhi]; split_ifs <;> omega
          rw [hhi_div, Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlo_lt, Nat.shiftLeft_eq]
          ring
        refine ⟨by omega, hit1_end, ?_, by omega⟩
        intro j hj
        rw [hyh1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [yh.property]; omega)]
        by_cases hji : j = i.val
        · subst hji; rw [List.getElem_set_self, hor_eq, hlo_eq, hhi]
        · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos yh.val j (by rw [yh.property]; scalar_tac)]
          exact hinv j (by omega)
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h5 : it.start.val = 5 := by scalar_tac
        have hy_take11 : wordsNat (y.val.take 11) = wordsNat y.val := by
          conv_rhs => rw [← List.take_append_drop 11 y.val]
          rw [wordsNat_append]
          have hd : y.val.drop 11 = [y.val[11]!] := by
            apply List.ext_getElem (by simp [y.property])
            intro k hk1 hk2
            have hk0 : k = 0 := by simp at hk2; omega
            subst hk0; simp
          rw [hd, wordsNat_cons, wordsNat_nil, hy11_zero]; simp
        rw [← hy_take11]
        have hy10_lt : y.val[10]!.val < 2 ^ 51 := by
          have hsp : y.val.take 11 = y.val.take 10 ++ [y.val[10]!] := by
            rw [List.take_succ_eq_append_getElem (by rw [y.property]; scalar_tac),
                getElem!_pos y.val 10 (by rw [y.property]; scalar_tac)]
          rw [← hy_take11, hsp, wordsNat_append, show (y.val.take 10).length = 10 by simp [y.property],
              wordsNat_cons, wordsNat_nil, mul_zero, add_zero] at hy_lt
          have : 2 ^ 640 * y.val[10]!.val < 2 ^ 640 * 2 ^ 51 := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hlen11 : (y.val.take 11).length = 11 := by simp [y.property]
        apply wordsNat_div_pow446 (y.val.take 11) yh.val (by omega)
          (by rw [hlen11, yh.property]; rfl)
          (fun _ => by
            rw [hlen11, getElem!_pos (y.val.take 11) 10 (by omega), List.getElem_take,
                ← getElem!_pos y.val 10 (by rw [y.property]; scalar_tac)]
            exact lt_trans hy10_lt (by norm_num))
          (fun j hj => by
            rw [hlen11] at hj ⊢
            have h1 := hinv j (by omega)
            have hg1 : (y.val.take 11)[j + 6]! = y.val[j + 6]! := by
              rw [getElem!_pos _ _ (by omega), List.getElem_take,
                  ← getElem!_pos y.val _ (by rw [y.property]; scalar_tac)]
            rw [hg1, h1]
            by_cases h11 : j + 7 < 11
            · have h12 : j + 7 < 12 := by omega
              simp only [h11, h12, ↓reduceIte]
              have hg2 : (y.val.take 11)[j + 7]! = y.val[j + 7]! := by
                rw [getElem!_pos _ _ (by omega), List.getElem_take,
                    ← getElem!_pos y.val _ (by rw [y.property]; scalar_tac)]
              rw [hg2]
            · have hj4 : j = 4 := by omega
              subst hj4
              simp only [show ¬ (4 + 7 < 11) by omega, show 4 + 7 < 12 by omega, ↓reduceIte]
              change y.val[10]!.val / 2 ^ 62 + y.val[11]!.val % 2 ^ 62 * 4 = y.val[10]!.val / 2 ^ 62 + 0
              rw [hy11_zero]; norm_num)
  step with hloop2 as ⟨y_hi, hy_hi⟩
  -- Build z = y % 2^446 in 9 words
  step with array_index_mut_range_spec (Array.repeat 9#usize 0#u64) 0#usize 6#usize (by scalar_tac) (by scalar_tac)
    as ⟨s3, back1, hs3len, hback1⟩
  step with slice_index_range_spec y 0#usize 6#usize (by scalar_tac) (by scalar_tac) as ⟨s4, hs4_val, hs4_len⟩
  step with copy_from_slice_spec core.marker.CopyU64 s3 s4 (by omega) as ⟨s5, hs5⟩
  step as ⟨y6, hy6⟩
  step as ⟨z_init, hz_init⟩
  have hz_init_val : wordsNat z_init.val = wordsNat y.val % 2 ^ 446 := by
    have hb_eq : (back1 s5).val = y.val.take 6 ++ List.replicate 3 0#u64 := by
      have := hback1 s5 (by rw [hs5]; exact hs4_len)
      rw [this, hs5, hs4_val]; simp [List.slice, Array.repeat]
    have hm62_eq : m62 = (2 ^ 62 - 1)#u64 := UScalar.eq_of_val_eq (by rw [hm62]; decide)
    have hzi_list : z_init.val = y.val.take 6 ++ [y.val[6]! &&& (2 ^ 62 - 1)#u64] ++ List.replicate 2 0#u64 := by
      rw [hz_init, Std.Array.set_val_eq, show (6#usize).val = 6 by rfl, hb_eq, hm62_eq, hy6,
          ← getElem!_pos y.val 6 (by rw [y.property]; scalar_tac)]
      apply List.ext_getElem (by simp [y.property])
      intro k hk1 hk2
      have hlen6 : (y.val.take 6).length = 6 := by simp [y.property]
      by_cases hkl : k < 6
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega),
            List.getElem_append_left (by simp [hlen6]; omega), List.getElem_append_left (by omega)]
      · by_cases hk6 : k = 6
        · subst hk6
          rw [List.getElem_set_self, List.getElem_append_left (by simp [hlen6]),
              List.getElem_append_right (by omega)]
          simp [hlen6]
        · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega),
              List.getElem_append_right (by simp [hlen6]; omega),
              List.getElem_replicate, List.getElem_replicate]
    rw [hzi_list]
    exact @low_446_words_eq _ 9 y.val (by rw [y.property]; scalar_tac) (by omega) y.property
  -- Loop 3: z += y_hi * ORDER_C (5 iterations)
  have hy_hi_lt : wordsNat y_hi.val < 2 ^ 245 := by
    rw [hy_hi]; exact Nat.div_lt_of_lt_mul (by linarith)
  have hloop3 :
      reduce_wide15_mod_l_loop3 { start := 0#usize, «end» := 5#usize } y_hi z_init ⦃ z =>
        wordsNat z.val = wordsNat y.val % 2 ^ 446 + wordsNat y_hi.val * wordsNat ORDER_C.val ⦄ := by
    unfold reduce_wide15_mod_l_loop3
    apply loop.spec_decr_nat
      (measure := fun (it, _) => 5 - it.start.val)
      (inv := fun (it, zz) =>
        it.start.val ≤ 5 ∧ it.end = 5#usize ∧
        wordsNat zz.val = wordsNat y.val % 2 ^ 446 + wordsNat (y_hi.val.take it.start.val) * wordsNat ORDER_C.val)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, by simp [wordsNat_nil, hz_init_val]⟩
    · rintro ⟨it, zz⟩ ⟨hst, hit_end, hinv⟩
      dsimp only at hst hit_end hinv ⊢
      unfold reduce_wide15_mod_l_loop3.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (5#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 5 := by scalar_tac
        step as ⟨yhi, hyhi⟩
        simp only [lift, bind_ok]
        have hyhi_lt := yhi.hBounds; simp only [UScalarTy.numBits] at hyhi_lt
        step with mac_order_c_spec zz i (UScalar.cast .U128 yhi) 0#u128 (by scalar_tac)
          (by rw [cast_u64_u128]; exact hyhi_lt) (by norm_num)
          { start := 0#usize, «end» := 4#usize } zz 0#u128 (by scalar_tac) rfl (by norm_num)
          (by simp [wordsNat_nil]) (fun it' z' c' => reduce_wide15_mod_l_loop3_loop0 it' z' i (UScalar.cast .U128 yhi) c')
          (fun _ _ _ => rfl)
          as ⟨z1, carry, hcarry_lt, hz1_eq⟩
        simp only [mul_zero, add_zero, cast_u64_u128] at hz1_eq
        step as ⟨i2, hi2⟩
        have htake_le : wordsNat (y_hi.val.take (i.val + 1)) ≤ wordsNat y_hi.val := by
          conv_rhs => rw [← List.take_append_drop (i.val + 1) y_hi.val]
          rw [wordsNat_append]; omega
        have hz1_fit : wordsNat z1.val + 2 ^ (64 * i2.val) * carry.val < 2 ^ (64 * 9) := by
          rw [hi2, hz1_eq, hinv]
          have hsucc := wordsNat_take_succ y_hi.val i.val (by rw [y_hi.property]; exact hiv)
          have hyhi' : y_hi.val[i.val]!.val = yhi.val := by
            rw [hyhi, getElem!_pos y_hi.val i.val (by rw [y_hi.property]; exact hiv)]
          have heq_sum : wordsNat (y_hi.val.take i.val) * wordsNat ORDER_C.val +
              2 ^ (64 * i.val) * (yhi.val * wordsNat ORDER_C.val) =
              wordsNat (y_hi.val.take (i.val + 1)) * wordsNat ORDER_C.val := by
            rw [hsucc, hyhi']; ring
          rw [add_assoc, heq_sum]
          have h1 : wordsNat y.val % 2 ^ 446 < 2 ^ 446 := Nat.mod_lt _ (by positivity)
          have h2 : wordsNat (y_hi.val.take (i.val + 1)) * wordsNat ORDER_C.val < 2 ^ 245 * 2 ^ 224 :=
            Nat.mul_lt_mul_of_lt_of_lt (lt_of_le_of_lt htake_le hy_hi_lt) ORDER_C_lt
          have h3 : 2 ^ 446 + 2 ^ 245 * 2 ^ 224 < 2 ^ (64 * 9) := by decide
          omega
        step with prop_carry_u128_spec z1 i2 carry (by scalar_tac) hcarry_lt hz1_fit
          reduce_wide15_mod_l_loop3_loop1 (fun _ _ _ => rfl) as ⟨z2, hz2⟩
        refine ⟨by omega, hit1_end, ?_, by omega⟩
        rw [hst1, hz2, hi2, hz1_eq, hinv,
            wordsNat_take_succ y_hi.val i.val (by rw [y_hi.property]; exact hiv),
            hyhi, getElem!_pos y_hi.val i.val (by rw [y_hi.property]; exact hiv)]
        ring
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h5 : it.start.val = 5 := by scalar_tac
        rw [h5, List.take_of_length_le (by rw [y_hi.property]; scalar_tac)] at hinv
        exact hinv
  step with hloop3 as ⟨z, hz_eq⟩
  have hz_lt : wordsNat z.val < 2 ^ 470 := by
    rw [hz_eq]
    have h1 : wordsNat y.val % 2 ^ 446 < 2 ^ 446 := Nat.mod_lt _ (by positivity)
    have h2 : wordsNat y_hi.val * wordsNat ORDER_C.val < 2 ^ 245 * 2 ^ 224 :=
      Nat.mul_lt_mul_of_lt_of_lt hy_hi_lt ORDER_C_lt
    have h3 : 2 ^ 446 + 2 ^ 245 * 2 ^ 224 < 2 ^ 470 := by decide
    omega
  have hz_mod : wordsNat z.val % n448 = wordsNat x.val % n448 := by
    rw [hz_eq, hy_hi, fold_446_mod_n448, hy_mod]
  -- Extract z_hi = z >> 446 (single U64, since z < 2^470 => z[8] = 0 and z[7] < 2^22)
  step as ⟨z6, hz6⟩; step as ⟨i6, hi6⟩; step as ⟨z7, hz7⟩; step as ⟨i8, hi8⟩
  step as ⟨z0, hz0⟩; step as ⟨z1, hz1⟩; step as ⟨z2, hz2⟩; step as ⟨z3, hz3⟩
  step as ⟨z4, hz4⟩; step as ⟨z5, hz5⟩
  have hz_get : ∀ k (hk : k < 9), z.val[k]'(by rw [z.property]; exact hk) = z.val[k]! := fun k hk =>
    (getElem!_pos z.val k (by rw [z.property]; exact hk)).symm
  have hz8_zero : z.val[8]!.val = 0 := by
    have hsp : z.val = z.val.take 8 ++ [z.val[8]!] := by
      have : z.val.take 9 = z.val.take 8 ++ [z.val[8]!] := by
        rw [List.take_succ_eq_append_getElem (by rw [z.property]; scalar_tac),
            getElem!_pos z.val 8 (by rw [z.property]; scalar_tac)]
      rw [← this, List.take_of_length_le (by rw [z.property]; scalar_tac)]
    rw [hsp, wordsNat_append, show (z.val.take 8).length = 8 by simp [z.property],
        wordsNat_cons, wordsNat_nil, mul_zero, add_zero] at hz_lt
    have : 2 ^ 512 * z.val[8]!.val < 2 ^ 512 * 1 := by
      have h470 : (2 ^ 470 : Nat) < 2 ^ 512 := by decide
      omega
    have : z.val[8]!.val < 1 := Nat.lt_of_mul_lt_mul_left this
    omega
  have hz7_lt : z.val[7]!.val < 2 ^ 22 := by
    have hsp : z.val = z.val.take 7 ++ [z.val[7]!, z.val[8]!] := by
      apply List.ext_getElem (by simp [z.property])
      intro k hk1 hk2
      have h7 : (z.val.take 7).length = 7 := by simp [z.property]
      by_cases hkl : k < 7
      · rw [List.getElem_append_left (by omega), List.getElem_take]
      · rw [List.getElem_append_right (by omega)]
        have : k = 7 ∨ k = 8 := by rw [z.property] at hk1; scalar_tac
        rcases this with rfl | rfl
        · simp only [h7, Nat.sub_self, List.getElem_cons_zero]; exact hz_get 7 (by omega)
        · simp only [h7, show 8 - 7 = 1 by rfl, List.getElem_cons_succ, List.getElem_cons_zero]; exact hz_get 8 (by omega)
    rw [hsp, wordsNat_append, show (z.val.take 7).length = 7 by simp [z.property],
        wordsNat_cons, wordsNat_cons, wordsNat_nil, hz8_zero] at hz_lt
    have : 2 ^ 448 * z.val[7]!.val < 2 ^ 448 * 2 ^ 22 := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hz_hi_eq : (i6 ||| i8).val = wordsNat z.val / 2 ^ 446 := by
    have hsz : U64.size = 2 ^ 64 := by scalar_tac
    have hi6_v : i6.val = z.val[6]!.val / 2 ^ 62 := by
      rw [hi6, Nat.shiftRight_eq_div_pow, hz6, hz_get 6 (by omega)]
    have hi8_v : i8.val = z.val[7]!.val * 4 := by
      rw [hi8, Nat.shiftLeft_eq, hsz, hz7, hz_get 7 (by omega), Nat.mod_eq_of_lt (by omega)]
    have hor : (i6 ||| i8).val = i6.val + i8.val := by
      have h1 : (i6 ||| i8).val = i6.val ||| i8.val := by simp
      rw [h1]
      have hlo_lt : i6.val < 2 ^ 2 := by
        rw [hi6_v]; have := (z.val[6]!).hBounds; simp only [UScalarTy.numBits] at this; omega
      have hhi_div : i8.val = (i8.val / 2 ^ 2) * 2 ^ 2 := by rw [hi8_v]; omega
      rw [hhi_div, Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlo_lt, Nat.shiftLeft_eq]
      ring
    rw [hor, hi6_v, hi8_v]
    have hz_take8 : wordsNat (z.val.take 8) = wordsNat z.val := by
      conv_rhs => rw [← List.take_append_drop 8 z.val]
      rw [wordsNat_append]
      have hd : z.val.drop 8 = [z.val[8]!] := by
        apply List.ext_getElem (by simp [z.property])
        intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0; simp only [List.getElem_drop, add_zero, List.getElem_cons_zero]; exact hz_get 8 (by omega)
      rw [hd, wordsNat_cons, wordsNat_nil, hz8_zero]; simp
    have hsp : wordsNat z.val = wordsNat (z.val.take 6) + 2 ^ 384 * z.val[6]!.val + 2 ^ 448 * z.val[7]!.val := by
      rw [← hz_take8]
      have h8 : z.val.take 8 = z.val.take 6 ++ [z.val[6]!, z.val[7]!] := by
        apply List.ext_getElem (by simp [z.property])
        intro k hk1 hk2
        have h6 : (z.val.take 6).length = 6 := by simp [z.property]
        by_cases hkl : k < 6
        · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by omega), List.getElem_take]
          have : k = 6 ∨ k = 7 := by simp [z.property] at hk1; omega
          rcases this with rfl | rfl
          · simp only [h6, Nat.sub_self, List.getElem_cons_zero]; exact hz_get 6 (by omega)
          · simp only [h6, show 7 - 6 = 1 by rfl, List.getElem_cons_succ, List.getElem_cons_zero]; exact hz_get 7 (by omega)
      rw [h8, wordsNat_append, show (z.val.take 6).length = 6 by simp [z.property],
          wordsNat_cons, wordsNat_cons, wordsNat_nil]
      ring
    have hlt6 : wordsNat (z.val.take 6) < 2 ^ 384 := by
      simpa [show (z.val.take 6).length = 6 by simp [z.property]] using wordsNat_lt (z.val.take 6)
    have hdm := Nat.div_add_mod z.val[6]!.val (2 ^ 62)
    have h448 : (2 ^ 448 : Nat) = 2 ^ 446 * 4 := by norm_num
    have h446 : (2 ^ 446 : Nat) = 2 ^ 384 * 2 ^ 62 := by norm_num
    have hmod_lt : wordsNat (z.val.take 6) + 2 ^ 384 * (z.val[6]!.val % 2 ^ 62) < 2 ^ 446 := by
      have : z.val[6]!.val % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by positivity)
      nlinarith
    have hrew : wordsNat z.val =
        (wordsNat (z.val.take 6) + 2 ^ 384 * (z.val[6]!.val % 2 ^ 62)) +
        2 ^ 446 * (z.val[6]!.val / 2 ^ 62 + z.val[7]!.val * 4) := by linarith
    rw [hrew, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hmod_lt, zero_add]
  have hz_hi_lt : (i6 ||| i8).val < 2 ^ 24 := by
    rw [hz_hi_eq]; exact Nat.div_lt_of_lt_mul (by linarith)
  set w0 := Array.make 7#usize [z0, z1, z2, z3, z4, z5, z6 &&& m62]
  have hw0_val : wordsNat w0.val = wordsNat z.val % 2 ^ 446 := by
    have hm62_eq : m62 = (2 ^ 62 - 1)#u64 := UScalar.eq_of_val_eq (by rw [hm62]; decide)
    have hw0_list : w0.val = z.val.take 6 ++ [z.val[6]! &&& (2 ^ 62 - 1)#u64] ++ List.replicate 0 0#u64 := by
      apply List.ext_getElem (by simp [w0, z.property])
      intro k hk1 hk2
      have hk7 : k < 7 := by simp [w0] at hk1; exact hk1
      interval_cases k
      · simp only [w0, hz0, List.replicate_zero, List.append_nil]; simp [List.getElem_append_left, List.getElem_take]
      · simp only [w0, hz1, List.replicate_zero, List.append_nil]; simp [List.getElem_append_left, List.getElem_take]
      · simp only [w0, hz2, List.replicate_zero, List.append_nil]; simp [List.getElem_append_left, List.getElem_take]
      · simp only [w0, hz3, List.replicate_zero, List.append_nil]; simp [List.getElem_append_left, List.getElem_take]
      · simp only [w0, hz4, List.replicate_zero, List.append_nil]; simp [List.getElem_append_left, List.getElem_take]
      · simp only [w0, hz5, List.replicate_zero, List.append_nil]; simp [List.getElem_append_left, List.getElem_take]
      · simp only [w0, hz6, hm62_eq, List.replicate_zero, List.append_nil]
        rw [List.getElem_append_right (by simp [z.property])]
        simp only [show (z.val.take 6).length = 6 by simp [z.property], Nat.sub_self, List.getElem_cons_zero]
        exact congrArg (· &&& (2 ^ 62 - 1)#u64) (hz_get 6 (by omega))
    rw [hw0_list]
    exact @low_446_words_eq _ 7 z.val (by rw [z.property]; scalar_tac) (by omega) z.property
  -- Loop 4: w += z_hi * ORDER_C
  have hloop4 :
      reduce_wide15_mod_l_loop4 { start := 0#usize, «end» := 4#usize } w0
        (UScalar.cast .U128 (i6 ||| i8)) 0#u128 ⦃ out =>
        out.2.val < 2 ^ 64 ∧
        wordsNat out.1.val + 2 ^ 256 * out.2.val =
          wordsNat w0.val + (i6 ||| i8).val * wordsNat ORDER_C.val ⦄ := by
    unfold reduce_wide15_mod_l_loop4
    set zh : U128 := UScalar.cast .U128 (i6 ||| i8)
    have hzh_v : zh.val = (i6 ||| i8).val := cast_u64_u128 _
    apply loop.spec_decr_nat
      (measure := fun (it, _, _) => 4 - it.start.val)
      (inv := fun (it, ww, cr) =>
        it.start.val ≤ 4 ∧ it.end = 4#usize ∧ cr.val < 2 ^ 64 ∧
        wordsNat ww.val + 2 ^ (64 * it.start.val) * cr.val =
          wordsNat w0.val + zh.val * wordsNat (ORDER_C.val.take it.start.val))
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, by norm_num, by simp [wordsNat_nil]⟩
    · rintro ⟨it, ww, cr⟩ ⟨hst, hit_end, hcr_lt, hinv⟩
      dsimp only at hst hit_end hcr_lt hinv ⊢
      unfold reduce_wide15_mod_l_loop4.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (4#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set j := it.start
        have hjv : j.val < 4 := by scalar_tac
        step as ⟨wi, hwi⟩
        simp only [lift, bind_ok]
        step as ⟨ci, hci⟩
        have hwi_c : (UScalar.cast .U128 wi).val = wi.val := cast_u64_u128 wi
        have hci_c : (UScalar.cast .U128 ci).val = ci.val := cast_u64_u128 ci
        have hwi_lt : wi.val < 2 ^ 64 := by have := wi.hBounds; simp only [UScalarTy.numBits] at this; exact this
        have hci_lt : ci.val < 2 ^ 64 := by have := ci.hBounds; simp only [UScalarTy.numBits] at this; exact this
        have hzh_lt : zh.val < 2 ^ 24 := by rw [hzh_v]; exact hz_hi_lt
        have hmul_lt : zh.val * ci.val < 2 ^ 24 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hzh_lt hci_lt
        set prod := core.num.U128.wrapping_mul zh (UScalar.cast .U128 ci)
        set sum1 := core.num.U128.wrapping_add (UScalar.cast .U128 wi) prod
        set v := core.num.U128.wrapping_add sum1 cr
        step as ⟨ww1, hww1⟩
        step as ⟨cr1, hcr1⟩
        have hprod : prod.val = zh.val * ci.val := by
          rw [u128_wrapping_mul_val _ _ (by rw [hci_c]; omega), hci_c]
        have hsum1 : sum1.val = wi.val + zh.val * ci.val := by
          rw [u128_wrapping_add_val _ _ (by rw [hwi_c, hprod]; omega), hwi_c, hprod]
        have hv_eq : v.val = wi.val + zh.val * ci.val + cr.val := by
          rw [u128_wrapping_add_val _ _ (by rw [hsum1]; omega), hsum1]
        have hv_lt : v.val < 2 ^ 128 := by
          rw [hv_eq]; have : zh.val * ci.val < 2 ^ 24 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hzh_lt hci_lt; omega
        have hcr1_v : cr1.val = v.val / 2 ^ 64 := by rw [hcr1, Nat.shiftRight_eq_div_pow]
        have hlo_v : (UScalar.cast .U64 v).val = v.val % 2 ^ 64 := cast_u128_u64_mod v
        have hww1_val : wordsNat ww1.val + 2 ^ (64 * j.val) * wi.val =
            wordsNat ww.val + 2 ^ (64 * j.val) * (v.val % 2 ^ 64) := by
          have hj7 : j.val < ww.val.length := by
            have h7v : (7#usize).val = 7 := rfl
            rw [ww.property]; omega
          have h := wordsNat_set ww.val j.val hj7 (UScalar.cast .U64 v)
          rw [hlo_v] at h
          rw [hww1, Std.Array.set_val_eq, hwi, ← getElem!_pos ww.val j.val hj7]
          exact h
        have hci_eq : ORDER_C.val[j.val]!.val = ci.val := by
          rw [hci, getElem!_pos ORDER_C.val j.val (by rw [ORDER_C.property]; exact hjv)]
        refine ⟨by omega, hit1_end, by rw [hcr1_v]; exact Nat.div_lt_of_lt_mul (by omega), ?_, by omega⟩
        rw [hst1, wordsNat_take_succ ORDER_C.val j.val (by rw [ORDER_C.property]; exact hjv),
            hci_eq, mul_add zh.val, ← add_assoc, ← hinv]
        have hpow2 : 2 ^ (64 * (j.val + 1)) = 2 ^ (64 * j.val) * 2 ^ 64 := by
          rw [mul_add, mul_one, pow_add]
        have hdm : v.val % 2 ^ 64 + 2 ^ 64 * cr1.val = wi.val + zh.val * ci.val + cr.val := by
          rw [hcr1_v, ← hv_eq, Nat.mod_add_div]
        have hmul_dm : 2 ^ (64 * j.val) * (v.val % 2 ^ 64) + 2 ^ (64 * (j.val + 1)) * cr1.val =
            2 ^ (64 * j.val) * wi.val + 2 ^ (64 * j.val) * (zh.val * ci.val) + 2 ^ (64 * j.val) * cr.val := by
          rw [hpow2, mul_assoc, ← Nat.mul_add, hdm, Nat.mul_add, Nat.mul_add]
        have hmul_c : zh.val * (2 ^ (64 * j.val) * ci.val) = 2 ^ (64 * j.val) * (zh.val * ci.val) := by ring
        have hpow_j : 2 ^ (64 * j.val + 64 * 1) = 2 ^ (64 * (j.val + 1)) := by ring_nf
        rw [hmul_c]; linarith [hww1_val, hmul_dm, hpow_j]
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h4 : it.start.val = 4 := by scalar_tac
        rw [h4, List.take_of_length_le (by rw [ORDER_C.property]; scalar_tac)] at hinv
        exact ⟨hcr_lt, by simpa [hzh_v] using hinv⟩
  step with hloop4 as ⟨w, carry, hcarry_lt, hw_eq⟩
  -- Loop 5: carry propagation through w[4..7]
  have hw_final_lt : wordsNat w0.val + (i6 ||| i8).val * wordsNat ORDER_C.val < 2 * n448 := by
    rw [hw0_val]
    have h1 : wordsNat z.val % 2 ^ 446 < 2 ^ 446 := Nat.mod_lt _ (by positivity)
    have h2 : (i6 ||| i8).val * wordsNat ORDER_C.val < 2 ^ 24 * 2 ^ 224 :=
      Nat.mul_lt_mul_of_lt_of_lt hz_hi_lt ORDER_C_lt
    have h3 : 2 ^ 446 + 2 ^ 24 * 2 ^ 224 < 2 * n448 := by unfold n448; decide
    omega
  have h2n_lt : 2 * n448 < 2 ^ 448 := by unfold n448; decide
  have hloop5 :
      reduce_wide15_mod_l_loop5 w carry 4#usize ⦃ w1 =>
        wordsNat w1.val = wordsNat w0.val + (i6 ||| i8).val * wordsNat ORDER_C.val ⦄ := by
    unfold reduce_wide15_mod_l_loop5
    apply loop.spec_decr_nat
      (measure := fun (_, _, k) => 7 - k.val)
      (inv := fun (ww, cc, k) =>
        k.val ≤ 7 ∧ cc.val < 2 ^ 64 ∧
        wordsNat ww.val + 2 ^ (64 * k.val) * cc.val =
          wordsNat w0.val + (i6 ||| i8).val * wordsNat ORDER_C.val)
    rotate_left 1
    · exact ⟨by scalar_tac, hcarry_lt, hw_eq⟩
    · rintro ⟨ww, cc, k⟩ ⟨hk, hcc, hinv⟩
      dsimp only at hk hcc hinv ⊢
      unfold reduce_wide15_mod_l_loop5.body
      by_cases hlt : k < 7#usize
      · simp only [hlt, ↓reduceIte, lift, bind_ok]
        have hkv : k.val < 7 := by scalar_tac
        step as ⟨wk, hwk⟩
        have hwk_lt := wk.hBounds; simp only [UScalarTy.numBits] at hwk_lt
        set v := core.num.U128.wrapping_add (UScalar.cast .U128 wk) cc
        step as ⟨ww1, hww1⟩
        step as ⟨cc1, hcc1⟩
        step as ⟨k1, hk1⟩; · scalar_tac
        have hv_eq : v.val = wk.val + cc.val := by
          rw [u128_wrapping_add_val _ _ (by rw [cast_u64_u128]; omega), cast_u64_u128]
        have hcc1_eq : cc1.val = v.val / 2 ^ 64 := by rw [hcc1, Nat.shiftRight_eq_div_pow]
        refine ⟨by omega, by rw [hcc1_eq, hv_eq]; omega, ?_, by omega⟩
        have hset := wordsNat_set ww.val k.val (by rw [ww.property]; exact hkv) (UScalar.cast .U64 v)
        have hwk_eq : ww.val[k.val]!.val = wk.val := by
          rw [hwk, getElem!_pos ww.val k.val (by rw [ww.property]; exact hkv)]
        rw [hwk_eq] at hset
        have hpow : 2 ^ (64 * (k.val + 1)) = 2 ^ (64 * k.val) * 2 ^ 64 := by
          rw [mul_add, mul_one, pow_add]
        have hdiv : (UScalar.cast .U64 v).val + 2 ^ 64 * cc1.val = wk.val + 0 + cc.val := by
          rw [cast_u128_u64_mod, hcc1_eq, hv_eq]; omega
        rw [hww1, Std.Array.set_val_eq, hk1, hpow, mul_assoc, step_carry_nat hset hdiv, mul_zero, add_zero, hinv]
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hk7 : k.val = 7 := by scalar_tac
        rw [hk7] at hinv
        have hcc0 : cc.val = 0 := by
          by_contra hne
          have h1 : 1 ≤ cc.val := by omega
          have := Nat.mul_le_mul_left (2 ^ 448) h1
          omega
        rw [hcc0, mul_zero, add_zero] at hinv
        exact hinv
  step with hloop5 as ⟨w1, hw1⟩
  step with ct_sub_if_ge_spec w1 ORDER_WORDS as ⟨w2, hw2⟩
  step with ct_sub_if_ge_spec w2 ORDER_WORDS as ⟨w3, hw3⟩
  rw [ORDER_WORDS_val] at hw2 hw3
  have hw1_mod : wordsNat w1.val % n448 = wordsNat x.val % n448 := by
    rw [hw1, hw0_val, hz_hi_eq, fold_446_mod_n448, hz_mod]
  have hw1_lt : wordsNat w1.val < 2 * n448 := by rw [hw1]; exact hw_final_lt
  have hw3_lt : wordsNat w3.val < n448 := by rw [hw3]; split_ifs at hw2 ⊢ <;> omega
  have hw3_mod : wordsNat w3.val % n448 = wordsNat w1.val % n448 := by
    have hsub : ∀ a : Nat, n448 ≤ a → (a - n448) % n448 = a % n448 := by
      intro a h; conv_rhs => rw [show a = (a - n448) + n448 by omega]; rw [Nat.add_mod_right]
    rw [hw3]
    by_cases h1 : n448 ≤ wordsNat w2.val <;> by_cases h2 : n448 ≤ wordsNat w1.val <;>
      simp only [h1, h2, ↓reduceIte] at hw2 ⊢
    · rw [hsub _ h1, hw2, hsub _ h2]
    · rw [hsub _ h1, hw2]
    · rw [hw2, hsub _ h2]
    · rw [hw2]
  exact ⟨by rw [← Nat.mod_eq_of_lt hw3_lt, hw3_mod, hw1_mod], hw3_lt⟩

@[step]
theorem scalar_reduce_wide_114_spec (input : Array U8 114#usize) :
    scalar_reduce_wide_114 input ⦃ out =>
      leNat out.val = leNat input.val % n448 ∧ leNat out.val < n448 ⦄ := by
  unfold scalar_reduce_wide_114
  have hloop :
      scalar_reduce_wide_114_loop input (Array.repeat 15#usize 0#u64) 0#usize ⦃ w =>
        wordsNat (w.val.take 14) = leNat (input.val.take 112) ∧ w.val[14]! = 0#u64 ⦄ := by
    unfold scalar_reduce_wide_114_loop
    apply loop.spec_decr_nat
      (measure := fun (_, i) => 14 - i.val)
      (inv := fun (w, i) =>
        i.val ≤ 14 ∧ wordsNat (w.val.take i.val) = leNat (input.val.take (8 * i.val)) ∧
        w.val[14]! = 0#u64)
    rotate_left 1
    · exact ⟨by scalar_tac, by simp [wordsNat_nil, leNat_nil], by simp [Array.repeat]⟩
    · rintro ⟨w, i⟩ ⟨hi, hinv, h14⟩
      dsimp only at hi hinv h14 ⊢
      unfold scalar_reduce_wide_114_loop.body
      by_cases hlt : i < 14#usize
      · simp only [hlt, ↓reduceIte, lift, bind_ok]
        have hiv : i.val < 14 := by scalar_tac
        step as ⟨o, ho⟩
        step as ⟨b0, hb0⟩; step as ⟨o1, ho1⟩; step as ⟨b1, hb1⟩
        step as ⟨o2, ho2⟩; step as ⟨b2, hb2⟩
        step as ⟨o3, ho3⟩; step as ⟨b3, hb3⟩
        step as ⟨o4, ho4⟩; step as ⟨b4, hb4⟩
        step as ⟨o5, ho5⟩; step as ⟨b5, hb5⟩
        step as ⟨o6, ho6⟩; step as ⟨b6, hb6⟩
        step as ⟨o7, ho7⟩; step as ⟨b7, hb7⟩
        step as ⟨w1, hw1⟩
        step as ⟨i1, hi1⟩
        set chunk := [b0, b1, b2, b3, b4, b5, b6, b7]
        set word := core.num.U64.from_le_bytes (Array.make 8#usize chunk (by rfl))
        have hword_val : word.val = leNat chunk := by
          apply val_of_fromLEBytes chunk word (h := by simp [chunk]); rfl
        have htake_b : input.val.take (8 * (i.val + 1)) = input.val.take (8 * i.val) ++ chunk := by
          have hlen_b : input.val.length = 114 := input.property
          apply List.ext_getElem (by simp [chunk, hlen_b]; omega)
          intro k hk1 hk2
          have htk : (input.val.take (8 * i.val)).length = 8 * i.val := by simp [hlen_b]; omega
          by_cases hkl : k < 8 * i.val
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
          · rw [List.getElem_append_right (by omega), List.getElem_take]
            have hrem : k - 8 * i.val < 8 := by simp [hlen_b] at hk1; omega
            interval_cases hr : k - 8 * i.val
            · simp only [htk, hr]; simp [chunk, hb0, show k = o.val by omega]
            · simp only [htk, hr]; simp [chunk, hb1, show k = o1.val by omega]
            · simp only [htk, hr]; simp [chunk, hb2, show k = o2.val by omega]
            · simp only [htk, hr]; simp [chunk, hb3, show k = o3.val by omega]
            · simp only [htk, hr]; simp [chunk, hb4, show k = o4.val by omega]
            · simp only [htk, hr]; simp [chunk, hb5, show k = o5.val by omega]
            · simp only [htk, hr]; simp [chunk, hb6, show k = o6.val by omega]
            · simp only [htk, hr]; simp [chunk, hb7, show k = o7.val by omega]
        have htake_w : w1.val.take (i.val + 1) = w.val.take i.val ++ [word] := by
          have hlen_w : w.val.length = 15 := w.property
          rw [hw1, Std.Array.set_val_eq]
          apply List.ext_getElem (by simp [hlen_w]; omega)
          intro k hk1 hk2
          have htk : (w.val.take i.val).length = i.val := by simp [hlen_w]; omega
          by_cases hkl : k < i.val
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take,
                List.getElem_set_ne (by omega)]
          · have hki : k = i.val := by simp [hlen_w] at hk1; omega
            subst hki
            rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_set_self]
            simp [htk, word, chunk]
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hi1, htake_w, htake_b, wordsNat_append, leNat_append, hinv, wordsNat_cons, wordsNat_nil,
              mul_zero, add_zero, hword_val, show (w.val.take i.val).length = i.val by simp [w.property]; omega,
              show (input.val.take (8 * i.val)).length = 8 * i.val by simp [input.property]; omega,
              show 8 * (8 * i.val) = 64 * i.val by ring]
        · rw [hw1, Std.Array.set_val_eq, getElem!_pos _ 14 (by simp [w.property]),
              List.getElem_set_ne (by omega), ← getElem!_pos w.val 14 (by rw [w.property]; scalar_tac)]
          exact h14
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hi14 : i.val = 14 := by scalar_tac
        rw [hi14] at hinv; exact ⟨hinv, h14⟩
  step with hloop as ⟨w1, hw1_take, _⟩
  step as ⟨b112, hb112⟩; step as ⟨b113, hb113⟩
  simp only [lift, bind_ok]
  step as ⟨w2, hw2⟩
  have hw2_eq : wordsNat w2.val = leNat input.val := by
    set u16 := core.num.U16.from_le_bytes (Array.make 2#usize [b112, b113])
    have hu16_val : u16.val = leNat [b112, b113] := by
      show u16.bv.toNat = _
      have hbv : u16.bv = (BitVec.fromLEBytes ([b112, b113].map U8.bv)).cast (by simp) := rfl
      rw [hbv, BitVec.toNat_cast, toNat_fromLEBytes]
      simp [leNat]
    have hfrom_u64 : (core.convert.num.FromU64U16.from u16).val = u16.val := by
      have hu := u16.hBounds; simp only [UScalarTy.numBits] at hu
      show (UScalar.cast .U64 u16).val = u16.val
      rw [UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 by rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have hw2_list : w2.val = w1.val.take 14 ++ [core.convert.num.FromU64U16.from u16] := by
      rw [hw2, Std.Array.set_val_eq, show (14#usize).val = 14 by rfl]
      apply List.ext_getElem (by simp [w1.property])
      intro k hk1 hk2
      have h14 : (w1.val.take 14).length = 14 := by simp [w1.property]
      by_cases hkl : k < 14
      · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_set_ne (by omega)]
      · have hk14 : k = 14 := by simp [w1.property] at hk1; omega
        subst hk14; rw [List.getElem_append_right (by omega), List.getElem_set_self]; simp [h14]
    have hinp_list : input.val = input.val.take 112 ++ [b112, b113] := by
      apply List.ext_getElem (by simp [input.property])
      intro k hk1 hk2
      have h112 : (input.val.take 112).length = 112 := by simp [input.property]
      by_cases hkl : k < 112
      · rw [List.getElem_append_left (by omega), List.getElem_take]
      · rw [List.getElem_append_right (by omega)]
        have : k = 112 ∨ k = 113 := by rw [input.property] at hk1; scalar_tac
        rcases this with rfl | rfl <;> simp [h112, hb112, hb113]
    rw [hw2_list, wordsNat_append, show (w1.val.take 14).length = 14 by simp [w1.property],
        wordsNat_cons, wordsNat_nil, mul_zero, add_zero, hw1_take, hfrom_u64, hu16_val]
    conv_rhs => rw [hinp_list]
    rw [leNat_append, show (input.val.take 112).length = 112 by simp [input.property]]
  have hw2_lt : wordsNat w2.val < 2 ^ 912 := by
    rw [hw2_eq]; simpa [input.property] using leNat_lt input.val
  step with reduce_wide15_mod_l_spec w2 hw2_lt as ⟨a, ha_mod, ha_lt⟩
  step with words7_to_bytes56_spec a as ⟨out, hout⟩
  exact ⟨by rw [hout, ha_mod, hw2_eq], by rw [hout]; exact ha_lt⟩

@[step]
theorem scalar_madd_spec (k a r : Array U8 56#usize) :
    scalar_madd k a r ⦃ out =>
      leNat out.val = (leNat k.val * leNat a.val + leNat r.val) % n448 ∧ leNat out.val < n448 ⦄ := by
  unfold scalar_madd
  step with bytes56_to_words7_spec k as ⟨kw, hkw⟩
  step with bytes56_to_words7_spec a as ⟨aw, haw⟩
  step with bytes56_to_words7_spec r as ⟨rw_, hrw⟩
  step with array_index_mut_range_spec (Array.repeat 15#usize 0#u64) 0#usize 7#usize (by scalar_tac) (by scalar_tac)
    as ⟨s, back, hslen, hback⟩
  simp only [lift, bind_ok]
  step with copy_from_slice_spec core.marker.CopyU64 s (Array.to_slice rw_)
    (by simp [hslen, Slice.length, Array.val_to_slice, rw_.property]) as ⟨s2, hs2⟩
  set prod1 := back s2
  have hprod1_list : prod1.val = rw_.val ++ List.replicate 8 0#u64 := by
    have := hback s2 (by rw [hs2]; simp [Slice.length, Array.val_to_slice, rw_.property])
    rw [this, hs2, Array.val_to_slice]; simp [Array.repeat]
  have hprod1_val : wordsNat prod1.val = wordsNat rw_.val := by
    rw [hprod1_list, wordsNat_append, wordsNat_replicate_zero, mul_zero, add_zero]
  have hprod1_hi : ∀ j, 7 ≤ j → j < 15 → prod1.val[j]!.val = 0 := by
    intro j hj1 hj2
    rw [hprod1_list, getElem!_pos _ j (by simp [rw_.property]; omega),
        List.getElem_append_right (by rw [rw_.property]; scalar_tac),
        List.getElem_replicate]
    rfl
  -- Inner loop of schoolbook multiplication: prod[i..i+7] += ki * aw[0..7]
  have hinner : ∀ (pr : Array U64 15#usize) (i : Usize) (ki : U128),
      i.val < 7 → ki.val < 2 ^ 64 →
      (∀ j, i.val + 7 ≤ j → j < 15 → pr.val[j]!.val = 0) →
      scalar_madd_loop0_loop0 { start := 0#usize, «end» := 7#usize } aw pr i ki 0#u128 ⦃ res =>
        res.2.val < 2 ^ 64 ∧
        (∀ j, i.val + 7 ≤ j → j < 15 → res.1.val[j]!.val = 0) ∧
        wordsNat res.1.val + 2 ^ (64 * (i.val + 7)) * res.2.val =
          wordsNat pr.val + 2 ^ (64 * i.val) * (ki.val * wordsNat aw.val) ⦄ := by
    intro pr i ki hiv hki hpr_hi
    unfold scalar_madd_loop0_loop0
    apply loop.spec_decr_nat
      (measure := fun (it, _, _) => 7 - it.start.val)
      (inv := fun (it, pp, cc) =>
        it.start.val ≤ 7 ∧ it.end = 7#usize ∧ cc.val < 2 ^ 64 ∧
        (∀ j, i.val + 7 ≤ j → j < 15 → pp.val[j]!.val = 0) ∧
        wordsNat pp.val + 2 ^ (64 * (i.val + it.start.val)) * cc.val =
          wordsNat pr.val + 2 ^ (64 * i.val) * (ki.val * wordsNat (aw.val.take it.start.val)))
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, by norm_num, hpr_hi, by simp [wordsNat_nil]⟩
    · rintro ⟨it, pp, cc⟩ ⟨hst, hit_end, hcc, hpp_hi, hinv⟩
      dsimp only at hst hit_end hcc hpp_hi hinv ⊢
      unfold scalar_madd_loop0_loop0.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (7#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set j := it.start
        have hjv : j.val < 7 := by scalar_tac
        simp only [lift, bind_ok]
        step as ⟨ij, hij⟩
        step as ⟨pij, hpij⟩
        step as ⟨aj, haj⟩
        have hpij_lt := pij.hBounds; have haj_lt := aj.hBounds
        simp only [UScalarTy.numBits] at hpij_lt haj_lt
        have hmac := mac_u128_bound pij.val ki.val aj.val cc.val hpij_lt hki haj_lt hcc
        set prod := core.num.U128.wrapping_mul ki (UScalar.cast .U128 aj)
        set s1 := core.num.U128.wrapping_add (UScalar.cast .U128 pij) prod
        set v := core.num.U128.wrapping_add s1 cc
        step as ⟨pp1, hpp1⟩
        step as ⟨cc1, hcc1⟩
        have hprod : prod.val = ki.val * aj.val := by
          rw [u128_wrapping_mul_val _ _ (by rw [cast_u64_u128]; omega), cast_u64_u128]
        have hs1 : s1.val = pij.val + ki.val * aj.val := by
          rw [u128_wrapping_add_val _ _ (by rw [cast_u64_u128, hprod]; omega), cast_u64_u128, hprod]
        have hv_eq : v.val = pij.val + ki.val * aj.val + cc.val := by
          rw [u128_wrapping_add_val _ _ (by rw [hs1]; exact hmac.1), hs1]
        have hcc1_eq : cc1.val = v.val / 2 ^ 64 := by rw [hcc1, Nat.shiftRight_eq_div_pow]
        refine ⟨by omega, hit1_end, by rw [hcc1_eq, hv_eq]; exact hmac.2, ?_, ?_, by omega⟩
        · intro m hm1 hm2
          rw [hpp1, Std.Array.set_val_eq, getElem!_pos _ m (by simp [pp.property]; omega),
              List.getElem_set_ne (by omega), ← getElem!_pos pp.val m (by rw [pp.property]; scalar_tac)]
          exact hpp_hi m hm1 hm2
        · have hset := wordsNat_set pp.val ij.val (by rw [pp.property]; scalar_tac) (UScalar.cast .U64 v)
          have hpij_eq : pp.val[ij.val]!.val = pij.val := by
            rw [hpij, getElem!_pos pp.val ij.val (by rw [pp.property]; scalar_tac)]
          have haj_eq : aw.val[j.val]!.val = aj.val := by
            rw [haj, getElem!_pos aw.val j.val (by rw [aw.property]; exact hjv)]
          have haw_succ := wordsNat_take_succ aw.val j.val (by rw [aw.property]; exact hjv)
          have hpow1 : 2 ^ (64 * (i.val + (j.val + 1))) = 2 ^ (64 * (i.val + j.val)) * 2 ^ 64 := by
            rw [show 64 * (i.val + (j.val + 1)) = 64 * (i.val + j.val) + 64 by ring, pow_add]
          have hpow2 : 2 ^ (64 * i.val) * (ki.val * (2 ^ (64 * j.val) * aj.val)) =
              2 ^ (64 * i.val + 64 * j.val) * (ki.val * aj.val) := by
            rw [pow_add]; ring
          have hdiv_mod : (UScalar.cast .U64 v).val + 2 ^ 64 * cc1.val = pij.val + ki.val * aj.val + cc.val := by
            rw [cast_u128_u64_mod, hcc1_eq, hv_eq]; omega
          rw [hpp1, Std.Array.set_val_eq, hst1]
          rw [hij] at hset hpij_eq ⊢
          rw [hpij_eq] at hset
          rw [hpow1, mul_assoc, step_carry_nat hset hdiv_mod, hinv,
              haw_succ, haj_eq, mul_add, mul_add, mul_add, hpow2]
          ring
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h7 : it.start.val = 7 := by scalar_tac
        rw [h7, List.take_of_length_le (by rw [aw.property]; scalar_tac)] at hinv
        exact ⟨hcc, hpp_hi, hinv⟩
  -- Outer loop: i = 0..7
  have houter :
      scalar_madd_loop0 { start := 0#usize, «end» := 7#usize } kw aw prod1 ⦃ prod2 =>
        wordsNat prod2.val = wordsNat kw.val * wordsNat aw.val + wordsNat rw_.val ⦄ := by
    unfold scalar_madd_loop0
    apply loop.spec_decr_nat
      (measure := fun (it, _) => 7 - it.start.val)
      (inv := fun (it, pp) =>
        it.start.val ≤ 7 ∧ it.end = 7#usize ∧
        (∀ j, it.start.val + 7 ≤ j → j < 15 → pp.val[j]!.val = 0) ∧
        wordsNat pp.val = wordsNat (kw.val.take it.start.val) * wordsNat aw.val + wordsNat rw_.val)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, hprod1_hi, by simp [wordsNat_nil, hprod1_val]⟩
    · rintro ⟨it, pp⟩ ⟨hst, hit_end, hpp_hi, hinv⟩
      dsimp only at hst hit_end hpp_hi hinv ⊢
      unfold scalar_madd_loop0.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (7#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 7 := by scalar_tac
        step as ⟨kwi, hkwi⟩
        simp only [lift, bind_ok]
        have hkwi_lt := kwi.hBounds; simp only [UScalarTy.numBits] at hkwi_lt
        step with hinner pp i (UScalar.cast .U128 kwi) hiv (by rw [cast_u64_u128]; exact hkwi_lt) hpp_hi
          as ⟨pp1, carry, hcarry_lt, hpp1_hi, hpp1_eq⟩
        step as ⟨i2, hi2⟩
        step as ⟨pp2, hpp2⟩
        have hcarry_cast : (UScalar.cast .U64 carry).val = carry.val := by
          rw [cast_u128_u64_mod, Nat.mod_eq_of_lt hcarry_lt]
        refine ⟨by omega, hit1_end, ?_, ?_, by omega⟩
        · intro j hj1 hj2
          rw [hpp2, Std.Array.set_val_eq, getElem!_pos _ j (by simp [pp1.property]; omega),
              List.getElem_set_ne (by show i2.val ≠ j; omega), ← getElem!_pos pp1.val j (by rw [pp1.property]; scalar_tac)]
          exact hpp1_hi j (by show i.val + 7 ≤ j; omega) hj2
        · have hset := wordsNat_set pp1.val i2.val (by rw [pp1.property]; scalar_tac) (UScalar.cast .U64 carry)
          have hzero : pp1.val[i2.val]!.val = 0 := hpp1_hi i2.val (by show i.val + 7 ≤ i2.val; omega) (by omega)
          rw [hzero, mul_zero, add_zero, hcarry_cast, hi2] at hset
          rw [hpp2, Std.Array.set_val_eq, hi2, hst1, hset, hpp1_eq, hinv, cast_u64_u128,
              wordsNat_take_succ kw.val i.val (by rw [kw.property]; exact hiv),
              hkwi, getElem!_pos kw.val i.val (by rw [kw.property]; exact hiv)]
          ring
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h7 : it.start.val = 7 := by scalar_tac
        rw [h7, List.take_of_length_le (by rw [kw.property]; scalar_tac)] at hinv
        exact hinv
  step with houter as ⟨prod2, hprod2⟩
  have hprod2_lt : wordsNat prod2.val < 2 ^ 912 := by
    rw [hprod2]
    have h1 : wordsNat kw.val < 2 ^ 448 := by simpa [kw.property] using wordsNat_lt kw.val
    have h2 : wordsNat aw.val < 2 ^ 448 := by simpa [aw.property] using wordsNat_lt aw.val
    have h3 : wordsNat rw_.val < 2 ^ 448 := by simpa [rw_.property] using wordsNat_lt rw_.val
    have hmul : wordsNat kw.val * wordsNat aw.val < 2 ^ 448 * 2 ^ 448 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    have h4 : 2 ^ 448 * 2 ^ 448 + 2 ^ 448 < 2 ^ 912 := by decide
    omega
  step with reduce_wide15_mod_l_spec prod2 hprod2_lt as ⟨res, hres_mod, hres_lt⟩
  step with words7_to_bytes56_spec res as ⟨out, hout⟩
  exact ⟨by rw [hout, hres_mod, hprod2, hkw, haw, hrw], by rw [hout]; exact hres_lt⟩

@[step]
theorem scalar_mul_mod_l_spec (a b : Array U8 56#usize) :
    scalar_mul_mod_l a b ⦃ out =>
      leNat out.val = (leNat a.val * leNat b.val) % n448 ∧ leNat out.val < n448 ⦄ := by
  unfold scalar_mul_mod_l
  step with scalar_madd_spec a b (Array.repeat 56#usize 0#u8) as ⟨out, hout_mod, hout_lt⟩
  have hz : leNat (Array.repeat 56#usize 0#u8).val = 0 := leNat_replicate_zero 56
  rw [hz, add_zero] at hout_mod
  exact ⟨hout_mod, hout_lt⟩

/-! ## `scalar_neg_mod_l`, `scalar_div_by_2_words`, `scalar_div_by_4`, `scalar_is_canonical` -/

@[step]
theorem scalar_neg_mod_l_spec (s : Array U8 56#usize) (hs : leNat s.val < n448) :
    scalar_neg_mod_l s ⦃ out =>
      leNat out.val = (n448 - leNat s.val) % n448 ∧ leNat out.val < n448 ⦄ := by
  unfold scalar_neg_mod_l
  step with bytes56_to_words7_spec s as ⟨w, hw⟩
  -- Loop 0: OR all 7 words to test whether w == 0
  have hiter :
      SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter w ⦃ it =>
        it.slice.val = w.val ∧ it.i = 0 ⦄ := by
    simp [SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  step with hiter as ⟨it0, hit0_sl, hit0_i⟩
  have hloop0 : ∀ (it : core.slice.iter.Iter U64) (acc : U64),
      scalar_neg_mod_l_loop0 it acc ⦃ nz =>
        (nz = 0#u64 ↔ acc = 0#u64 ∧ ∀ x ∈ it.slice.val.drop it.i, x = 0#u64) ⦄ := by
    intro it acc
    unfold scalar_neg_mod_l_loop0
    apply loop.spec_decr_nat
      (measure := fun (it', _) => it'.slice.val.length - it'.i)
      (inv := fun (it', cur) =>
        it'.slice = it.slice ∧
        ((cur = 0#u64 ∧ ∀ x ∈ it'.slice.val.drop it'.i, x = 0#u64) ↔
          (acc = 0#u64 ∧ ∀ x ∈ it.slice.val.drop it.i, x = 0#u64)))
    rotate_left 1
    · exact ⟨rfl, Iff.rfl⟩
    · rintro ⟨it', cur⟩ ⟨hsl, hinv⟩
      dsimp only at hsl hinv ⊢
      unfold scalar_neg_mod_l_loop0.body
      simp only [core.slice.iter.IteratorSliceIter.next]
      split
      · rename_i hlt
        have hlt' : it'.i < it'.slice.val.length := by simpa [Slice.len] using hlt
        step*
        have hor0 : ∀ hd : U64, (cur ||| hd = 0#u64) ↔ (cur = 0#u64 ∧ hd = 0#u64) := by
          intro hd
          constructor
          · intro h
            have hv := congrArg UScalar.val h
            simp only [UScalar.val_or, show (0#u64).val = 0 by rfl, Nat.or_eq_zero_iff] at hv
            exact ⟨UScalar.eq_of_val_eq hv.1, UScalar.eq_of_val_eq hv.2⟩
          · rintro ⟨rfl, rfl⟩; decide
        have hnz1 : nz1 = cur ||| it'.slice[it'.i] := UScalar.eq_of_val_eq nz1_post
        refine ⟨hsl, ?_, by omega⟩
        rw [← hinv, hnz1, List.drop_eq_getElem_cons hlt', List.forall_mem_cons, hor0, and_assoc]
        rfl
      · rename_i hge
        have hge' : it'.slice.val.length ≤ it'.i := by simpa [Slice.len] using hge
        step*
        rw [← hinv, List.drop_eq_nil_of_le hge']
        simp
  step with hloop0 it0 0#u64 as ⟨nz, hnz⟩
  have hnz_iff : (nz = 0#u64) ↔ wordsNat w.val = 0 := by
    rw [hnz, hit0_sl, hit0_i, List.drop_zero]
    constructor
    · intro hall
      have hrep : w.val = List.replicate 7 0#u64 := by
        apply List.ext_getElem (by simp [w.property])
        intro k hk1 hk2
        rw [List.getElem_replicate]
        exact hall w.val[k] (List.getElem_mem hk1)
      rw [hrep, wordsNat_replicate_zero]
    · intro h0 x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hsp : w.val = w.val.take k ++ [w.val[k]] ++ w.val.drop (k + 1) := by
        have : w.val.take (k + 1) = w.val.take k ++ [w.val[k]] := List.take_succ_eq_append_getElem hk
        rw [← this, List.take_append_drop]
      rw [hsp, wordsNat_append, wordsNat_append, wordsNat_cons, wordsNat_nil, mul_zero, add_zero] at h0
      have hpos : 0 < 2 ^ (64 * (w.val.take k).length) := by positivity
      have hk0 : w.val[k].val = 0 := by
        by_contra hne
        have : 0 < 2 ^ (64 * (w.val.take k).length) * w.val[k].val := Nat.mul_pos hpos (by omega)
        omega
      exact UScalar.eq_of_val_eq hk0
  -- Loop 1: out1 = ORDER_WORDS - w (no borrow since w < L)
  have hloop1 :
      scalar_neg_mod_l_loop1 { start := 0#usize, «end» := 7#usize } w (Array.repeat 7#usize 0#u64) 0#u64 ⦃ out1 =>
        wordsNat out1.val = n448 - wordsNat w.val ⦄ := by
    unfold scalar_neg_mod_l_loop1
    apply loop.spec_decr_nat
      (measure := fun (it, _, _) => 7 - it.start.val)
      (inv := fun (it, oo, br) =>
        it.start.val ≤ 7 ∧ it.end = 7#usize ∧ br.val ≤ 1 ∧
        (wordsNat (ORDER_WORDS.val.take it.start.val) : Int) - wordsNat (w.val.take it.start.val) =
          wordsNat (oo.val.take it.start.val) - 2 ^ (64 * it.start.val) * br.val)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, by scalar_tac, by simp [wordsNat_nil]⟩
    · rintro ⟨it, oo, br⟩ ⟨hst, hit_end, hbr, hinv⟩
      dsimp only at hst hit_end hbr hinv ⊢
      unfold scalar_neg_mod_l_loop1.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (7#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 7 := by scalar_tac
        step as ⟨li, hli⟩
        step as ⟨wi, hwi⟩
        simp only [lift, bind_ok]
        have hsw := sub_word_u64_ct li wi br hbr
        obtain ⟨d1, b1, h1⟩ : ∃ a b, core.num.U64.overflowing_sub li wi = (a, b) := ⟨_, _, rfl⟩
        simp only [h1, uncurry] at hsw ⊢
        obtain ⟨d2, b2, h2⟩ : ∃ a b, core.num.U64.overflowing_sub d1 br = (a, b) := ⟨_, _, rfl⟩
        simp only [h2] at hsw ⊢
        step as ⟨oo1, hoo1⟩
        have htake_o : oo1.val.take (i.val + 1) = oo.val.take i.val ++ [d2] := by
          have hlen : oo.val.length = 7 := oo.property
          rw [hoo1, Std.Array.set_val_eq]
          apply List.ext_getElem (by simp [hlen]; omega)
          intro k hk1 hk2
          have htk : (oo.val.take i.val).length = i.val := by simp [hlen]; omega
          by_cases hkl : k < i.val
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take,
                List.getElem_set_ne (by omega)]
          · have hki : k = i.val := by simp [hlen] at hk1; omega
            subst hki; rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_set_self]; simp [htk]
        refine ⟨by omega, hit1_end, hsw.1, ?_, by omega⟩
        rw [hst1, htake_o, wordsNat_append, wordsNat_cons, wordsNat_nil, mul_zero, add_zero,
            show (oo.val.take i.val).length = i.val by simp [oo.property]; omega,
            wordsNat_take_succ ORDER_WORDS.val i.val (by rw [ORDER_WORDS.property]; exact hiv),
            wordsNat_take_succ w.val i.val (by rw [w.property]; exact hiv),
            show 64 * (i.val + 1) = 64 * i.val + 64 by ring, pow_add]
        have hli' : ORDER_WORDS.val[i.val]!.val = li.val := by
          rw [hli, getElem!_pos ORDER_WORDS.val i.val (by rw [ORDER_WORDS.property]; exact hiv)]
        have hwi' : w.val[i.val]!.val = wi.val := by
          rw [hwi, getElem!_pos w.val i.val (by rw [w.property]; exact hiv)]
        rw [hli', hwi']
        push_cast
        linear_combination hinv + (2 : Int) ^ (64 * i.val) * hsw.2
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h7 : it.start.val = 7 := by scalar_tac
        rw [h7, List.take_of_length_le (by rw [ORDER_WORDS.property]; scalar_tac),
            List.take_of_length_le (by rw [w.property]; scalar_tac),
            List.take_of_length_le (by rw [oo.property]; scalar_tac), ORDER_WORDS_val] at hinv
        have hoo_lt : wordsNat oo.val < 2 ^ 448 := by simpa [oo.property] using wordsNat_lt oo.val
        have hbr0 : br.val = 0 := by omega
        rw [hbr0] at hinv; omega
  simp only [lift, bind_ok]
  step with hloop1 as ⟨out1, hout1⟩
  simp only [core.hint.black_box, bind_ok]
  set isz := core.convert.num.FromU64Bool.from (decide (nz = 0#u64))
  have hisz_val : isz.val = (decide (nz = 0#u64)).toNat := by
    cases h : decide (nz = 0#u64) <;> simp [isz, h] <;> rfl
  have hisz_le : isz.val ≤ 1 := by rw [hisz_val]; cases decide (nz = 0#u64) <;> decide
  set mask := core.num.U64.wrapping_sub 0#u64 isz
  have hmask := u64_wrapping_sub_zero_bit isz hisz_le
  -- Loop 2: zero out1 if mask == allOnes (i.e. w == 0)
  have hloop2 :
      scalar_neg_mod_l_loop2 out1 mask 0#usize ⦃ out2 =>
        wordsNat out2.val = if wordsNat w.val = 0 then 0 else wordsNat out1.val ⦄ := by
    unfold scalar_neg_mod_l_loop2
    apply loop.spec_decr_nat
      (measure := fun (_, i) => 7 - i.val)
      (inv := fun (cur, i) =>
        i.val ≤ 7 ∧
        (∀ j < i.val, cur.val[j]! = if wordsNat w.val = 0 then 0#u64 else out1.val[j]!) ∧
        (∀ j, i.val ≤ j → j < 7 → cur.val[j]! = out1.val[j]!))
    rotate_left 1
    · exact ⟨by scalar_tac, fun _ h => by scalar_tac, fun _ _ _ => rfl⟩
    · rintro ⟨cur, i⟩ ⟨hi, hlo, hhi⟩
      dsimp only at hi hlo hhi ⊢
      unfold scalar_neg_mod_l_loop2.body
      by_cases hlt : i < 7#usize
      · simp only [hlt, ↓reduceIte, lift, bind_ok]
        have hiv : i.val < 7 := by scalar_tac
        step as ⟨oi, hoi⟩
        step as ⟨cur1, hcur1⟩
        step as ⟨i1, hi1⟩
        have hoi' : oi = out1.val[i.val]! := by
          rw [hoi, ← getElem!_pos cur.val i.val (by rw [cur.property]; exact hiv), hhi i.val (le_refl _) hiv]
        have hcand : (oi &&& ~~~mask) = if wordsNat w.val = 0 then 0#u64 else out1.val[i.val]! := by
          rw [hoi']
          have eq_of_bv : ∀ a b : U64, a.bv = b.bv → a = b := fun a b h =>
            UScalar.eq_of_val_eq (by rw [← UScalar.bv_toNat a, ← UScalar.bv_toNat b]; exact congrArg BitVec.toNat h)
          by_cases hw0 : wordsNat w.val = 0
          · simp only [hw0, ↓reduceIte]
            have h1 : isz.val = 1 := by rw [hisz_val, decide_eq_true (hnz_iff.mpr hw0)]; rfl
            have hbv : mask.bv = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by rw [UScalar.bv_toNat]; exact hmask.2 h1)
            apply eq_of_bv; simp [UScalar.bv_and, UScalar.bv_not, hbv]
          · simp only [hw0, ↓reduceIte]
            have h0 : isz.val = 0 := by rw [hisz_val, decide_eq_false (by rw [hnz_iff]; exact hw0)]; rfl
            have hbv : mask.bv = 0#64 := BitVec.eq_of_toNat_eq (by rw [UScalar.bv_toNat]; exact hmask.1 h0)
            apply eq_of_bv; simp [UScalar.bv_and, UScalar.bv_not, hbv]
        refine ⟨by omega, ?_, ?_, by omega⟩
        · intro j hj
          rw [hcur1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [cur.property]; omega)]
          by_cases hji : j = i.val
          · subst hji; rw [List.getElem_set_self, hcand]
          · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos cur.val j (by rw [cur.property]; scalar_tac)]
            exact hlo j (by omega)
        · intro j hj1 hj2
          rw [hcur1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [cur.property]; omega),
              List.getElem_set_ne (by omega), ← getElem!_pos cur.val j (by rw [cur.property]; scalar_tac)]
          exact hhi j (by omega) hj2
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hi7 : i.val = 7 := by scalar_tac
        by_cases hw0 : wordsNat w.val = 0
        · simp only [hw0, ↓reduceIte]
          have hrep : cur.val = List.replicate 7 0#u64 := by
            apply List.ext_getElem (by simp [cur.property])
            intro j hj1 hj2
            have hj7 : j < 7 := by rw [cur.property] at hj1; scalar_tac
            have := hlo j (by omega); rw [getElem!_pos cur.val j hj1] at this
            rw [List.getElem_replicate]; simpa [hw0] using this
          rw [hrep, wordsNat_replicate_zero]
        · simp only [hw0, ↓reduceIte]
          have heq : cur.val = out1.val := by
            apply List.ext_getElem (by rw [cur.property, out1.property])
            intro j hj1 hj2
            have hj7 : j < 7 := by rw [cur.property] at hj1; scalar_tac
            have := hlo j (by omega)
            rw [getElem!_pos cur.val j hj1, getElem!_pos out1.val j hj2] at this
            simpa [hw0] using this
          rw [heq]
  step with hloop2 as ⟨out2, hout2⟩
  step with words7_to_bytes56_spec out2 as ⟨out, hout⟩
  rw [hout, hout2, hout1, hw]
  by_cases hs0 : leNat s.val = 0
  · simp [hs0, n448_pos]
  · simp only [hs0, ↓reduceIte]
    have hlt : n448 - leNat s.val < n448 := by omega
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩

@[step]
theorem scalar_div_by_2_words_spec (w : Array U64 7#usize) (hw : wordsNat w.val < n448) :
    scalar_div_by_2_words w ⦃ out =>
      (2 * wordsNat out.val) % n448 = wordsNat w.val ∧ wordsNat out.val < n448 ⦄ := by
  unfold scalar_div_by_2_words
  step as ⟨w0, hw0⟩
  simp only [lift, core.hint.black_box, bind_ok]
  have hw0_bit : (w0 &&& 1#u64).val = wordsNat w.val % 2 := by
    have h1 : (w0 &&& 1#u64).val = w0.val % 2 := by
      rw [UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have hw0_eq : w0 = w.val[0]! := by
      rw [hw0, ← getElem!_pos w.val 0 (by rw [w.property]; scalar_tac)]
    rw [h1, hw0_eq]
    cases hlist : w.val with
    | nil => have := w.property; simp [hlist] at this
    | cons hd tl =>
      simp only [List.getElem!_cons_zero, wordsNat_cons]
      omega
  set bit := w0 &&& 1#u64
  have hbit_le : bit.val ≤ 1 := by rw [hw0_bit]; omega
  set odd_mask := core.num.U64.wrapping_sub 0#u64 bit
  have hom := u64_wrapping_sub_zero_bit bit hbit_le
  -- Loop 0: sum = w + (if w odd then L else 0)
  have hloop0 :
      scalar_div_by_2_words_loop0 { start := 0#usize, «end» := 7#usize } w odd_mask (Array.repeat 7#usize 0#u64) 0#u64 ⦃ res =>
        res.2.val ≤ 1 ∧
        wordsNat res.1.val + 2 ^ 448 * res.2.val =
          wordsNat w.val + (if wordsNat w.val % 2 = 1 then n448 else 0) ⦄ := by
    unfold scalar_div_by_2_words_loop0
    apply loop.spec_decr_nat
      (measure := fun (it, _, _) => 7 - it.start.val)
      (inv := fun (it, ss, cr) =>
        it.start.val ≤ 7 ∧ it.end = 7#usize ∧ cr.val ≤ 1 ∧
        wordsNat (ss.val.take it.start.val) + 2 ^ (64 * it.start.val) * cr.val =
          wordsNat (w.val.take it.start.val) +
            if wordsNat w.val % 2 = 1 then wordsNat (ORDER_WORDS.val.take it.start.val) else 0)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, by scalar_tac, by simp [wordsNat_nil]⟩
    · rintro ⟨it, ss, cr⟩ ⟨hst, hit_end, hcr, hinv⟩
      dsimp only at hst hit_end hcr hinv ⊢
      unfold scalar_div_by_2_words_loop0.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (7#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 7 := by scalar_tac
        step as ⟨li, hli⟩
        simp only [lift, bind_ok]
        step as ⟨wi, hwi⟩
        have hadd_val : (li &&& odd_mask).val = if wordsNat w.val % 2 = 1 then li.val else 0 := by
          have h1 : (li &&& odd_mask).val = li.val &&& odd_mask.val := by simp
          rw [h1]
          by_cases hodd : wordsNat w.val % 2 = 1
          · simp only [hodd, ↓reduceIte]
            have hm := hom.2 (by rw [hw0_bit]; exact hodd)
            rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have := li.hBounds; simp only [UScalarTy.numBits] at this; exact this)]
          · simp only [hodd, ↓reduceIte]
            have hm := hom.1 (by rw [hw0_bit]; omega)
            rw [hm]; simp
        have haw := add_word_u64_ct wi (li &&& odd_mask) cr hcr
        obtain ⟨s1, c1, h1⟩ : ∃ a b, core.num.U64.overflowing_add wi (li &&& odd_mask) = (a, b) := ⟨_, _, rfl⟩
        simp only [h1, uncurry] at haw ⊢
        obtain ⟨s2, c2, h2⟩ : ∃ a b, core.num.U64.overflowing_add s1 cr = (a, b) := ⟨_, _, rfl⟩
        simp only [h2] at haw ⊢
        step as ⟨ss1, hss1⟩
        have htake_s : ss1.val.take (i.val + 1) = ss.val.take i.val ++ [s2] := by
          have hlen : ss.val.length = 7 := ss.property
          rw [hss1, Std.Array.set_val_eq]
          apply List.ext_getElem (by simp [hlen]; omega)
          intro k hk1 hk2
          have htk : (ss.val.take i.val).length = i.val := by simp [hlen]; omega
          by_cases hkl : k < i.val
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take,
                List.getElem_set_ne (by omega)]
          · have hki : k = i.val := by simp [hlen] at hk1; omega
            subst hki; rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_set_self]; simp [htk]
        refine ⟨by omega, hit1_end, haw.1, ?_, by omega⟩
        rw [hst1, htake_s, wordsNat_append, wordsNat_cons, wordsNat_nil, mul_zero, add_zero,
            show (ss.val.take i.val).length = i.val by simp [ss.property]; omega,
            wordsNat_take_succ w.val i.val (by rw [w.property]; exact hiv),
            wordsNat_take_succ ORDER_WORDS.val i.val (by rw [ORDER_WORDS.property]; exact hiv),
            show 64 * (i.val + 1) = 64 * i.val + 64 by ring, pow_add]
        have hli' : ORDER_WORDS.val[i.val]!.val = li.val := by
          rw [hli, getElem!_pos ORDER_WORDS.val i.val (by rw [ORDER_WORDS.property]; exact hiv)]
        have hwi' : w.val[i.val]!.val = wi.val := by
          rw [hwi, getElem!_pos w.val i.val (by rw [w.property]; exact hiv)]
        rw [hli', hwi']
        have haw2 := haw.2
        rw [hadd_val] at haw2
        have hmul := congrArg (2 ^ (64 * i.val) * ·) haw2
        split_ifs at hinv hmul ⊢ <;> linarith
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h7 : it.start.val = 7 := by scalar_tac
        rw [h7, List.take_of_length_le (by rw [ss.property]; scalar_tac),
            List.take_of_length_le (by rw [w.property]; scalar_tac),
            List.take_of_length_le (by rw [ORDER_WORDS.property]; scalar_tac), ORDER_WORDS_val] at hinv
        exact ⟨hcr, hinv⟩
  step with hloop0 as ⟨sum1, carry, hcarry_le, hsum_eq⟩
  have hsum_even : (wordsNat sum1.val + 2 ^ 448 * carry.val) % 2 = 0 := by
    rw [hsum_eq]; have := n448_odd; split_ifs <;> omega
  -- Loop 1 + word 6: shift right by 1
  have hloop1 :
      scalar_div_by_2_words_loop1 { start := 0#usize, «end» := 6#usize } sum1 (Array.repeat 7#usize 0#u64) ⦃ out1 =>
        ∀ j < 6, out1.val[j]!.val = sum1.val[j]!.val / 2 + (sum1.val[j + 1]!.val % 2) * 2 ^ 63 ⦄ := by
    unfold scalar_div_by_2_words_loop1
    apply loop.spec_decr_nat
      (measure := fun (it, _) => 6 - it.start.val)
      (inv := fun (it, oo) =>
        it.start.val ≤ 6 ∧ it.end = 6#usize ∧
        ∀ j < it.start.val, oo.val[j]!.val = sum1.val[j]!.val / 2 + (sum1.val[j + 1]!.val % 2) * 2 ^ 63)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, fun _ h => by scalar_tac⟩
    · rintro ⟨it, oo⟩ ⟨hst, hit_end, hinv⟩
      dsimp only at hst hit_end hinv ⊢
      unfold scalar_div_by_2_words_loop1.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (6#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 6 := by scalar_tac
        step as ⟨si, hsi⟩
        step as ⟨lo, hlo⟩
        step as ⟨i3, hi3⟩
        step as ⟨si1, hsi1⟩
        step as ⟨hi, hhi⟩
        simp only [lift, bind_ok]
        step as ⟨oo1, hoo1⟩
        have hsz : U64.size = 2 ^ 64 := by scalar_tac
        have hlo_v : lo.val = sum1.val[i.val]!.val / 2 := by
          rw [hlo, Nat.shiftRight_eq_div_pow, hsi, ← getElem!_pos sum1.val i.val (by rw [sum1.property]; scalar_tac)]
        have hhi_v : hi.val = (sum1.val[i.val + 1]!.val % 2) * 2 ^ 63 := by
          rw [hhi, Nat.shiftLeft_eq, hsz, hsi1, ← getElem!_pos sum1.val i3.val (by rw [sum1.property]; scalar_tac), hi3]
          omega
        have hor_v : (lo ||| hi).val = lo.val + hi.val := by
          have h1 : (lo ||| hi).val = lo.val ||| hi.val := by simp
          rw [h1]
          have hlo_lt : lo.val < 2 ^ 63 := by
            rw [hlo_v]; have := (sum1.val[i.val]!).hBounds; simp only [UScalarTy.numBits] at this; omega
          have hhi_div : hi.val = (hi.val / 2 ^ 63) * 2 ^ 63 := by rw [hhi_v]; omega
          rw [hhi_div, Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlo_lt, Nat.shiftLeft_eq]
          ring
        refine ⟨by omega, hit1_end, ?_, by omega⟩
        intro j hj
        rw [hoo1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [oo.property]; omega)]
        by_cases hji : j = i.val
        · subst hji; rw [List.getElem_set_self, hor_v, hlo_v, hhi_v]
        · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos oo.val j (by rw [oo.property]; scalar_tac)]
          exact hinv j (by omega)
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h6 : it.start.val = 6 := by scalar_tac
        exact fun j hj => hinv j (by omega)
  step with hloop1 as ⟨out1, hout1⟩
  step as ⟨s6, hs6⟩
  step as ⟨s6_lo, hs6_lo⟩
  step as ⟨c_hi, hc_hi⟩
  step as ⟨out, hout⟩
  have hsz : U64.size = 2 ^ 64 := by scalar_tac
  have hs6_lo_v : s6_lo.val = sum1.val[6]!.val / 2 := by
    rw [hs6_lo, Nat.shiftRight_eq_div_pow, hs6, ← getElem!_pos sum1.val 6 (by rw [sum1.property]; scalar_tac)]
  have hc_hi_v : c_hi.val = carry.val * 2 ^ 63 := by
    rw [hc_hi, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  have hor6 : (s6_lo ||| c_hi).val = s6_lo.val + c_hi.val := by
    have h1 : (s6_lo ||| c_hi).val = s6_lo.val ||| c_hi.val := by simp
    rw [h1]
    have hlo_lt : s6_lo.val < 2 ^ 63 := by
      rw [hs6_lo_v]; have := (sum1.val[6]!).hBounds; simp only [UScalarTy.numBits] at this; omega
    have hhi_div : c_hi.val = (c_hi.val / 2 ^ 63) * 2 ^ 63 := by rw [hc_hi_v]; omega
    rw [hhi_div, Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlo_lt, Nat.shiftLeft_eq]
    ring
  have hout_get : ∀ j < 7, out.val[j]!.val =
      if j = 6 then sum1.val[6]!.val / 2 + carry.val * 2 ^ 63
      else sum1.val[j]!.val / 2 + (sum1.val[j + 1]!.val % 2) * 2 ^ 63 := by
    intro j hj
    rw [hout, Std.Array.set_val_eq, show (6#usize).val = 6 by rfl, getElem!_pos _ j (by simp [out1.property]; omega)]
    by_cases hj6 : j = 6
    · subst hj6; rw [ite_eq_left rfl, List.getElem_set_self, hor6, hs6_lo_v, hc_hi_v]
    · simp only [hj6, ↓reduceIte, List.getElem_set_ne (Ne.symm hj6),
        ← getElem!_pos out1.val j (by rw [out1.property]; scalar_tac)]
      exact hout1 j (by omega)
  have h2out : 2 * wordsNat out.val = wordsNat sum1.val + 2 ^ 448 * carry.val := by
    have hsum_exp : ∀ (l : List U64), l.length = 7 →
        wordsNat l = l[0]!.val + 2 ^ 64 * l[1]!.val + 2 ^ 128 * l[2]!.val +
          2 ^ 192 * l[3]!.val + 2 ^ 256 * l[4]!.val + 2 ^ 320 * l[5]!.val + 2 ^ 384 * l[6]!.val := by
      intro l hl
      match l, hl with
      | [a0, a1, a2, a3, a4, a5, a6], _ => simp [wordsNat, Nat.ofDigits]; ring
    rw [hsum_exp out.val out.property, hsum_exp sum1.val sum1.property]
    simp only [hout_get 0 (by omega), hout_get 1 (by omega), hout_get 2 (by omega),
      hout_get 3 (by omega), hout_get 4 (by omega), hout_get 5 (by omega), hout_get 6 (by omega)]
    simp only [show (0 : Nat) ≠ 6 by omega, show (1 : Nat) ≠ 6 by omega, show (2 : Nat) ≠ 6 by omega,
      show (3 : Nat) ≠ 6 by omega, show (4 : Nat) ≠ 6 by omega, show (5 : Nat) ≠ 6 by omega, ↓reduceIte]
    have h0_even : sum1.val[0]!.val % 2 = 0 := by
      rw [hsum_exp sum1.val sum1.property] at hsum_even; omega
    have hdm0 := Nat.div_add_mod sum1.val[0]!.val 2
    have hdm1 := Nat.div_add_mod sum1.val[1]!.val 2
    have hdm2 := Nat.div_add_mod sum1.val[2]!.val 2
    have hdm3 := Nat.div_add_mod sum1.val[3]!.val 2
    have hdm4 := Nat.div_add_mod sum1.val[4]!.val 2
    have hdm5 := Nat.div_add_mod sum1.val[5]!.val 2
    have hdm6 := Nat.div_add_mod sum1.val[6]!.val 2
    linarith
  rw [hsum_eq] at h2out
  refine ⟨?_, ?_⟩
  · rw [h2out]
    split_ifs
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hw]
    · rw [add_zero, Nat.mod_eq_of_lt hw]
  · split_ifs at h2out <;> omega

@[step]
theorem scalar_div_by_4_spec (s : Array U8 56#usize) (hs : leNat s.val < n448) :
    scalar_div_by_4 s ⦃ out =>
      (4 * leNat out.val) % n448 = leNat s.val ∧ leNat out.val < n448 ⦄ := by
  unfold scalar_div_by_4
  step with bytes56_to_words7_spec s as ⟨w, hw⟩
  step with scalar_div_by_2_words_spec w (by rw [hw]; exact hs) as ⟨w1, hw1_mod, hw1_lt⟩
  step with scalar_div_by_2_words_spec w1 hw1_lt as ⟨w2, hw2_mod, hw2_lt⟩
  step with words7_to_bytes56_spec w2 as ⟨out, hout⟩
  rw [hout]
  refine ⟨?_, hw2_lt⟩
  calc (4 * wordsNat w2.val) % n448
      = (2 * (2 * wordsNat w2.val)) % n448 := by ring_nf
    _ = (2 * ((2 * wordsNat w2.val) % n448)) % n448 := (Nat.mul_mod_mod 2 (2 * wordsNat w2.val) n448).symm
    _ = (2 * wordsNat w1.val) % n448 := by rw [hw2_mod]
    _ = wordsNat w.val := hw1_mod
    _ = leNat s.val := hw

@[step]
theorem scalar_is_canonical_spec (s : Array U8 57#usize) :
    scalar_is_canonical s ⦃ r => r = decide (leNat s.val < n448) ⦄ := by
  unfold scalar_is_canonical
  step as ⟨b56, hb56⟩
  have hs_split : leNat s.val = leNat (s.val.take 56) + 2 ^ 448 * b56.val := by
    have h57 : s.val = s.val.take 56 ++ [b56] := by
      have htk : s.val.take 57 = s.val.take 56 ++ [s.val[56]] :=
        List.take_succ_eq_append_getElem (by rw [s.property]; scalar_tac)
      rw [hb56, ← htk, List.take_of_length_le (by rw [s.property]; scalar_tac)]
    conv_lhs => rw [h57]
    rw [leNat_append, show (s.val.take 56).length = 56 by simp [s.property],
        leNat_cons, leNat_nil, mul_zero, add_zero]
  by_cases hnz : b56 != 0#u8
  · simp only [hnz, ↓reduceIte, WP.spec_ok]
    have hb_pos : 1 ≤ b56.val := by
      have hne : b56 ≠ 0#u8 := by simpa using hnz
      by_contra h0; exact hne (UScalar.eq_of_val_eq (by scalar_tac))
    have hge : n448 ≤ leNat s.val := by
      rw [hs_split]; have := n448_lt_pow446
      have h1 : 2 ^ 448 ≤ 2 ^ 448 * b56.val := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : n448 < 2 ^ 448 := by unfold n448; decide
      omega
    simp [show ¬ (leNat s.val < n448) by omega]
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    have hb0 : b56.val = 0 := by simpa using hnz
    rw [hb0, mul_zero, add_zero] at hs_split
    rcases hts : Array.to_slice_mut (Array.repeat 56#usize 0#u8) with ⟨s1, to_slice_mut_back⟩
    simp only [lift, bind_ok]
    step with slice_index_range_to_spec s 56#usize (by scalar_tac) as ⟨s2, hs2_val, hs2_len⟩
    have hs1_len : s1.length = 56 := by
      have : s1 = (Array.to_slice_mut (Array.repeat 56#usize 0#u8)).1 := by rw [hts]
      rw [this]; simp [Slice.length, Array.to_slice_mut, Array.repeat]
    step with copy_from_slice_spec core.marker.CopyU8 s1 s2 (by omega) as ⟨s3, hs3⟩
    have hs56_val : (to_slice_mut_back s3).val = s.val.take 56 := by
      have : to_slice_mut_back = (Array.to_slice_mut (Array.repeat 56#usize 0#u8)).2 := by rw [hts]
      rw [this]; simp [Array.to_slice_mut, Array.from_slice_val, hs3, hs2_val, s.property]
    step with bytes56_to_words7_spec (to_slice_mut_back s3) as ⟨w, hw⟩
    rw [hs56_val] at hw
    -- Loop computes final borrow of `w - ORDER_WORDS`
    have hloop :
        scalar_is_canonical_loop w 0#u64 0#usize ⦃ br =>
          br.val ≤ 1 ∧ (br.val = 1 ↔ wordsNat w.val < n448) ⦄ := by
      unfold scalar_is_canonical_loop
      apply loop.spec_decr_nat
        (measure := fun (_, i) => 7 - i.val)
        (inv := fun (br, i) =>
          i.val ≤ 7 ∧ br.val ≤ 1 ∧
          (br.val = 1 ↔ wordsNat (w.val.take i.val) < wordsNat (ORDER_WORDS.val.take i.val)))
      rotate_left 1
      · exact ⟨by scalar_tac, by scalar_tac, by simp [wordsNat_nil]⟩
      · rintro ⟨br, i⟩ ⟨hi, hbr, hinv⟩
        dsimp only at hi hbr hinv ⊢
        unfold scalar_is_canonical_loop.body
        by_cases hlt : i < 7#usize
        · simp only [hlt, ↓reduceIte, lift, bind_ok]
          have hiv : i.val < 7 := by scalar_tac
          step as ⟨wi, hwi⟩
          step as ⟨li, hli⟩
          have hsw := sub_word_u64 wi li br hbr
          obtain ⟨d1, b1, h1⟩ : ∃ a b, core.num.U64.overflowing_sub wi li = (a, b) := ⟨_, _, rfl⟩
          simp only [h1, uncurry] at hsw ⊢
          obtain ⟨d2, b2, h2⟩ : ∃ a b, core.num.U64.overflowing_sub d1 br = (a, b) := ⟨_, _, rfl⟩
          simp only [h2] at hsw ⊢
          have hif : (if b1 then ok true else ok b2) ⦃ b21 => b21 = (if b1 then true else b2) ⦄ := by
            cases b1 <;> simp
          step with hif as ⟨b21, hb21⟩
          subst hb21
          step as ⟨i3, hi3⟩
          refine ⟨by omega, hsw.1, ?_, by omega⟩
          rw [hi3, wordsNat_take_succ w.val i.val (by rw [w.property]; exact hiv),
              wordsNat_take_succ ORDER_WORDS.val i.val (by rw [ORDER_WORDS.property]; exact hiv)]
          have hwi' : w.val[i.val]!.val = wi.val := by rw [hwi, getElem!_pos w.val i.val (by rw [w.property]; exact hiv)]
          have hli' : ORDER_WORDS.val[i.val]!.val = li.val := by
            rw [hli, getElem!_pos ORDER_WORDS.val i.val (by rw [ORDER_WORDS.property]; exact hiv)]
          rw [hwi', hli']
          have hlt_pre1 : wordsNat (w.val.take i.val) < 2 ^ (64 * i.val) := by
            simpa [show (w.val.take i.val).length = i.val by simp [w.property]; omega] using wordsNat_lt (w.val.take i.val)
          have hlt_pre2 : wordsNat (ORDER_WORDS.val.take i.val) < 2 ^ (64 * i.val) := by
            simpa [show (ORDER_WORDS.val.take i.val).length = i.val by simp [ORDER_WORDS.property]; omega] using
              wordsNat_lt (ORDER_WORDS.val.take i.val)
          have hwi_lt := wi.hBounds; have hli_lt := li.hBounds; have hd2_lt := d2.hBounds
          simp only [UScalarTy.numBits] at hwi_lt hli_lt hd2_lt
          have hpow_pos : 0 < 2 ^ (64 * i.val) := by positivity
          have hbr_iff : (core.convert.num.FromU64Bool.from (if b1 then true else b2)).val = 1 ↔
              wi.val < li.val ∨ (wi.val = li.val ∧ br.val = 1) := by
            have := hsw.2; have := hsw.1; omega
          rw [hbr_iff, hinv]
          constructor
          · rintro (h | ⟨heq, hpre⟩)
            · have : wi.val + 1 ≤ li.val := by omega
              nlinarith
            · rw [heq]; omega
          · intro hlt_sum
            by_cases hlt_w : wi.val < li.val
            · exact Or.inl hlt_w
            · by_cases heq_w : wi.val = li.val
              · exact Or.inr ⟨heq_w, by rw [heq_w] at hlt_sum; omega⟩
              · have : li.val + 1 ≤ wi.val := by omega
                nlinarith
        · simp only [hlt, ↓reduceIte, WP.spec_ok]
          have hi7 : i.val = 7 := by scalar_tac
          rw [hi7, List.take_of_length_le (by rw [w.property]; scalar_tac),
              List.take_of_length_le (by rw [ORDER_WORDS.property]; scalar_tac), ORDER_WORDS_val] at hinv
          exact ⟨hbr, hinv⟩
    step with hloop as ⟨br, _, hbr_iff⟩
    rw [hs_split, ← hw]
    by_cases h1 : br = 1#u64
    · have h1' : br.val = 1 := by rw [h1]; rfl
      simp [h1, hbr_iff.mp h1']
    · have h1' : br.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
      have hnot : ¬ (wordsNat w.val < n448) := fun h => h1' (hbr_iff.mpr h)
      simp [h1, hnot]

/-! ## Half-size scalar split (`half_gcd_split_448`) -/

def bitLen (x : Nat) : Nat := if x = 0 then 0 else Nat.log 2 x + 1

private theorem lt_pow_bitLen (x : Nat) : x < 2 ^ bitLen x := by
  unfold bitLen; split_ifs with h
  · simp [h]
  · exact Nat.lt_pow_succ_log_self (by norm_num) x

private theorem pow_bitLen_le {x : Nat} (hx : 0 < x) : 2 ^ (bitLen x - 1) ≤ x := by
  unfold bitLen; rw [ite_eq_right (show ¬ x = 0 by omega), Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 (by omega)

private theorem bitLen_mono {x y : Nat} (h : x ≤ y) : bitLen x ≤ bitLen y := by
  unfold bitLen; split_ifs with hx hy
  · omega
  · omega
  · omega
  · exact Nat.add_le_add_right (Nat.log_mono_right h) 1

@[step]
theorem ge_2_223_spec (r : Array U64 7#usize) :
    ge_2_223 r ⦃ b => b = decide (2 ^ 223 ≤ wordsNat r.val) ⦄ := by
  unfold ge_2_223
  have hexp : wordsNat r.val =
      r.val[0]!.val + 2 ^ 64 * r.val[1]!.val + 2 ^ 128 * r.val[2]!.val +
      2 ^ 192 * r.val[3]!.val + 2 ^ 256 * r.val[4]!.val + 2 ^ 320 * r.val[5]!.val +
      2 ^ 384 * r.val[6]!.val := by
    match h : r.val, r.property with
    | [a0, a1, a2, a3, a4, a5, a6], _ => simp [wordsNat, Nat.ofDigits]; ring
  have hlt0 := (r.val[0]!).hBounds; have hlt1 := (r.val[1]!).hBounds
  have hlt2 := (r.val[2]!).hBounds; have hlt3 := (r.val[3]!).hBounds
  simp only [UScalarTy.numBits] at hlt0 hlt1 hlt2 hlt3
  step as ⟨r6, hr6⟩; step as ⟨r5, hr5⟩; step as ⟨r65, hr65⟩; step as ⟨r4, hr4⟩
  step as ⟨r654, hr654⟩
  have hr_g : ∀ k (hk : k < 7), r.val[k]'(by rw [r.property]; exact hk) = r.val[k]! :=
    fun k hk => (getElem!_pos r.val k (by rw [r.property]; exact hk)).symm
  rw [hr_g 6 (by omega)] at hr6; rw [hr_g 5 (by omega)] at hr5; rw [hr_g 4 (by omega)] at hr4
  have hor_zero : (r654 = 0#u64) ↔
      r.val[6]!.val = 0 ∧ r.val[5]!.val = 0 ∧ r.val[4]!.val = 0 := by
    have hv654 : r654.val = (r.val[6]!.val ||| r.val[5]!.val) ||| r.val[4]!.val := by
      rw [hr654, UScalar.val_or, hr65, UScalar.val_or, hr6, hr5, hr4]
    constructor
    · intro h
      have hv : r654.val = 0 := by rw [h]; rfl
      rw [hv654, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff] at hv
      exact ⟨hv.1.1, hv.1.2, hv.2⟩
    · rintro ⟨h6, h5, h4⟩
      apply UScalar.eq_of_val_eq
      rw [hv654, h6, h5, h4]; rfl
  cases hhi : (r654 != 0#u64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hr654_z : r654 = 0#u64 := by
      by_contra hne
      have : (r654 != 0#u64) = true := bne_iff_ne.mpr hne
      rw [hhi] at this; simp at this
    have ⟨h6, h5, h4⟩ := hor_zero.mp hr654_z
    step as ⟨r3, hr3⟩; step as ⟨s3, hs3⟩
    rw [hr_g 3 (by omega)] at hr3
    have hs3_v : s3.val = r.val[3]!.val / 2 ^ 31 := by rw [hs3, Nat.shiftRight_eq_div_pow, hr3]
    have hiff : (s3 != 0#u64) = decide (2 ^ 223 ≤ wordsNat r.val) := by
      have h1 : (s3 != 0#u64) = true ↔ 2 ^ 31 ≤ r.val[3]!.val := by
        simp only [bne_iff_ne, ne_eq]
        constructor
        · intro hne
          have : s3.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq h)
          rw [hs3_v] at this; omega
        · intro hge heq
          have : s3.val = 0 := by rw [heq]; rfl
          rw [hs3_v] at this; omega
      have h2 : 2 ^ 223 ≤ wordsNat r.val ↔ 2 ^ 31 ≤ r.val[3]!.val := by
        rw [hexp, h4, h5, h6]; omega
      cases hb : (s3 != 0#u64)
      · exact (decide_eq_false (by rw [h2, ← h1, hb]; simp)).symm
      · exact (decide_eq_true (h2.mpr (h1.mp hb))).symm
    exact hiff
  · simp only [↓reduceIte, WP.spec_ok]
    have hne : ¬ (r.val[6]!.val = 0 ∧ r.val[5]!.val = 0 ∧ r.val[4]!.val = 0) := by
      intro h; have := hor_zero.mpr h; simp [this] at hhi
    have hge : 2 ^ 223 ≤ wordsNat r.val := by rw [hexp]; omega
    exact (decide_eq_true hge).symm

private theorem u64_leading_zeros_val (x : U64) (hx : x.val ≠ 0) :
    (core.num.U64.leading_zeros x).val = 64 - Nat.log 2 x.val - 1 := by
  have hb := x.hBounds; simp only [UScalarTy.numBits] at hb
  have hbv : x.bv ≠ 0 := fun h => hx (by rw [← U64.bv_toNat, h]; rfl)
  have hlog : Nat.log 2 x.val < 64 := Nat.log_lt_of_lt_pow hx hb
  simp only [core.num.U64.leading_zeros, BitVec.leadingZeros, hbv, ↓reduceIte, U64.bv_toNat]
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega

@[step]
theorem bit_len_7_spec (r : Array U64 7#usize) :
    bit_len_7 r ⦃ n => n.val = bitLen (wordsNat r.val) ⦄ := by
  unfold bit_len_7 bit_len_7_loop
  apply loop.spec_decr_nat
    (measure := fun i => i.val)
    (inv := fun i => i.val ≤ 7 ∧ ∀ j, i.val ≤ j → j < 7 → r.val[j]!.val = 0)
  rotate_left 1
  · exact ⟨by scalar_tac, fun _ h1 h2 => by scalar_tac⟩
  · intro i ⟨hi, hhi⟩
    unfold bit_len_7_loop.body
    by_cases hgt : i > 0#usize
    · simp only [hgt, ↓reduceIte]
      have hiv : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨ri, hri⟩
      have hri' : ri.val = r.val[i1.val]!.val := by
        rw [hri, ← getElem!_pos r.val i1.val (by rw [r.property]; scalar_tac)]
      by_cases hnz : ri != 0#u64
      · simp only [hnz, ↓reduceIte, lift, bind_ok]
        have hri_nz : ri.val ≠ 0 := by simpa using hnz
        have hcast : (UScalar.cast .U32 i1).val = i1.val := by
          rw [UScalar.cast_val_eq, show UScalarTy.U32.numBits = 32 by rfl, Nat.mod_eq_of_lt (by omega)]
        step as ⟨i4, hi4⟩
        have hlz := u64_leading_zeros_val ri hri_nz
        have hlog_lt : Nat.log 2 ri.val < 64 := Nat.log_lt_of_lt_pow hri_nz (by have := ri.hBounds; simp only [UScalarTy.numBits] at this; exact this)
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        -- Show `wordsNat r.val = wordsNat (r.val.take i1) + 2^(64*i1) * ri`
        have hdrop0 : wordsNat (r.val.drop (i1.val + 1)) = 0 := by
          have h7v : (7#usize).val = 7 := rfl
          have hrep : r.val.drop (i1.val + 1) = List.replicate (7 - (i1.val + 1)) 0#u64 := by
            apply List.ext_getElem (by simp [r.property])
            intro k hk1 hk2
            rw [List.getElem_drop, List.getElem_replicate]
            apply UScalar.eq_of_val_eq
            rw [← getElem!_pos r.val (i1.val + 1 + k) (by rw [r.property]; simp [r.property] at hk1; omega)]
            exact hhi (i1.val + 1 + k) (by omega) (by simp [r.property] at hk1; omega)
          rw [hrep, wordsNat_replicate_zero]
        have hval_eq : wordsNat r.val = wordsNat (r.val.take i1.val) + 2 ^ (64 * i1.val) * ri.val := by
          conv_lhs => rw [← List.take_append_drop (i1.val + 1) r.val]
          rw [wordsNat_append, hdrop0, mul_zero, add_zero,
              wordsNat_take_succ r.val i1.val (by rw [r.property]; scalar_tac), hri']
        have hlo_lt : wordsNat (r.val.take i1.val) < 2 ^ (64 * i1.val) := by
          simpa [show (r.val.take i1.val).length = i1.val by simp [r.property]; omega] using wordsNat_lt (r.val.take i1.val)
        have hpos_r : 0 < wordsNat r.val := by
          rw [hval_eq]
          exact Nat.add_pos_right _ (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hri_nz))
        have hbit_eq : bitLen (wordsNat r.val) = 64 * i1.val + (Nat.log 2 ri.val + 1) := by
          set m := 64 * i1.val + (Nat.log 2 ri.val + 1)
          have hlow : 2 ^ (m - 1) ≤ wordsNat r.val := by
            rw [hval_eq, show m - 1 = 64 * i1.val + Nat.log 2 ri.val by omega, pow_add]
            have := Nat.pow_log_le_self 2 hri_nz
            nlinarith
          have hhigh : wordsNat r.val < 2 ^ m := by
            rw [hval_eq, show m = 64 * i1.val + (Nat.log 2 ri.val + 1) by rfl, pow_add]
            have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ri.val
            rw [Nat.succ_eq_add_one] at this
            nlinarith
          unfold bitLen
          rw [ite_eq_right (show wordsNat r.val ≠ 0 by omega)]
          have h1 : m - 1 ≤ Nat.log 2 (wordsNat r.val) := Nat.le_log_of_pow_le (by norm_num) hlow
          have h2 : Nat.log 2 (wordsNat r.val) < m := Nat.log_lt_of_lt_pow (by omega) hhigh
          omega
        rw [hi7, hi4, hcast, hi6, hlz, hbit_eq]; omega
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have hri0 : r.val[i1.val]!.val = 0 := by rw [← hri']; simpa using hnz
        refine ⟨by omega, fun j hj1 hj2 => ?_, by omega⟩
        by_cases hje : j = i1.val
        · subst hje; exact hri0
        · exact hhi j (by omega) hj2
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have hi0 : i.val = 0 := by scalar_tac
      have hrep : r.val = List.replicate 7 0#u64 := by
        apply List.ext_getElem (by simp [r.property])
        intro j hj1 hj2
        rw [List.getElem_replicate]
        apply UScalar.eq_of_val_eq
        rw [← getElem!_pos r.val j hj1]
        exact hhi j (by omega) (by rw [r.property] at hj1; scalar_tac)
      rw [hrep, wordsNat_replicate_zero]; rfl

@[step]
theorem cmp_gt_7_spec (a b : Array U64 7#usize) :
    cmp_gt_7 a b ⦃ r => r = decide (wordsNat b.val < wordsNat a.val) ⦄ := by
  unfold cmp_gt_7 cmp_gt_7_loop
  apply loop.spec_decr_nat
    (measure := fun i => i.val)
    (inv := fun i => i.val ≤ 7 ∧ ∀ j, i.val ≤ j → j < 7 → a.val[j]!.val = b.val[j]!.val)
  rotate_left 1
  · exact ⟨by scalar_tac, fun _ h1 h2 => by scalar_tac⟩
  · intro i ⟨hi, heq_hi⟩
    unfold cmp_gt_7_loop.body
    by_cases hgt : i > 0#usize
    · simp only [hgt, ↓reduceIte]
      have hiv : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨ai, hai⟩
      step as ⟨bi, hbi⟩
      have hai' : ai.val = a.val[i1.val]!.val := by rw [hai, ← getElem!_pos a.val i1.val (by rw [a.property]; scalar_tac)]
      have hbi' : bi.val = b.val[i1.val]!.val := by rw [hbi, ← getElem!_pos b.val i1.val (by rw [b.property]; scalar_tac)]
      by_cases hne : ai != bi
      · simp only [hne, ↓reduceIte, WP.spec_ok]
        have hdrop_eq : a.val.drop (i1.val + 1) = b.val.drop (i1.val + 1) := by
          apply List.ext_getElem (by simp [a.property, b.property])
          intro k hk1 hk2
          rw [List.getElem_drop, List.getElem_drop]
          apply UScalar.eq_of_val_eq
          rw [← getElem!_pos a.val _ (by simp [a.property] at hk1; rw [a.property]; scalar_tac),
              ← getElem!_pos b.val _ (by simp [b.property] at hk2; rw [b.property]; scalar_tac)]
          exact heq_hi (i1.val + 1 + k) (by omega) (by simp [a.property] at hk1; omega)
        have ha_sp : wordsNat a.val = wordsNat (a.val.take i1.val) + 2 ^ (64 * i1.val) * ai.val +
            2 ^ (64 * (i1.val + 1)) * wordsNat (a.val.drop (i1.val + 1)) := by
          conv_lhs => rw [← List.take_append_drop (i1.val + 1) a.val]
          rw [wordsNat_append, show (a.val.take (i1.val + 1)).length = i1.val + 1 by simp [a.property]; omega,
              wordsNat_take_succ a.val i1.val (by rw [a.property]; scalar_tac), hai']
        have hb_sp : wordsNat b.val = wordsNat (b.val.take i1.val) + 2 ^ (64 * i1.val) * bi.val +
            2 ^ (64 * (i1.val + 1)) * wordsNat (a.val.drop (i1.val + 1)) := by
          conv_lhs => rw [← List.take_append_drop (i1.val + 1) b.val]
          rw [wordsNat_append, show (b.val.take (i1.val + 1)).length = i1.val + 1 by simp [b.property]; omega,
              wordsNat_take_succ b.val i1.val (by rw [b.property]; scalar_tac), hbi', hdrop_eq]
        have hlt_a : wordsNat (a.val.take i1.val) < 2 ^ (64 * i1.val) := by
          simpa [show (a.val.take i1.val).length = i1.val by simp [a.property]; omega] using wordsNat_lt (a.val.take i1.val)
        have hlt_b : wordsNat (b.val.take i1.val) < 2 ^ (64 * i1.val) := by
          simpa [show (b.val.take i1.val).length = i1.val by simp [b.property]; omega] using wordsNat_lt (b.val.take i1.val)
        have hne' : ai.val ≠ bi.val := by simpa using hne
        have hpow : 0 < 2 ^ (64 * i1.val) := by positivity
        by_cases hgt_ab : ai > bi
        · have : bi.val + 1 ≤ ai.val := by scalar_tac
          have hlt_ba : wordsNat b.val < wordsNat a.val := by rw [ha_sp, hb_sp]; nlinarith
          simp [hgt_ab, hlt_ba]
        · have : ai.val + 1 ≤ bi.val := by scalar_tac
          have hle_ab : ¬ (wordsNat b.val < wordsNat a.val) := by rw [ha_sp, hb_sp]; nlinarith
          simp [hgt_ab, hle_ab]
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have heq_ab : a.val[i1.val]!.val = b.val[i1.val]!.val := by
          rw [← hai', ← hbi']; simpa using hne
        refine ⟨by omega, fun j hj1 hj2 => ?_, by omega⟩
        by_cases hji : j = i1.val
        · subst hji; exact heq_ab
        · exact heq_hi j (by omega) hj2
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have hi0 : i.val = 0 := by scalar_tac
      have heq_all : a.val = b.val := by
        apply List.ext_getElem (by rw [a.property, b.property])
        intro j hj1 hj2
        apply UScalar.eq_of_val_eq
        rw [← getElem!_pos a.val j hj1, ← getElem!_pos b.val j hj2]
        exact heq_hi j (by omega) (by rw [a.property] at hj1; scalar_tac)
      simp [heq_all]

/-- General word-array left shift proof for `shl_N` (`N = 7` or `N = 4`). -/
private theorem shl_words_nat {N : Nat} (x out : List U64) (ws bs : Nat)
    (hxN : x.length = N) (hoN : out.length = N) (hws : ws < N) (hbs0 : 0 < bs) (hbs64 : bs < 64)
    (hfit : wordsNat x * 2 ^ (64 * ws + bs) < 2 ^ (64 * N))
    (hlo : ∀ i < ws, out[i]!.val = 0)
    (hhi : ∀ i, ws ≤ i → i < N →
      out[i]!.val = (x[i - ws]!.val * 2 ^ bs) % 2 ^ 64 +
        if ws < i then x[i - ws - 1]!.val / 2 ^ (64 - bs) else 0) :
    wordsNat out = wordsNat x * 2 ^ (64 * ws + bs) := by
  have hprefix : ∀ k ≤ N - ws,
      wordsNat (out.take (ws + k)) + 2 ^ (64 * (ws + k)) * (if k = 0 then 0 else x[k - 1]!.val / 2 ^ (64 - bs)) =
        wordsNat (x.take k) * 2 ^ (64 * ws + bs) := by
    intro k hk
    induction k with
    | zero =>
      simp only [add_zero, ↓reduceIte, mul_zero, List.take_zero, wordsNat_nil, zero_mul]
      have hrep : out.take ws = List.replicate ws 0#u64 := by
        apply List.ext_getElem (by simp [hoN]; omega)
        intro j hj1 hj2
        rw [List.getElem_take, List.getElem_replicate]
        apply UScalar.eq_of_val_eq
        rw [← getElem!_pos out j (by simp [hoN] at hj1; omega)]
        exact hlo j (by simp [hoN] at hj1; omega)
      rw [hrep, wordsNat_replicate_zero]
    | succ k' ih =>
      have hrec := ih (by omega)
      rw [show ws + (k' + 1) = (ws + k') + 1 by omega,
          wordsNat_take_succ out (ws + k') (by omega),
          wordsNat_take_succ x k' (by omega)]
      have hout_k := hhi (ws + k') (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at hout_k
      rw [hout_k]
      have hx_lt := (x[k']!).hBounds; simp only [UScalarTy.numBits] at hx_lt
      have hdm : (x[k']!.val * 2 ^ bs) % 2 ^ 64 + 2 ^ 64 * (x[k']!.val / 2 ^ (64 - bs)) =
          x[k']!.val * 2 ^ bs := by
        have hpow64 : 2 ^ 64 = 2 ^ (64 - bs) * 2 ^ bs := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hdiv : (x[k']!.val * 2 ^ bs) / 2 ^ 64 = x[k']!.val / 2 ^ (64 - bs) := by
          rw [hpow64, Nat.mul_div_mul_right _ _ (by positivity)]
        have := Nat.div_add_mod (x[k']!.val * 2 ^ bs) (2 ^ 64)
        rw [hdiv] at this; linarith
      have hpow1 : 2 ^ (64 * (ws + k' + 1)) = 2 ^ (64 * (ws + k')) * 2 ^ 64 := by
        rw [show 64 * (ws + k' + 1) = 64 * (ws + k') + 64 by ring, pow_add]
      have hpow2 : 2 ^ (64 * k') * x[k']!.val * 2 ^ (64 * ws + bs) =
          2 ^ (64 * (ws + k')) * (x[k']!.val * 2 ^ bs) := by
        rw [show 64 * (ws + k') = 64 * k' + 64 * ws by ring, pow_add, pow_add]; ring
      cases k' with
      | zero =>
        simp only [add_zero, lt_self_iff_false, ↓reduceIte, mul_zero, Nat.add_sub_cancel,
          show (1 : Nat) ≠ 0 by omega] at hrec hpow1 ⊢
        rw [add_mul, hpow1, show 2 ^ 0 = 1 by rfl, one_mul, pow_add]
        rw [pow_add] at hrec
        have hmul_dm : 2 ^ (64 * ws) * (x[0]!.val * 2 ^ bs % 2 ^ 64) +
            2 ^ (64 * ws) * 2 ^ 64 * (x[0]!.val / 2 ^ (64 - bs)) =
            2 ^ (64 * ws) * (x[0]!.val * 2 ^ bs) := by
          rw [mul_assoc, ← Nat.mul_add, hdm]
        have hmul_r : x[0]!.val * (2 ^ (64 * ws) * 2 ^ bs) = 2 ^ (64 * ws) * (x[0]!.val * 2 ^ bs) := by ring
        linarith
      | succ m =>
        have hlt_ws : ws < ws + (m + 1) := by omega
        simp only [hlt_ws, ↓reduceIte, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega,
          Nat.add_sub_cancel] at hrec ⊢
        rw [add_mul, hpow1, hpow2]
        have hmul_dm : 2 ^ (64 * (ws + (m + 1))) * (x[m + 1]!.val * 2 ^ bs % 2 ^ 64) +
            2 ^ (64 * (ws + (m + 1))) * 2 ^ 64 * (x[m + 1]!.val / 2 ^ (64 - bs)) =
            2 ^ (64 * (ws + (m + 1))) * (x[m + 1]!.val * 2 ^ bs) := by
          rw [mul_assoc, ← Nat.mul_add, hdm]
        rw [Nat.mul_add]
        linarith
  have hfull := hprefix (N - ws) (le_refl _)
  rw [show ws + (N - ws) = N by omega, List.take_of_length_le (by omega)] at hfull
  have hdrop0 : wordsNat (x.drop (N - ws)) = 0 := by
    by_contra hne
    have hge : 1 ≤ wordsNat (x.drop (N - ws)) := by omega
    have hsp : wordsNat x = wordsNat (x.take (N - ws)) + 2 ^ (64 * (N - ws)) * wordsNat (x.drop (N - ws)) := by
      conv_lhs => rw [← List.take_append_drop (N - ws) x]
      rw [wordsNat_append, show (x.take (N - ws)).length = N - ws by simp [hxN]]
    have hpow : 2 ^ (64 * (N - ws)) * 2 ^ (64 * ws + bs) = 2 ^ (64 * N) * 2 ^ bs := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h1 : 2 ^ (64 * N) * 2 ^ bs ≤ wordsNat x * 2 ^ (64 * ws + bs) := by
      rw [hsp, add_mul, mul_assoc, mul_comm (wordsNat (x.drop (N - ws))), ← mul_assoc, hpow]
      have hmul_ge : 2 ^ (64 * N) * 2 ^ bs ≤ 2 ^ (64 * N) * 2 ^ bs * wordsNat (x.drop (N - ws)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : 2 ^ (64 * N) ≤ 2 ^ (64 * N) * 2 ^ bs := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hxtake : wordsNat (x.take (N - ws)) = wordsNat x := by
    conv_rhs => rw [← List.take_append_drop (N - ws) x]
    rw [wordsNat_append, hdrop0, mul_zero, add_zero]
  rw [hxtake] at hfull
  have htop0 : (if N - ws = 0 then 0 else x[N - ws - 1]!.val / 2 ^ (64 - bs)) = 0 := by
    split_ifs with h0
    · rfl
    · by_contra hne
      have hge : 1 ≤ x[N - ws - 1]!.val / 2 ^ (64 - bs) := Nat.pos_of_ne_zero hne
      have hmul : 2 ^ (64 * N) ≤ 2 ^ (64 * N) * (x[N - ws - 1]!.val / 2 ^ (64 - bs)) :=
        Nat.le_mul_of_pos_right _ hge
      have hfull_eq : wordsNat out + 2 ^ (64 * N) * (x[N - ws - 1]!.val / 2 ^ (64 - bs)) =
          wordsNat x * 2 ^ (64 * ws + bs) := by simpa [h0] using hfull
      omega
  rw [htop0, mul_zero, add_zero] at hfull
  exact hfull

@[step]
theorem shl_7_spec (x : Array U64 7#usize) (shift : U32)
    (hsh : shift.val < 448) (hfit : wordsNat x.val * 2 ^ shift.val < 2 ^ 448) :
    shl_7 x shift ⦃ out => wordsNat out.val = wordsNat x.val * 2 ^ shift.val ⦄ := by
  unfold shl_7
  step as ⟨q, hq⟩
  simp only [lift, bind_ok]
  step as ⟨bs, hbs⟩
  have hws_v : (UScalar.cast .Usize q).val = shift.val / 64 := by
    have hq_lt : q.val < 7 := by rw [hq]; omega
    rw [UScalar.cast_val_eq, hq, Nat.mod_eq_of_lt (by scalar_tac)]
  generalize UScalar.cast .Usize q = ws at hws_v ⊢
  have hbs_v : bs.val = shift.val % 64 := hbs
  have hsh_eq : shift.val = 64 * ws.val + bs.val := by omega
  have h7v : (7#usize).val = 7 := rfl
  have h0u32 : (0#u32).val = 0 := rfl
  by_cases hbs0 : bs = 0#u32
  · simp only [hbs0, ↓reduceIte]
    have hbs_z : bs.val = 0 := by rw [hbs0]; rfl
    step with array_index_mut_range_spec (Array.repeat 7#usize 0#u64) ws 7#usize (by omega) (by omega)
      as ⟨s, back, hslen, hback⟩
    step as ⟨len, hlen⟩
    step with slice_index_range_to_spec x len (by omega) as ⟨s1, hs1_val, hs1_len⟩
    step with copy_from_slice_spec core.marker.CopyU64 s s1 (by omega) as ⟨s2, hs2⟩
    have hbv : (back s2).val = List.replicate ws.val 0#u64 ++ x.val.take (7 - ws.val) := by
      have := hback s2 (by rw [hs2]; omega)
      rw [this, hs2, hs1_val, hlen, show (Array.repeat 7#usize 0#u64).val = List.replicate 7 0#u64 by rfl,
          List.take_replicate, List.drop_replicate, Nat.min_eq_left (by omega : ws.val ≤ 7),
          Nat.sub_self, List.replicate_zero, List.append_nil]
    rw [hbv, wordsNat_append, wordsNat_replicate_zero, zero_add, List.length_replicate,
        hsh_eq, hbs_z, add_zero]
    have hdrop0 : wordsNat (x.val.drop (7 - ws.val)) = 0 := by
      by_contra hne
      have hge : 1 ≤ wordsNat (x.val.drop (7 - ws.val)) := by omega
      have hsp : wordsNat x.val = wordsNat (x.val.take (7 - ws.val)) +
          2 ^ (64 * (7 - ws.val)) * wordsNat (x.val.drop (7 - ws.val)) := by
        conv_lhs => rw [← List.take_append_drop (7 - ws.val) x.val]
        rw [wordsNat_append, show (x.val.take (7 - ws.val)).length = 7 - ws.val by simp [x.property]]
      rw [hsp, hsh_eq, hbs_z, add_zero, add_mul] at hfit
      have hpow : 2 ^ (64 * (7 - ws.val)) * wordsNat (x.val.drop (7 - ws.val)) * 2 ^ (64 * ws.val) =
          2 ^ 448 * wordsNat (x.val.drop (7 - ws.val)) := by
        rw [mul_comm _ (wordsNat _), mul_assoc, ← pow_add, show 64 * (7 - ws.val) + 64 * ws.val = 448 by omega]; ring
      rw [hpow] at hfit
      have : 2 ^ 448 ≤ 2 ^ 448 * wordsNat (x.val.drop (7 - ws.val)) := Nat.le_mul_of_pos_right _ hge
      omega
    have htake : wordsNat (x.val.take (7 - ws.val)) = wordsNat x.val := by
      conv_rhs => rw [← List.take_append_drop (7 - ws.val) x.val]
      rw [wordsNat_append, hdrop0, mul_zero, add_zero]
    rw [htake, mul_comm]
  · simp only [hbs0, ↓reduceIte]
    have hbs_pos : 0 < bs.val := by
      by_contra h0; exact hbs0 (UScalar.eq_of_val_eq (by omega))
    unfold shl_7_loop
    apply loop.spec_decr_nat
      (measure := fun (it, _) => 7 - it.start.val)
      (inv := fun (it, oo) =>
        ws.val ≤ it.start.val ∧ it.start.val ≤ 7 ∧ it.end = 7#usize ∧
        (∀ j < ws.val, oo.val[j]!.val = 0) ∧
        (∀ j, ws.val ≤ j → j < it.start.val →
          oo.val[j]!.val = (x.val[j - ws.val]!.val * 2 ^ bs.val) % 2 ^ 64 +
            if ws.val < j then x.val[j - ws.val - 1]!.val / 2 ^ (64 - bs.val) else 0))
    rotate_left 1
    · dsimp only
      exact ⟨le_refl _, by omega, rfl,
        fun j hj => by
          rw [show (Array.repeat 7#usize 0#u64).val = List.replicate 7 0#u64 by rfl,
              getElem!_pos _ j (by simp; omega), List.getElem_replicate]; rfl,
        fun j h1 h2 => by omega⟩
    · rintro ⟨it, oo⟩ ⟨hwle, hst, hit_end, hlo, hhi⟩
      dsimp only at hwle hst hit_end hlo hhi ⊢
      unfold shl_7_loop.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (7#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 7 := by omega
        step as ⟨i1, hi1⟩
        step as ⟨xi1, hxi1⟩
        step as ⟨v, hv⟩
        have hsz : U64.size = 2 ^ 64 := by scalar_tac
        have hv_eq : v.val = (x.val[i.val - ws.val]!.val * 2 ^ bs.val) % 2 ^ 64 := by
          rw [hv, Nat.shiftLeft_eq, hsz, hxi1, ← getElem!_pos x.val i1.val (by rw [x.property]; omega), hi1]
        have hbr :
            (if i > ws then do
              let i3 ← i1 - 1#usize
              let i4 ← Array.index_usize x i3
              let i5 ← 64#u32 - bs
              let i6 ← i4 >>> i5
              ok (v ||| i6)
             else ok v)
            ⦃ v1 => v1.val = (x.val[i.val - ws.val]!.val * 2 ^ bs.val) % 2 ^ 64 +
                if ws.val < i.val then x.val[i.val - ws.val - 1]!.val / 2 ^ (64 - bs.val) else 0 ⦄ := by
          by_cases hgt : i > ws
          · have hgt' : ws.val < i.val := hgt
            simp only [hgt, hgt', ↓reduceIte]
            step as ⟨i3, hi3⟩
            step as ⟨xi3, hxi3⟩
            step as ⟨i5, hi5⟩
            step as ⟨i6, hi6⟩
            have hi6_v : i6.val = x.val[i.val - ws.val - 1]!.val / 2 ^ (64 - bs.val) := by
              rw [hi6, Nat.shiftRight_eq_div_pow, hi5, hxi3,
                  ← getElem!_pos x.val i3.val (by rw [x.property]; omega), hi3, hi1]
            have hi6_lt : i6.val < 2 ^ bs.val := by
              rw [hi6_v]
              have hxb := (x.val[i.val - ws.val - 1]!).hBounds; simp only [UScalarTy.numBits] at hxb
              have hpow : 2 ^ 64 = 2 ^ (64 - bs.val) * 2 ^ bs.val := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [hpow] at hxb; exact Nat.div_lt_of_lt_mul (by linarith)
            have hv_div : v.val = (v.val / 2 ^ bs.val) * 2 ^ bs.val := by
              rw [hv_eq]
              have hpow : 2 ^ 64 = 2 ^ (64 - bs.val) * 2 ^ bs.val := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              have hdvd : 2 ^ bs.val ∣ (x.val[i.val - ws.val]!.val * 2 ^ bs.val) % 2 ^ 64 := by
                rw [hpow, Nat.mul_mod_mul_right]; exact dvd_mul_left _ _
              exact (Nat.div_mul_cancel hdvd).symm
            have hor : (v ||| i6).val = v.val + i6.val := by
              have h1 : (v ||| i6).val = v.val ||| i6.val := by simp
              rw [h1, hv_div, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hi6_lt, Nat.shiftLeft_eq]
            rw [hor, hv_eq, hi6_v]
          · have hgt' : ¬ (ws.val < i.val) := hgt
            simp [hgt, hgt', hv_eq]
        step with hbr as ⟨v1, hv1⟩
        step as ⟨oo1, hoo1⟩
        refine ⟨by omega, by omega, hit1_end, ?_, ?_, by omega⟩
        · intro j hj
          rw [hoo1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [oo.property]; omega),
              List.getElem_set_ne (by omega), ← getElem!_pos oo.val j (by rw [oo.property]; omega)]
          exact hlo j hj
        · intro j hj1 hj2
          rw [hoo1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [oo.property]; omega)]
          by_cases hji : j = i.val
          · subst hji; rw [List.getElem_set_self, hv1]
          · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos oo.val j (by rw [oo.property]; omega)]
            exact hhi j hj1 (by omega)
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h7 : it.start.val = 7 := by omega
        rw [hsh_eq]
        exact shl_words_nat x.val oo.val ws.val bs.val x.property oo.property (by omega) hbs_pos (by omega)
          (by rw [← hsh_eq]; exact hfit) hlo (fun j hj1 hj2 => hhi j hj1 (by omega))

@[step]
theorem shl_4_spec (x : Array U64 4#usize) (shift : U32)
    (hsh : shift.val < 256) (hfit : wordsNat x.val * 2 ^ shift.val < 2 ^ 256) :
    shl_4 x shift ⦃ out => wordsNat out.val = wordsNat x.val * 2 ^ shift.val ⦄ := by
  unfold shl_4
  step as ⟨q, hq⟩
  simp only [lift, bind_ok]
  step as ⟨bs, hbs⟩
  have hws_v : (UScalar.cast .Usize q).val = shift.val / 64 := by
    have hq_lt : q.val < 4 := by rw [hq]; omega
    rw [UScalar.cast_val_eq, hq, Nat.mod_eq_of_lt (by scalar_tac)]
  generalize UScalar.cast .Usize q = ws at hws_v ⊢
  have hbs_v : bs.val = shift.val % 64 := hbs
  have hsh_eq : shift.val = 64 * ws.val + bs.val := by omega
  have h4v : (4#usize).val = 4 := rfl
  have h0u32 : (0#u32).val = 0 := rfl
  by_cases hbs0 : bs = 0#u32
  · simp only [hbs0, ↓reduceIte]
    have hbs_z : bs.val = 0 := by rw [hbs0]; rfl
    step with array_index_mut_range_spec (Array.repeat 4#usize 0#u64) ws 4#usize (by omega) (by omega)
      as ⟨s, back, hslen, hback⟩
    step as ⟨len, hlen⟩
    step with slice_index_range_to_spec x len (by omega) as ⟨s1, hs1_val, hs1_len⟩
    step with copy_from_slice_spec core.marker.CopyU64 s s1 (by omega) as ⟨s2, hs2⟩
    have hbv : (back s2).val = List.replicate ws.val 0#u64 ++ x.val.take (4 - ws.val) := by
      have := hback s2 (by rw [hs2]; omega)
      rw [this, hs2, hs1_val, hlen, show (Array.repeat 4#usize 0#u64).val = List.replicate 4 0#u64 by rfl,
          List.take_replicate, List.drop_replicate, Nat.min_eq_left (by omega : ws.val ≤ 4),
          Nat.sub_self, List.replicate_zero, List.append_nil]
    rw [hbv, wordsNat_append, wordsNat_replicate_zero, zero_add, List.length_replicate,
        hsh_eq, hbs_z, add_zero]
    have hdrop0 : wordsNat (x.val.drop (4 - ws.val)) = 0 := by
      by_contra hne
      have hge : 1 ≤ wordsNat (x.val.drop (4 - ws.val)) := by omega
      have hsp : wordsNat x.val = wordsNat (x.val.take (4 - ws.val)) +
          2 ^ (64 * (4 - ws.val)) * wordsNat (x.val.drop (4 - ws.val)) := by
        conv_lhs => rw [← List.take_append_drop (4 - ws.val) x.val]
        rw [wordsNat_append, show (x.val.take (4 - ws.val)).length = 4 - ws.val by simp [x.property]]
      rw [hsp, hsh_eq, hbs_z, add_zero, add_mul] at hfit
      have hpow : 2 ^ (64 * (4 - ws.val)) * wordsNat (x.val.drop (4 - ws.val)) * 2 ^ (64 * ws.val) =
          2 ^ 256 * wordsNat (x.val.drop (4 - ws.val)) := by
        rw [mul_comm _ (wordsNat _), mul_assoc, ← pow_add, show 64 * (4 - ws.val) + 64 * ws.val = 256 by omega]; ring
      rw [hpow] at hfit
      have : 2 ^ 256 ≤ 2 ^ 256 * wordsNat (x.val.drop (4 - ws.val)) := Nat.le_mul_of_pos_right _ hge
      omega
    have htake : wordsNat (x.val.take (4 - ws.val)) = wordsNat x.val := by
      conv_rhs => rw [← List.take_append_drop (4 - ws.val) x.val]
      rw [wordsNat_append, hdrop0, mul_zero, add_zero]
    rw [htake, mul_comm]
  · simp only [hbs0, ↓reduceIte]
    have hbs_pos : 0 < bs.val := by
      by_contra h0; exact hbs0 (UScalar.eq_of_val_eq (by omega))
    unfold shl_4_loop
    apply loop.spec_decr_nat
      (measure := fun (it, _) => 4 - it.start.val)
      (inv := fun (it, oo) =>
        ws.val ≤ it.start.val ∧ it.start.val ≤ 4 ∧ it.end = 4#usize ∧
        (∀ j < ws.val, oo.val[j]!.val = 0) ∧
        (∀ j, ws.val ≤ j → j < it.start.val →
          oo.val[j]!.val = (x.val[j - ws.val]!.val * 2 ^ bs.val) % 2 ^ 64 +
            if ws.val < j then x.val[j - ws.val - 1]!.val / 2 ^ (64 - bs.val) else 0))
    rotate_left 1
    · dsimp only
      exact ⟨le_refl _, by omega, rfl,
        fun j hj => by
          rw [show (Array.repeat 4#usize 0#u64).val = List.replicate 4 0#u64 by rfl,
              getElem!_pos _ j (by simp; omega), List.getElem_replicate]; rfl,
        fun j h1 h2 => by omega⟩
    · rintro ⟨it, oo⟩ ⟨hwle, hst, hit_end, hlo, hhi⟩
      dsimp only at hwle hst hit_end hlo hhi ⊢
      unfold shl_4_loop.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (4#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 4 := by omega
        step as ⟨i1, hi1⟩
        step as ⟨xi1, hxi1⟩
        step as ⟨v, hv⟩
        have hsz : U64.size = 2 ^ 64 := by scalar_tac
        have hv_eq : v.val = (x.val[i.val - ws.val]!.val * 2 ^ bs.val) % 2 ^ 64 := by
          rw [hv, Nat.shiftLeft_eq, hsz, hxi1, ← getElem!_pos x.val i1.val (by rw [x.property]; omega), hi1]
        have hbr :
            (if i > ws then do
              let i3 ← i1 - 1#usize
              let i4 ← Array.index_usize x i3
              let i5 ← 64#u32 - bs
              let i6 ← i4 >>> i5
              ok (v ||| i6)
             else ok v)
            ⦃ v1 => v1.val = (x.val[i.val - ws.val]!.val * 2 ^ bs.val) % 2 ^ 64 +
                if ws.val < i.val then x.val[i.val - ws.val - 1]!.val / 2 ^ (64 - bs.val) else 0 ⦄ := by
          by_cases hgt : i > ws
          · have hgt' : ws.val < i.val := hgt
            simp only [hgt, hgt', ↓reduceIte]
            step as ⟨i3, hi3⟩
            step as ⟨xi3, hxi3⟩
            step as ⟨i5, hi5⟩
            step as ⟨i6, hi6⟩
            have hi6_v : i6.val = x.val[i.val - ws.val - 1]!.val / 2 ^ (64 - bs.val) := by
              rw [hi6, Nat.shiftRight_eq_div_pow, hi5, hxi3,
                  ← getElem!_pos x.val i3.val (by rw [x.property]; omega), hi3, hi1]
            have hi6_lt : i6.val < 2 ^ bs.val := by
              rw [hi6_v]
              have hxb := (x.val[i.val - ws.val - 1]!).hBounds; simp only [UScalarTy.numBits] at hxb
              have hpow : 2 ^ 64 = 2 ^ (64 - bs.val) * 2 ^ bs.val := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [hpow] at hxb; exact Nat.div_lt_of_lt_mul (by linarith)
            have hv_div : v.val = (v.val / 2 ^ bs.val) * 2 ^ bs.val := by
              rw [hv_eq]
              have hpow : 2 ^ 64 = 2 ^ (64 - bs.val) * 2 ^ bs.val := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              have hdvd : 2 ^ bs.val ∣ (x.val[i.val - ws.val]!.val * 2 ^ bs.val) % 2 ^ 64 := by
                rw [hpow, Nat.mul_mod_mul_right]; exact dvd_mul_left _ _
              exact (Nat.div_mul_cancel hdvd).symm
            have hor : (v ||| i6).val = v.val + i6.val := by
              have h1 : (v ||| i6).val = v.val ||| i6.val := by simp
              rw [h1, hv_div, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hi6_lt, Nat.shiftLeft_eq]
            rw [hor, hv_eq, hi6_v]
          · have hgt' : ¬ (ws.val < i.val) := hgt
            simp [hgt, hgt', hv_eq]
        step with hbr as ⟨v1, hv1⟩
        step as ⟨oo1, hoo1⟩
        refine ⟨by omega, by omega, hit1_end, ?_, ?_, by omega⟩
        · intro j hj
          rw [hoo1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [oo.property]; omega),
              List.getElem_set_ne (by omega), ← getElem!_pos oo.val j (by rw [oo.property]; omega)]
          exact hlo j hj
        · intro j hj1 hj2
          rw [hoo1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [oo.property]; omega)]
          by_cases hji : j = i.val
          · subst hji; rw [List.getElem_set_self, hv1]
          · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos oo.val j (by rw [oo.property]; omega)]
            exact hhi j hj1 (by omega)
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h4 : it.start.val = 4 := by omega
        rw [hsh_eq]
        exact shl_words_nat x.val oo.val ws.val bs.val x.property oo.property (by omega) hbs_pos (by omega)
          (by rw [← hsh_eq]; exact hfit) hlo (fun j hj1 hj2 => hhi j hj1 (by omega))

@[step]
theorem sub_7_spec (a b : Array U64 7#usize) (hle : wordsNat b.val ≤ wordsNat a.val) :
    sub_7 a b ⦃ out => wordsNat out.val = wordsNat a.val - wordsNat b.val ⦄ := by
  unfold sub_7 sub_7_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => 7 - it.start.val)
    (inv := fun (it, oo, br) =>
      it.start.val ≤ 7 ∧ it.end = 7#usize ∧ br.val ≤ 1 ∧
      (wordsNat (a.val.take it.start.val) : Int) - wordsNat (b.val.take it.start.val) =
        wordsNat (oo.val.take it.start.val) - 2 ^ (64 * it.start.val) * br.val)
  rotate_left 1
  · exact ⟨by scalar_tac, rfl, by scalar_tac, by simp [wordsNat_nil]⟩
  · rintro ⟨it, oo, br⟩ ⟨hst, hit_end, hbr, hinv⟩
    dsimp only at hst hit_end hbr hinv ⊢
    unfold sub_7_loop.body
    step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
    rw [hit_end] at hit1_end hstep
    by_cases hlt : it.start.val < (7#usize).val
    · simp only [hlt, ↓reduceIte] at hstep
      obtain ⟨rfl, hst1⟩ := hstep
      set i := it.start
      have hiv : i.val < 7 := by scalar_tac
      step as ⟨ai, hai⟩
      step as ⟨bi, hbi⟩
      simp only [lift, bind_ok]
      have hsw := sub_word_u64 ai bi br hbr
      obtain ⟨d1, b1, h1⟩ : ∃ a b, core.num.U64.overflowing_sub ai bi = (a, b) := ⟨_, _, rfl⟩
      simp only [h1, uncurry] at hsw ⊢
      obtain ⟨d2, b2, h2⟩ : ∃ a b, core.num.U64.overflowing_sub d1 br = (a, b) := ⟨_, _, rfl⟩
      simp only [h2] at hsw ⊢
      step as ⟨oo1, hoo1⟩
      have hif : (if b1 then ok true else ok b2) ⦃ b21 => b21 = (if b1 then true else b2) ⦄ := by
        cases b1 <;> simp
      step with hif as ⟨b21, hb21⟩
      subst hb21
      have htake_o : oo1.val.take (i.val + 1) = oo.val.take i.val ++ [d2] := by
        have hlen : oo.val.length = 7 := oo.property
        rw [hoo1, Std.Array.set_val_eq]
        apply List.ext_getElem (by simp [hlen]; omega)
        intro k hk1 hk2
        have htk : (oo.val.take i.val).length = i.val := by simp [hlen]; omega
        by_cases hkl : k < i.val
        · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take,
              List.getElem_set_ne (by omega)]
        · have hki : k = i.val := by simp [hlen] at hk1; omega
          subst hki; rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_set_self]; simp [htk]
      refine ⟨by omega, hit1_end, hsw.1, ?_, by omega⟩
      rw [hst1, htake_o, wordsNat_append, wordsNat_cons, wordsNat_nil, mul_zero, add_zero,
          show (oo.val.take i.val).length = i.val by simp [oo.property]; omega,
          wordsNat_take_succ a.val i.val (by rw [a.property]; exact hiv),
          wordsNat_take_succ b.val i.val (by rw [b.property]; exact hiv),
          show 64 * (i.val + 1) = 64 * i.val + 64 by ring, pow_add]
      have hai' : a.val[i.val]!.val = ai.val := by rw [hai, getElem!_pos a.val i.val (by rw [a.property]; exact hiv)]
      have hbi' : b.val[i.val]!.val = bi.val := by rw [hbi, getElem!_pos b.val i.val (by rw [b.property]; exact hiv)]
      rw [hai', hbi']; push_cast
      linear_combination hinv + (2 : Int) ^ (64 * i.val) * hsw.2
    · simp only [hlt, ↓reduceIte] at hstep
      subst hstep
      simp only [WP.spec_ok]
      have h7 : it.start.val = 7 := by scalar_tac
      rw [h7, List.take_of_length_le (by rw [a.property]; scalar_tac),
          List.take_of_length_le (by rw [b.property]; scalar_tac),
          List.take_of_length_le (by rw [oo.property]; scalar_tac)] at hinv
      have hoo_lt : wordsNat oo.val < 2 ^ 448 := by simpa [oo.property] using wordsNat_lt oo.val
      have hbr0 : br.val = 0 := by omega
      rw [hbr0] at hinv; omega

@[step]
theorem add_4_spec (a b : Array U64 4#usize) (hfit : wordsNat a.val + wordsNat b.val < 2 ^ 256) :
    add_4 a b ⦃ out => wordsNat out.val = wordsNat a.val + wordsNat b.val ⦄ := by
  unfold add_4 add_4_loop
  apply loop.spec_decr_nat
    (measure := fun (it, _, _) => 4 - it.start.val)
    (inv := fun (it, oo, cr) =>
      it.start.val ≤ 4 ∧ it.end = 4#usize ∧ cr.val ≤ 1 ∧
      wordsNat (oo.val.take it.start.val) + 2 ^ (64 * it.start.val) * cr.val =
        wordsNat (a.val.take it.start.val) + wordsNat (b.val.take it.start.val))
  rotate_left 1
  · exact ⟨by scalar_tac, rfl, by scalar_tac, by simp [wordsNat_nil]⟩
  · rintro ⟨it, oo, cr⟩ ⟨hst, hit_end, hcr, hinv⟩
    dsimp only at hst hit_end hcr hinv ⊢
    unfold add_4_loop.body
    step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
    rw [hit_end] at hit1_end hstep
    by_cases hlt : it.start.val < (4#usize).val
    · simp only [hlt, ↓reduceIte] at hstep
      obtain ⟨rfl, hst1⟩ := hstep
      set i := it.start
      have hiv : i.val < 4 := by scalar_tac
      step as ⟨ai, hai⟩
      step as ⟨bi, hbi⟩
      simp only [lift, bind_ok]
      have haw := add_word_u64 ai bi cr hcr
      obtain ⟨s1, c1, h1⟩ : ∃ a b, core.num.U64.overflowing_add ai bi = (a, b) := ⟨_, _, rfl⟩
      simp only [h1, uncurry] at haw ⊢
      obtain ⟨s2, c2, h2⟩ : ∃ a b, core.num.U64.overflowing_add s1 cr = (a, b) := ⟨_, _, rfl⟩
      simp only [h2] at haw ⊢
      step as ⟨oo1, hoo1⟩
      have hif : (if c1 then ok true else ok c2) ⦃ c21 => c21 = (if c1 then true else c2) ⦄ := by
        cases c1 <;> simp
      step with hif as ⟨c21, hc21⟩
      subst hc21
      have htake_o : oo1.val.take (i.val + 1) = oo.val.take i.val ++ [s2] := by
        have hlen : oo.val.length = 4 := oo.property
        rw [hoo1, Std.Array.set_val_eq]
        apply List.ext_getElem (by simp [hlen]; omega)
        intro k hk1 hk2
        have htk : (oo.val.take i.val).length = i.val := by simp [hlen]; omega
        by_cases hkl : k < i.val
        · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take,
              List.getElem_set_ne (by omega)]
        · have hki : k = i.val := by simp [hlen] at hk1; omega
          subst hki; rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_set_self]; simp [htk]
      refine ⟨by omega, hit1_end, haw.1, ?_, by omega⟩
      rw [hst1, htake_o, wordsNat_append, wordsNat_cons, wordsNat_nil, mul_zero, add_zero,
          show (oo.val.take i.val).length = i.val by simp [oo.property]; omega,
          wordsNat_take_succ a.val i.val (by rw [a.property]; exact hiv),
          wordsNat_take_succ b.val i.val (by rw [b.property]; exact hiv),
          show 64 * (i.val + 1) = 64 * i.val + 64 by ring, pow_add]
      have hai' : a.val[i.val]!.val = ai.val := by rw [hai, getElem!_pos a.val i.val (by rw [a.property]; exact hiv)]
      have hbi' : b.val[i.val]!.val = bi.val := by rw [hbi, getElem!_pos b.val i.val (by rw [b.property]; exact hiv)]
      rw [hai', hbi']
      have hmul := congrArg (2 ^ (64 * i.val) * ·) haw.2
      linarith
    · simp only [hlt, ↓reduceIte] at hstep
      subst hstep
      simp only [WP.spec_ok]
      have h4 : it.start.val = 4 := by scalar_tac
      rw [h4, List.take_of_length_le (by rw [oo.property]; scalar_tac),
          List.take_of_length_le (by rw [a.property]; scalar_tac),
          List.take_of_length_le (by rw [b.property]; scalar_tac)] at hinv
      have hcr0 : cr.val = 0 := by omega
      rw [hcr0, mul_zero, add_zero] at hinv
      exact hinv

/-- Direct Aeneas proof of `half_gcd_split_448`.
    Matches the exact precondition of `half_gcd_verify_iff` in `Rind.Curve448Group`! -/
@[step]
theorem half_gcd_split_448_spec (k : Array U8 56#usize) (hk : leNat k.val < n448) :
    half_gcd_split_448 k ⦃ res =>
      wordsNat res.1.val < 2 ^ 223 ∧
      0 < wordsNat res.2.1.val ∧ wordsNat res.2.1.val < 2 ^ 223 ∧
      (wordsNat res.1.val : Int) ≡
        (if res.2.2 then -(wordsNat res.2.1.val : Int) else (wordsNat res.2.1.val : Int)) *
          (leNat k.val : Int) [ZMOD (n448 : Int)] ⦄ := by
  unfold half_gcd_split_448
  step with bytes56_to_words7_spec k as ⟨small_r0, hsr0⟩
  have hloop :
      half_gcd_split_448_loop ORDER_WORDS small_r0 (Array.repeat 4#usize 0#u64)
        (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]) false true ⦃ out =>
        wordsNat out.1.val < 2 ^ 223 ∧
        0 < wordsNat out.2.1.val ∧ wordsNat out.2.1.val < 2 ^ 223 ∧
        (wordsNat out.1.val : Int) ≡
          (if out.2.2 then (wordsNat out.2.1.val : Int) else -(wordsNat out.2.1.val : Int)) *
            (leNat k.val : Int) [ZMOD (n448 : Int)] ⦄ := by
    unfold half_gcd_split_448_loop
    apply loop.spec_decr_nat
      (measure := fun (br, sr, _, _, _, _) => wordsNat br.val + wordsNat sr.val)
      (inv := fun (br, sr, bt, st, bfk, sfk) =>
        let r0 := wordsNat br.val; let r1 := wordsNat sr.val
        let t0 := wordsNat bt.val; let t1 := wordsNat st.val
        r1 ≤ r0 ∧ 2 ^ 223 ≤ r0 ∧ 0 < t1 ∧
        r0 * t1 + r1 * t0 = n448 ∧
        bfk = !sfk ∧
        (r0 : Int) ≡ (if bfk then (t0 : Int) else -(t0 : Int)) * (leNat k.val : Int) [ZMOD (n448 : Int)] ∧
        (r1 : Int) ≡ (if sfk then (t1 : Int) else -(t1 : Int)) * (leNat k.val : Int) [ZMOD (n448 : Int)])
    rotate_left 1
    · dsimp only
      have ht0 : wordsNat (Array.repeat 4#usize 0#u64).val = 0 := wordsNat_replicate_zero 4
      have ht1 : wordsNat (Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]).val = 1 := by
        simp [Array.make, wordsNat, Nat.ofDigits]
      have hn_ge223 : 2 ^ 223 ≤ n448 := by unfold n448; decide
      rw [ORDER_WORDS_val, hsr0, ht0, ht1]
      refine ⟨by omega, hn_ge223, by norm_num, by ring, rfl, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, neg_zero, zero_mul]
        exact Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
      · simp
    · rintro ⟨br, sr, bt, st, bfk, sfk⟩ ⟨hle, hr0_ge223, ht1_pos, hbez, hflip, hcong0, hcong1⟩
      dsimp only at hle hr0_ge223 ht1_pos hbez hflip hcong0 hcong1 ⊢
      have hr0_pos : 0 < wordsNat br.val := by omega
      unfold half_gcd_split_448_loop.body
      step with ge_2_223_spec sr as ⟨bge, hbge⟩
      by_cases hge : 2 ^ 223 ≤ wordsNat sr.val
      · have hbge_t : bge = true := by rw [hbge, decide_eq_true hge]
        simp only [hbge_t, ↓reduceIte]
        have hr1_pos : 0 < wordsNat sr.val := by omega
        step with bit_len_7_spec br as ⟨bl0, hbl0⟩
        step with bit_len_7_spec sr as ⟨bl1, hbl1⟩
        have hbl_le : bl1.val ≤ bl0.val := by rw [hbl0, hbl1]; exact bitLen_mono hle
        step as ⟨shift, hshift⟩
        have hbl0_le : bl0.val ≤ 448 := by
          rw [hbl0]
          have hbr_lt : wordsNat br.val < 2 ^ 448 := by simpa [br.property] using wordsNat_lt br.val
          unfold bitLen; split_ifs with h0
          · omega
          · have := Nat.log_lt_of_lt_pow h0 hbr_lt; omega
        have hbl1_ge : 1 ≤ bl1.val := by
          rw [hbl1]; unfold bitLen; rw [ite_eq_right (by omega)]; omega
        have hsh_lt448 : shift.val < 448 := by omega
        -- Prove `wordsNat sr * 2 ^ shift < 2 ^ 448` (in fact `< 2 * wordsNat br < 2 * n448 < 2^448`)
        have hsr_sh_lt_2br : wordsNat sr.val * 2 ^ shift.val < 2 * wordsNat br.val := by
          have h1 := lt_pow_bitLen (wordsNat sr.val)
          have h2 := pow_bitLen_le hr0_pos
          rw [← hbl1] at h1; rw [← hbl0] at h2
          have hpow : 2 ^ bl1.val * 2 ^ shift.val = 2 * 2 ^ (bl0.val - 1) := by
            rw [← pow_add, show bl1.val + shift.val = (bl0.val - 1) + 1 by omega, pow_succ, mul_comm]
          have hmul : wordsNat sr.val * 2 ^ shift.val < 2 ^ bl1.val * 2 ^ shift.val :=
            Nat.mul_lt_mul_of_pos_right h1 (by positivity)
          linarith
        have hbr_le_n : wordsNat br.val ≤ n448 := by
          have : wordsNat br.val * 1 ≤ wordsNat br.val * wordsNat st.val := Nat.mul_le_mul_left _ ht1_pos
          omega
        have h2n_lt : 2 * n448 < 2 ^ 448 := by unfold n448; decide
        step with shl_7_spec sr shift hsh_lt448 (by omega) as ⟨shifted, hshifted⟩
        step with cmp_gt_7_spec shifted br as ⟨b1, hb1⟩
        have hbranch :
            (if b1 then do let shift2 ← shift - 1#u32; let shifted2 ← shl_7 sr shift2; ok (shift2, shifted2)
             else ok (shift, shifted))
            ⦃ p => p.1.val < 256 ∧ wordsNat p.2.val = wordsNat sr.val * 2 ^ p.1.val ∧
                wordsNat p.2.val ≤ wordsNat br.val ∧ 0 < wordsNat p.2.val ⦄ := by
          have hbl1_224 : 224 ≤ bl1.val := by
            rw [hbl1]; unfold bitLen; rw [ite_eq_right (by omega)]
            have := Nat.le_log_of_pow_le (by norm_num) hge; omega
          have hsh_lt256 : shift.val < 256 := by omega
          by_cases hgt : wordsNat br.val < wordsNat shifted.val
          · have hb1_t : b1 = true := by rw [hb1, decide_eq_true hgt]
            simp only [hb1_t, ↓reduceIte]
            have hsh_pos : 1 ≤ shift.val := by
              by_contra h0
              have : shift.val = 0 := by omega
              rw [hshifted, this, pow_zero, mul_one] at hgt; omega
            step as ⟨shift2, hshift2⟩
            have hsh2_le : wordsNat sr.val * 2 ^ shift2.val ≤ wordsNat br.val := by
              have hpow : 2 ^ shift.val = 2 * 2 ^ shift2.val := by
                rw [show shift.val = shift2.val + 1 by omega, pow_succ, mul_comm]
              rw [hpow] at hsr_sh_lt_2br; linarith
            step with shl_7_spec sr shift2 (by omega) (by omega) as ⟨shifted2, hshifted2⟩
            refine ⟨by omega, hshifted2, by rw [hshifted2]; exact hsh2_le, ?_⟩
            rw [hshifted2]; exact Nat.mul_pos hr1_pos (by positivity)
          · have hb1_f : b1 = false := by rw [hb1, decide_eq_false hgt]
            simp only [hb1_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            refine ⟨hsh_lt256, hshifted, by omega, ?_⟩
            rw [hshifted]; exact Nat.mul_pos hr1_pos (by positivity)
        step with hbranch as ⟨shift1, shifted1, hsh1_lt256, hsh1_val, hsh1_le, hsh1_pos⟩
        step with sub_7_spec br shifted1 hsh1_le as ⟨big_r1, hbr1⟩
        -- Bound `bt + st * 2^shift1`: since `r1 * (bt + st * 2^shift1) ≤ r0 * t1 + r1 * t0 = n448`
        -- and `r1 ≥ 2^223`, we have `bt + st * 2^shift1 ≤ n448 / 2^223 < 2^223 < 2^256`!
        have hbez_new : wordsNat big_r1.val * wordsNat st.val +
            wordsNat sr.val * (wordsNat bt.val + wordsNat st.val * 2 ^ shift1.val) = n448 := by
          rw [hbr1, hsh1_val]
          have h1 : wordsNat sr.val * 2 ^ shift1.val * wordsNat st.val ≤ wordsNat br.val * wordsNat st.val :=
            Nat.mul_le_mul_right _ (by rw [← hsh1_val]; exact hsh1_le)
          have h2 : (wordsNat br.val - wordsNat sr.val * 2 ^ shift1.val) * wordsNat st.val +
              wordsNat sr.val * 2 ^ shift1.val * wordsNat st.val = wordsNat br.val * wordsNat st.val := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by rw [← hsh1_val]; exact hsh1_le)]
          linarith
        have hnew_t_lt : wordsNat bt.val + wordsNat st.val * 2 ^ shift1.val < 2 ^ 223 := by
          have hprod : 2 ^ 223 * (wordsNat bt.val + wordsNat st.val * 2 ^ shift1.val) ≤ n448 := by
            calc 2 ^ 223 * (wordsNat bt.val + wordsNat st.val * 2 ^ shift1.val)
                ≤ wordsNat sr.val * (wordsNat bt.val + wordsNat st.val * 2 ^ shift1.val) :=
                  Nat.mul_le_mul_right _ hge
              _ ≤ n448 := by omega
          have hlt446 : n448 < 2 ^ 223 * 2 ^ 223 := by
            have : 2 ^ 223 * 2 ^ 223 = 2 ^ 446 := by rw [← pow_add]
            rw [this]; exact n448_lt_pow446
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hprod hlt446)
        step with shl_4_spec st shift1 hsh1_lt256 (by omega) as ⟨a, ha⟩
        step with add_4_spec bt a (by rw [ha]; omega) as ⟨big_t1, hbt1⟩
        have hcong_new : (wordsNat big_r1.val : Int) ≡
            (if bfk then (wordsNat big_t1.val : Int) else -(wordsNat big_t1.val : Int)) *
              (leNat k.val : Int) [ZMOD (n448 : Int)] := by
          have hbr1_i : (wordsNat big_r1.val : Int) = (wordsNat br.val : Int) - (2 ^ shift1.val : Int) * (wordsNat sr.val : Int) := by
            rw [hbr1, hsh1_val]; rw [Nat.cast_sub (by rw [← hsh1_val]; exact hsh1_le)]; push_cast; ring
          have hbt1_i : (wordsNat big_t1.val : Int) = (wordsNat bt.val : Int) + (2 ^ shift1.val : Int) * (wordsNat st.val : Int) := by
            rw [hbt1, ha]; push_cast; ring
          rw [hbr1_i, hbt1_i]
          have hsub_c := hcong0.sub (hcong1.mul_left (2 ^ shift1.val : Int))
          cases hsfk : sfk <;> simp [hsfk] at hflip <;> simp [hflip, hsfk] at hsub_c ⊢
          · convert hsub_c using 1; ring
          · convert hsub_c using 1; ring
        have hdecr : wordsNat big_r1.val + wordsNat sr.val < wordsNat br.val + wordsNat sr.val := by
          rw [hbr1]; omega
        step with cmp_gt_7_spec sr big_r1 as ⟨b2, hb2⟩
        by_cases hswap : wordsNat big_r1.val < wordsNat sr.val
        · have hb2_t : b2 = true := by rw [hb2, decide_eq_true hswap]
          simp only [hb2_t, ↓reduceIte, WP.spec_ok]
          refine ⟨by omega, hge, by rw [hbt1, ha]; exact Nat.add_pos_right _ (Nat.mul_pos ht1_pos (by positivity)),
            by rw [hbt1, ha]; linarith [hbez_new], by cases sfk <;> simp [hflip], hcong1, hcong_new,
            by rw [Nat.add_comm]; exact hdecr⟩
        · have hb2_f : b2 = false := by rw [hb2, decide_eq_false hswap]
          simp only [hb2_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          refine ⟨by omega, by omega, ht1_pos,
            by rw [hbt1, ha]; exact hbez_new, hflip, hcong_new, hcong1, hdecr⟩
      · have hbge_f : bge = false := by rw [hbge, decide_eq_false hge]
        simp only [hbge_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have ht1_lt : wordsNat st.val < 2 ^ 223 := by
          have hprod : 2 ^ 223 * wordsNat st.val ≤ n448 := by
            calc 2 ^ 223 * wordsNat st.val ≤ wordsNat br.val * wordsNat st.val :=
                  Nat.mul_le_mul_right _ hr0_ge223
              _ ≤ n448 := by omega
          have hlt446 : n448 < 2 ^ 223 * 2 ^ 223 := by
            have : 2 ^ 223 * 2 ^ 223 = 2 ^ 446 := by rw [← pow_add]
            rw [this]; exact n448_lt_pow446
          exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hprod hlt446)
        exact ⟨by omega, ht1_pos, ht1_lt, hcong1⟩
  step with hloop as ⟨small_r1, small_t, small_from_k, hsr1_lt, hst_pos, hst_lt, hcong⟩
  step as ⟨w0, hw0⟩; step as ⟨w1, hw1⟩; step as ⟨w2, hw2⟩; step as ⟨w3, hw3⟩
  have hlo4_eq : wordsNat (Array.make 4#usize [w0, w1, w2, w3]).val = wordsNat small_r1.val := by
    have hsplit : small_r1.val = [w0, w1, w2, w3] ++ small_r1.val.drop 4 := by
      have hlen : small_r1.val.length = 7 := small_r1.property
      have htake4 : small_r1.val.take 4 = [w0, w1, w2, w3] := by
        apply List.ext_getElem (by simp [hlen])
        intro j hj1 hj2
        have hj4 : j < 4 := by simp at hj2; exact hj2
        rw [List.getElem_take]
        interval_cases j <;> simp [hw0, hw1, hw2, hw3]
      rw [← htake4, List.take_append_drop]
    have hsr1_lt256 : wordsNat small_r1.val < 2 ^ 256 := lt_trans hsr1_lt (by norm_num)
    have hsp_w : wordsNat small_r1.val = wordsNat [w0, w1, w2, w3] + 2 ^ 256 * wordsNat (small_r1.val.drop 4) := by
      conv_lhs => rw [hsplit]
      rw [wordsNat_append]; rfl
    rw [hsp_w] at hsr1_lt256
    have hdrop0 : wordsNat (small_r1.val.drop 4) = 0 := by omega
    show wordsNat [w0, w1, w2, w3] = wordsNat small_r1.val
    rw [hsp_w, hdrop0, mul_zero, add_zero]
  rw [hlo4_eq]
  refine ⟨hsr1_lt, hst_pos, hst_lt, ?_⟩
  cases small_from_k <;> simpa using hcong

/-! ## `non_adjacent_form_224` and `recode_signed_comb` -/

/-- Value represented by a 224-digit signed NAF array. -/
def nafSum (naf : Array I8 224#usize) : Int :=
  (List.range 224).foldl (fun acc i => acc + (naf.val[i]!.val : Int) * (2 : Int) ^ i) 0

/-- Helper: extracting the `w`-bit window starting at bit `pos` of a 4-word `U64` array. -/
private theorem extract_window_u64_4 (x : Array U64 4#usize) (pos w : Nat)
    (hpos : pos < 224) (hw1 : 1 ≤ w) (hw8 : w ≤ 8) :
    let u64_idx := pos / 64
    let bit_idx := pos % 64
    let raw :=
      if bit_idx < 64 - w then x.val[u64_idx]!.val / 2 ^ bit_idx
      else if u64_idx = 3 then x.val[u64_idx]!.val / 2 ^ bit_idx
      else x.val[u64_idx]!.val / 2 ^ bit_idx + (x.val[u64_idx + 1]!.val * 2 ^ (64 - bit_idx)) % 2 ^ 64
    raw % 2 ^ w = (wordsNat x.val / 2 ^ pos) % 2 ^ w := by
  dsimp only
  have hexp : wordsNat x.val =
      x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val + 2 ^ 192 * x.val[3]!.val := by
    match h : x.val, x.property with
    | [a0, a1, a2, a3], _ => simp [wordsNat, Nat.ofDigits]; ring
  have hb0 := (x.val[0]!).hBounds; have hb1 := (x.val[1]!).hBounds
  have hb2 := (x.val[2]!).hBounds; have hb3 := (x.val[3]!).hBounds
  simp only [UScalarTy.numBits] at hb0 hb1 hb2 hb3
  rw [hexp]
  set q := pos / 64; set r := pos % 64
  have hpos_eq : pos = 64 * q + r := by omega
  have hq_lt : q < 4 := by omega
  have hr_lt : r < 64 := by omega
  rw [hpos_eq, pow_add, ← Nat.div_div_eq_div_mul]
  -- Reduce by `interval_cases q`!
  interval_cases q
  · -- q = 0
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, show (0 : Nat) ≠ 3 by omega, ↓reduceIte]
    have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val + 2 ^ 192 * x.val[3]!.val) / 2 ^ r =
        x.val[0]!.val / 2 ^ r + 2 ^ (64 - r) * (x.val[1]!.val + 2 ^ 64 * x.val[2]!.val + 2 ^ 128 * x.val[3]!.val) := by
      have h1 : x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val + 2 ^ 192 * x.val[3]!.val =
          x.val[0]!.val + 2 ^ r * (2 ^ (64 - r) * (x.val[1]!.val + 2 ^ 64 * x.val[2]!.val + 2 ^ 128 * x.val[3]!.val)) := by
        have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by norm_num
        have h192 : (2 ^ 192 : Nat) = 2 ^ 64 * 2 ^ 128 := by norm_num
        rw [h192, h128, hpow]; ring
      rw [h1, Nat.add_mul_div_left _ _ (by positivity)]
    rw [hdiv]
    split_ifs with hlt
    · have hdvd : 2 ^ w ∣ 2 ^ (64 - r) := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
    · have hpow_w : 2 ^ 64 = 2 ^ w * 2 ^ (64 - w) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hdvd1 : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      have hmod1 : ((x.val[1]!.val * 2 ^ (64 - r)) % 2 ^ 64) % 2 ^ w =
          (x.val[1]!.val * 2 ^ (64 - r)) % 2 ^ w := Nat.mod_mod_of_dvd _ hdvd1
      rw [Nat.add_mod, hmod1, ← Nat.add_mod]
      have hdvd2 : 2 ^ w ∣ 2 ^ (64 - r) * 2 ^ 64 := dvd_trans hdvd1 (dvd_mul_left _ _)
      obtain ⟨c, hc⟩ := hdvd2
      have hrew : x.val[0]!.val / 2 ^ r + 2 ^ (64 - r) * (x.val[1]!.val + 2 ^ 64 * x.val[2]!.val + 2 ^ 128 * x.val[3]!.val) =
          (x.val[0]!.val / 2 ^ r + x.val[1]!.val * 2 ^ (64 - r)) +
          2 ^ w * (c * (x.val[2]!.val + 2 ^ 64 * x.val[3]!.val)) := by
        have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by norm_num
        rw [h128]
        have hmul_c : 2 ^ (64 - r) * (2 ^ 64 * x.val[2]!.val + 2 ^ 64 * 2 ^ 64 * x.val[3]!.val) =
            2 ^ w * (c * (x.val[2]!.val + 2 ^ 64 * x.val[3]!.val)) := by
          calc 2 ^ (64 - r) * (2 ^ 64 * x.val[2]!.val + 2 ^ 64 * 2 ^ 64 * x.val[3]!.val)
              = (2 ^ (64 - r) * 2 ^ 64) * (x.val[2]!.val + 2 ^ 64 * x.val[3]!.val) := by ring
            _ = (2 ^ w * c) * (x.val[2]!.val + 2 ^ 64 * x.val[3]!.val) := by rw [hc]
            _ = _ := by ring
        linarith
      rw [hrew, Nat.add_mul_mod_self_left]
  · -- q = 1
    simp only [mul_one, show (1 : Nat) ≠ 3 by omega, ↓reduceIte]
    have hdiv64 : (x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val + 2 ^ 192 * x.val[3]!.val) / 2 ^ 64 =
        x.val[1]!.val + 2 ^ 64 * x.val[2]!.val + 2 ^ 128 * x.val[3]!.val := by
      have : x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val + 2 ^ 192 * x.val[3]!.val =
          x.val[0]!.val + 2 ^ 64 * (x.val[1]!.val + 2 ^ 64 * x.val[2]!.val + 2 ^ 128 * x.val[3]!.val) := by
        have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by norm_num
        have h192 : (2 ^ 192 : Nat) = 2 ^ 64 * 2 ^ 128 := by norm_num
        rw [h192, h128]; ring
      rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hb0, zero_add]
    rw [hdiv64]
    have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (x.val[1]!.val + 2 ^ 64 * x.val[2]!.val + 2 ^ 128 * x.val[3]!.val) / 2 ^ r =
        x.val[1]!.val / 2 ^ r + 2 ^ (64 - r) * (x.val[2]!.val + 2 ^ 64 * x.val[3]!.val) := by
      have h1 : x.val[1]!.val + 2 ^ 64 * x.val[2]!.val + 2 ^ 128 * x.val[3]!.val =
          x.val[1]!.val + 2 ^ r * (2 ^ (64 - r) * (x.val[2]!.val + 2 ^ 64 * x.val[3]!.val)) := by
        have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by norm_num
        rw [h128, hpow]; ring
      rw [h1, Nat.add_mul_div_left _ _ (by positivity)]
    rw [hdiv]
    split_ifs with hlt
    · obtain ⟨c, hc⟩ : 2 ^ w ∣ 2 ^ (64 - r) := Nat.pow_dvd_pow 2 (by omega)
      rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
    · have hdvd1 : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd1, ← Nat.add_mod]
      obtain ⟨c, hc⟩ : 2 ^ w ∣ 2 ^ (64 - r) * 2 ^ 64 := dvd_trans hdvd1 (dvd_mul_left _ _)
      have hrew : x.val[1]!.val / 2 ^ r + 2 ^ (64 - r) * (x.val[2]!.val + 2 ^ 64 * x.val[3]!.val) =
          (x.val[1]!.val / 2 ^ r + x.val[2]!.val * 2 ^ (64 - r)) + 2 ^ w * (c * x.val[3]!.val) := by
        have hmul_c : 2 ^ (64 - r) * (2 ^ 64 * x.val[3]!.val) = 2 ^ w * (c * x.val[3]!.val) := by
          rw [← mul_assoc, hc, mul_assoc]
        linarith
      rw [hrew, Nat.add_mul_mod_self_left]
  · -- q = 2
    simp only [show (2 : Nat) ≠ 3 by omega, ↓reduceIte]
    have hdiv128 : (x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val + 2 ^ 192 * x.val[3]!.val) / 2 ^ 128 =
        x.val[2]!.val + 2 ^ 64 * x.val[3]!.val := by
      have hlo : x.val[0]!.val + 2 ^ 64 * x.val[1]!.val < 2 ^ 128 := by omega
      have h1 : x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val + 2 ^ 192 * x.val[3]!.val =
          (x.val[0]!.val + 2 ^ 64 * x.val[1]!.val) + 2 ^ 128 * (x.val[2]!.val + 2 ^ 64 * x.val[3]!.val) := by
        have h192 : (2 ^ 192 : Nat) = 2 ^ 128 * 2 ^ 64 := by norm_num
        rw [h192]; ring
      rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
    rw [hdiv128]
    have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (x.val[2]!.val + 2 ^ 64 * x.val[3]!.val) / 2 ^ r =
        x.val[2]!.val / 2 ^ r + 2 ^ (64 - r) * x.val[3]!.val := by
      have h1 : x.val[2]!.val + 2 ^ 64 * x.val[3]!.val =
          x.val[2]!.val + 2 ^ r * (2 ^ (64 - r) * x.val[3]!.val) := by rw [hpow]; ring
      rw [h1, Nat.add_mul_div_left _ _ (by positivity)]
    rw [hdiv]
    split_ifs with hlt
    · obtain ⟨c, hc⟩ : 2 ^ w ∣ 2 ^ (64 - r) := Nat.pow_dvd_pow 2 (by omega)
      rw [hc, mul_assoc, Nat.add_mul_mod_self_left]
    · have hdvd1 : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd1, ← Nat.add_mod, mul_comm (x.val[3]!.val)]
  · -- q = 3
    simp only [↓reduceIte]
    have hdiv192 : (x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val + 2 ^ 192 * x.val[3]!.val) / 2 ^ 192 =
        x.val[3]!.val := by
      have hlo : x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val < 2 ^ 192 := by omega
      have h1 : x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val + 2 ^ 192 * x.val[3]!.val =
          (x.val[0]!.val + 2 ^ 64 * x.val[1]!.val + 2 ^ 128 * x.val[2]!.val) + 2 ^ 192 * x.val[3]!.val := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
    rw [hdiv192]
    split_ifs <;> rfl

/-- Helper: folding `nafSum` up to index `k`. -/
def nafPrefix (naf : Array I8 224#usize) (k : Nat) : Int :=
  (List.range k).foldl (fun acc i => acc + (naf.val[i]!.val : Int) * (2 : Int) ^ i) 0

private theorem nafPrefix_succ (naf : Array I8 224#usize) (k : Nat) :
    nafPrefix naf (k + 1) = nafPrefix naf k + (naf.val[k]!.val : Int) * (2 : Int) ^ k := by
  unfold nafPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem nafPrefix_eq_of_eq (a b : Array I8 224#usize) (k : Nat)
    (heq : ∀ j < k, a.val[j]! = b.val[j]!) : nafPrefix a k = nafPrefix b k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [nafPrefix_succ, nafPrefix_succ, ih (fun j hj => heq j (by omega)), heq m (by omega)]

/-- Direct Aeneas proof of `non_adjacent_form_224` for `2 ≤ w ≤ 8` and `x < 2^223`. -/
@[step]
theorem non_adjacent_form_224_spec (x : Array U64 4#usize) (w : Usize)
    (hw2 : 2 ≤ w.val) (hw8 : w.val ≤ 8) (hx : wordsNat x.val < 2 ^ 223) :
    non_adjacent_form_224 x w ⦃ naf =>
      nafSum naf = (wordsNat x.val : Int) ∧
      ∀ i < 224, naf.val[i]!.val = 0 ∨
        (naf.val[i]!.val % 2 ≠ 0 ∧ -(2 ^ (w.val - 1) : Int) < naf.val[i]!.val ∧
          naf.val[i]!.val < (2 ^ (w.val - 1) : Int)) ⦄ := by
  unfold non_adjacent_form_224
  step as ⟨width, hwidth⟩
  have hsz64 : U64.size = 2 ^ 64 := by scalar_tac
  have hwidth_v : width.val = 2 ^ w.val := by
    rw [hwidth, Nat.shiftLeft_eq, hsz64, one_mul, Nat.mod_eq_of_lt (by
      have : 2 ^ w.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hw8; omega)]
  step as ⟨wmask, hwmask⟩; · rw [hwidth_v, show (1#u64).val = 1 by rfl]; have : 1 ≤ 2 ^ w.val := Nat.one_le_pow _ _ (by norm_num); omega
  have hwmask_v : wmask.val = 2 ^ w.val - 1 := by rw [hwmask, hwidth_v]
  unfold non_adjacent_form_224_loop
  apply loop.spec_decr_nat
    (measure := fun (_, pos, _) => 224 - pos.val)
    (inv := fun (naf, pos, carry) =>
      pos.val ≤ 224 + w.val ∧ carry.val ≤ 1 ∧
      (224 ≤ pos.val → carry.val = 0) ∧
      (∀ i, pos.val ≤ i → i < 224 → naf.val[i]!.val = 0) ∧
      (∀ i < min pos.val 224, naf.val[i]!.val = 0 ∨
        (naf.val[i]!.val % 2 ≠ 0 ∧ -(2 ^ (w.val - 1) : Int) < naf.val[i]!.val ∧
          naf.val[i]!.val < (2 ^ (w.val - 1) : Int))) ∧
      nafPrefix naf (min pos.val 224) + (2 : Int) ^ pos.val * ((wordsNat x.val / 2 ^ pos.val + carry.val : Nat) : Int) =
        (wordsNat x.val : Int))
  rotate_left 1
  · refine ⟨by scalar_tac, by norm_num, fun h => by scalar_tac,
      fun i _ hi => by
        rw [show (Array.repeat 224#usize 0#i8).val = List.replicate 224 0#i8 by rfl,
            getElem!_pos _ i (by simp; omega), List.getElem_replicate]; rfl,
      fun i hi => by scalar_tac, ?_⟩
    simp [nafPrefix]
  · rintro ⟨naf, pos, carry⟩ ⟨hpos_le, hcarry_le, hcarry_end, hhi_z, hlo_dig, hinv⟩
    dsimp only at hpos_le hcarry_le hcarry_end hhi_z hlo_dig hinv ⊢
    unfold non_adjacent_form_224_loop.body
    by_cases hlt : pos < 224#usize
    · simp only [hlt, ↓reduceIte]
      have hpos_lt : pos.val < 224 := by scalar_tac
      rw [Nat.min_eq_left (by omega)] at hlo_dig hinv
      step as ⟨u64_idx, hu64⟩
      step as ⟨bit_idx, hbit⟩
      step as ⟨i64w, hi64w⟩
      have hu64_v : u64_idx.val = pos.val / 64 := hu64
      have hbit_v : bit_idx.val = pos.val % 64 := hbit
      have hi64w_v : i64w.val = 64 - w.val := hi64w
      have hbuf_spec :
          (if bit_idx < i64w then do let i1 ← Array.index_usize x u64_idx; i1 >>> bit_idx
           else if u64_idx = 3#usize then do let i1 ← Array.index_usize x u64_idx; i1 >>> bit_idx
           else do
             let i1 ← Array.index_usize x u64_idx
             let i2 ← i1 >>> bit_idx
             let i3 ← u64_idx + 1#usize
             let i4 ← Array.index_usize x i3
             let i5 ← 64#usize - bit_idx
             let i6 ← i4 <<< i5
             ok (i2 ||| i6))
          ⦃ bit_buf => bit_buf.val % 2 ^ w.val = (wordsNat x.val / 2 ^ pos.val) % 2 ^ w.val ⦄ := by
        have hwin := extract_window_u64_4 x pos.val w.val hpos_lt (by omega) hw8
        dsimp only at hwin
        by_cases h1 : bit_idx < i64w
        · have h1' : pos.val % 64 < 64 - w.val := by scalar_tac
          simp only [h1, ↓reduceIte]; simp only [h1', ↓reduceIte] at hwin
          step as ⟨xi, hxi⟩
          step as ⟨bb, hbb⟩
          rw [hbb, Nat.shiftRight_eq_div_pow, hbit_v, hxi,
              ← getElem!_pos x.val u64_idx.val (by rw [x.property]; scalar_tac), hu64_v]
          exact hwin
        · have h1' : ¬ (pos.val % 64 < 64 - w.val) := by scalar_tac
          simp only [h1, ↓reduceIte]; simp only [h1', ↓reduceIte] at hwin
          by_cases h3 : u64_idx = 3#usize
          · have h3' : pos.val / 64 = 3 := by rw [← hu64_v, h3]; rfl
            simp only [h3, ↓reduceIte]; simp only [h3', ↓reduceIte] at hwin
            step as ⟨xi, hxi⟩
            step as ⟨bb, hbb⟩
            rw [hbb, Nat.shiftRight_eq_div_pow, hbit_v, hxi,
                ← getElem!_pos x.val 3 (by rw [x.property]; scalar_tac)]
            exact hwin
          · have h3' : pos.val / 64 ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq (by rw [hu64_v]; exact h))
            simp only [h3, ↓reduceIte]; simp only [h3', ↓reduceIte] at hwin
            step as ⟨xi, hxi⟩
            step as ⟨i2, hi2⟩
            step as ⟨i3, hi3⟩
            step as ⟨xi1, hxi1⟩
            step as ⟨i5, hi5⟩
            step as ⟨i6, hi6⟩
            have hi2_v : i2.val = x.val[pos.val / 64]!.val / 2 ^ (pos.val % 64) := by
              rw [hi2, Nat.shiftRight_eq_div_pow, hbit_v, hxi,
                  ← getElem!_pos x.val u64_idx.val (by rw [x.property]; scalar_tac), hu64_v]
            have hi6_v : i6.val = (x.val[pos.val / 64 + 1]!.val * 2 ^ (64 - pos.val % 64)) % 2 ^ 64 := by
              rw [hi6, Nat.shiftLeft_eq, hsz64, hi5, hbit_v, hxi1,
                  ← getElem!_pos x.val i3.val (by rw [x.property]; scalar_tac), hi3, hu64_v]
            have hor : (i2 ||| i6).val = i2.val + i6.val := by
              have h1o : (i2 ||| i6).val = i2.val ||| i6.val := by simp
              rw [h1o]
              have hi2_lt : i2.val < 2 ^ (64 - pos.val % 64) := by
                rw [hi2_v]
                have hxb := (x.val[pos.val / 64]!).hBounds; simp only [UScalarTy.numBits] at hxb
                have hpow : 2 ^ 64 = 2 ^ (pos.val % 64) * 2 ^ (64 - pos.val % 64) := by
                  rw [← pow_add, Nat.add_sub_cancel' (by omega)]
                rw [hpow] at hxb; exact Nat.div_lt_of_lt_mul (by linarith)
              have hi6_div : i6.val = (i6.val / 2 ^ (64 - pos.val % 64)) * 2 ^ (64 - pos.val % 64) := by
                rw [hi6_v]
                have hpow : 2 ^ 64 = 2 ^ (pos.val % 64) * 2 ^ (64 - pos.val % 64) := by
                  rw [← pow_add, Nat.add_sub_cancel' (by omega)]
                have hdvd : 2 ^ (64 - pos.val % 64) ∣ (x.val[pos.val / 64 + 1]!.val * 2 ^ (64 - pos.val % 64)) % 2 ^ 64 := by
                  rw [hpow, Nat.mul_mod_mul_right]; exact dvd_mul_left _ _
                exact (Nat.div_mul_cancel hdvd).symm
              rw [hi6_div, Nat.lor_comm, ← Nat.shiftLeft_eq,
                  ← Nat.shiftLeft_add_eq_or_of_lt hi2_lt, Nat.shiftLeft_eq]; ring
            rw [hor, hi2_v, hi6_v]; exact hwin
      step with hbuf_spec as ⟨bit_buf, hbuf⟩
      simp only [lift, bind_ok]
      have hmask_v : (bit_buf &&& wmask).val = (wordsNat x.val / 2 ^ pos.val) % 2 ^ w.val := by
        rw [UScalar.val_and, hwmask_v, Nat.and_two_pow_sub_one_eq_mod, hbuf]
      have hmask_lt : (bit_buf &&& wmask).val < 2 ^ w.val := by rw [hmask_v]; exact Nat.mod_lt _ (by positivity)
      have h2w_le : 2 ^ w.val ≤ 256 := Nat.pow_le_pow_right (by norm_num) hw8
      step as ⟨win, hwin⟩
      have hwin_eq : win.val = carry.val + (wordsNat x.val / 2 ^ pos.val) % 2 ^ w.val := by
        rw [hwin, hmask_v]
      have hwin_bit0 : (win &&& 1#u64).val = win.val % 2 := by
        rw [UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      by_cases heven : (win &&& 1#u64) = 0#u64
      · simp only [heven, ↓reduceIte]
        have hwin_even : win.val % 2 = 0 := by rw [← hwin_bit0, heven]; rfl
        step as ⟨pos1, hpos1⟩
        have hcarry_rem : wordsNat x.val / 2 ^ pos.val + carry.val =
            2 * (wordsNat x.val / 2 ^ (pos.val + 1) + carry.val) := by
          have hdiv2 : wordsNat x.val / 2 ^ (pos.val + 1) = (wordsNat x.val / 2 ^ pos.val) / 2 := by
            rw [pow_succ, ← Nat.div_div_eq_div_mul]
          have h2dvd : 2 ∣ 2 ^ w.val := by
            rw [show w.val = (w.val - 1) + 1 by omega, pow_succ]; exact dvd_mul_left _ _
          have hmod2 : ((wordsNat x.val / 2 ^ pos.val) % 2 ^ w.val) % 2 = (wordsNat x.val / 2 ^ pos.val) % 2 :=
            Nat.mod_mod_of_dvd _ h2dvd
          have : (carry.val + wordsNat x.val / 2 ^ pos.val) % 2 = 0 := by omega
          rw [hdiv2]; omega
        refine ⟨by omega, hcarry_le, ?_, fun i hi1 hi2 => hhi_z i (by omega) hi2, ?_, ?_, by omega⟩
        · intro h224
          have hp223 : pos.val = 223 := by omega
          have hxdiv0 : wordsNat x.val / 2 ^ pos.val = 0 := by
            rw [hp223]; exact Nat.div_eq_of_lt hx
          rw [hxdiv0, Nat.zero_mod, add_zero] at hwin_eq
          omega
        · intro i hi
          rw [hpos1, Nat.min_eq_left (by omega)] at hi
          by_cases hip : i = pos.val
          · subst hip; exact Or.inl (hhi_z pos.val (le_refl _) hpos_lt)
          · exact hlo_dig i (by omega)
        · rw [hpos1, Nat.min_eq_left (by omega), nafPrefix_succ, hhi_z pos.val (le_refl _) hpos_lt,
              zero_mul, add_zero, pow_succ]
          rw [hcarry_rem] at hinv
          push_cast at hinv ⊢; linarith
      · simp only [heven, ↓reduceIte]
        have hwin_odd : win.val % 2 = 1 := by
          have hne : (win &&& 1#u64).val ≠ 0 := fun h => heven (UScalar.eq_of_val_eq h)
          rw [hwin_bit0] at hne; omega
        step as ⟨half_w, hhalf_w⟩
        have hhalf_v : half_w.val = 2 ^ (w.val - 1) := by
          have h2w : 2 ^ w.val = 2 ^ (w.val - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [hhalf_w, hwidth_v, h2w]; omega
        have hbranch :
            (if win < half_w then do
              let a ← Array.update naf pos (UScalar.hcast .I8 win)
              ok (a, 0#u64)
             else do
              let i6 ← UScalar.hcast .I64 win - UScalar.hcast .I64 width
              let a ← Array.update naf pos (IScalar.cast .I8 i6)
              ok (a, 1#u64))
            ⦃ p => p.2.val ≤ 1 ∧
              (∀ j < 224, j ≠ pos.val → p.1.val[j]! = naf.val[j]!) ∧
              p.1.val[pos.val]!.val % 2 ≠ 0 ∧
              -(2 ^ (w.val - 1) : Int) < p.1.val[pos.val]!.val ∧
              p.1.val[pos.val]!.val < (2 ^ (w.val - 1) : Int) ∧
              p.1.val[pos.val]!.val + (2 ^ w.val : Int) * (p.2.val : Int) = (win.val : Int) ∧
              (win.val < 2 ^ (w.val - 1) → p.2.val = 0) ⦄ := by
          have hhalf_le128 : 2 ^ (w.val - 1) ≤ 128 := by
            calc 2 ^ (w.val - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 128 := by norm_num
          have h2w_eq : 2 ^ w.val = 2 * 2 ^ (w.val - 1) := by
            conv_lhs => rw [show w.val = (w.val - 1) + 1 by omega]
            rw [pow_succ, mul_comm]
          by_cases hsmall : win < half_w
          · simp only [hsmall, ↓reduceIte]
            have hwin_lt : win.val < 2 ^ (w.val - 1) := by rw [← hhalf_v]; exact hsmall
            step as ⟨naf1, hnaf1⟩
            set d : I8 := UScalar.hcast .I8 win
            have hd_val : d.val = (win.val : Int) := by
              show (BitVec.ofNat 8 win.val).toInt = (win.val : Int)
              rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
            refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
            · intro j hj hne
              rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [naf.property]; exact hj),
                  List.getElem_set_ne (Ne.symm hne), ← getElem!_pos naf.val j (by rw [naf.property]; exact hj)]
            · rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ pos.val (by simp [naf.property]; exact hpos_lt),
                  List.getElem_set_self, hd_val]; omega
            · rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ pos.val (by simp [naf.property]; exact hpos_lt),
                  List.getElem_set_self, hd_val]
              have : (0 : Int) < (2 ^ (w.val - 1) : Int) := by positivity
              linarith
            · rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ pos.val (by simp [naf.property]; exact hpos_lt),
                  List.getElem_set_self, hd_val]; exact_mod_cast hwin_lt
            · rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ pos.val (by simp [naf.property]; exact hpos_lt),
                  List.getElem_set_self, hd_val]; simp
          · simp only [hsmall, ↓reduceIte]
            have hwin_ge : 2 ^ (w.val - 1) ≤ win.val := by rw [← hhalf_v]; exact Nat.le_of_not_lt hsmall
            have hwin_lt_w : win.val < 2 ^ w.val := by omega
            have hi4_v : (UScalar.hcast .I64 win).val = (win.val : Int) := by
              show win.bv.toInt = (win.val : Int)
              rw [BitVec.toInt_eq_toNat_cond, U64.bv_toNat, ite_eq_left (by omega)]
            have hi5_v : (UScalar.hcast .I64 width).val = (2 ^ w.val : Int) := by
              show width.bv.toInt = (2 ^ w.val : Int)
              rw [BitVec.toInt_eq_toNat_cond, U64.bv_toNat, hwidth_v, ite_eq_left (by omega)]
              push_cast; rfl
            step as ⟨i6, hi6⟩
            step as ⟨naf1, hnaf1⟩
            have hi6_v : i6.val = (win.val : Int) - (2 ^ w.val : Int) := by rw [hi6, hi4_v, hi5_v]
            have hle128_i : (2 ^ (w.val - 1) : Int) ≤ 128 := by exact_mod_cast hhalf_le128
            have h2w_i : (2 ^ w.val : Int) = 2 * (2 ^ (w.val - 1) : Int) := by exact_mod_cast h2w_eq
            have hwin_ge_i : (2 ^ (w.val - 1) : Int) ≤ (win.val : Int) := by exact_mod_cast hwin_ge
            have hwin_lt_i : (win.val : Int) < (2 ^ w.val : Int) := by exact_mod_cast hwin_lt_w
            set d : I8 := IScalar.cast .I8 i6
            have hd_val : d.val = (win.val : Int) - (2 ^ w.val : Int) := by
              have hlo_i6 : -128 ≤ i6.val := by rw [hi6_v]; omega
              have hhi_i6 : i6.val < 128 := by rw [hi6_v]; omega
              rw [IScalar.cast_val_eq, hi6_v]
              show Int.bmod ((win.val : Int) - (2 ^ w.val : Int)) (2 ^ 8) = _
              rw [Int.bmod_eq_of_le (by omega) (by omega)]
            refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, fun hlt' => by omega⟩
            · intro j hj hne
              rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ j (by simp [naf.property]; exact hj),
                  List.getElem_set_ne (Ne.symm hne), ← getElem!_pos naf.val j (by rw [naf.property]; exact hj)]
            · rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ pos.val (by simp [naf.property]; exact hpos_lt),
                  List.getElem_set_self, hd_val]
              have h2dvd : (2 : Int) ∣ (2 ^ w.val : Int) := ⟨_, h2w_i⟩
              omega
            · rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ pos.val (by simp [naf.property]; exact hpos_lt),
                  List.getElem_set_self, hd_val]
              have hstrict : 2 ^ (w.val - 1) < win.val := by
                have hev : (2 ^ (w.val - 1)) % 2 = 0 := by
                  rw [show w.val - 1 = (w.val - 2) + 1 by omega, pow_succ]; omega
                omega
              have hstrict_i : (2 ^ (w.val - 1) : Int) < (win.val : Int) := by exact_mod_cast hstrict
              omega
            · rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ pos.val (by simp [naf.property]; exact hpos_lt),
                  List.getElem_set_self, hd_val]
              omega
            · rw [hnaf1, Std.Array.set_val_eq, getElem!_pos _ pos.val (by simp [naf.property]; exact hpos_lt),
                  List.getElem_set_self, hd_val]
              simp
        step with hbranch as ⟨naf1, carry1, hc1_le, hnaf1_ne, hd_odd, hd_lo, hd_hi, hd_eq, hc1_zero⟩
        step as ⟨pos1, hpos1⟩
        refine ⟨by omega, hc1_le, ?_, ?_, ?_, ?_, by omega⟩
        · intro h224
          apply hc1_zero
          have hxdiv_lt : wordsNat x.val / 2 ^ pos.val < 2 ^ (w.val - 1) := by
            have hle_exp : 223 ≤ pos.val + (w.val - 1) := by omega
            have hpow_le : 2 ^ 223 ≤ 2 ^ pos.val * 2 ^ (w.val - 1) := by
              rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hle_exp
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx hpow_le)
          have hmod_le : (wordsNat x.val / 2 ^ pos.val) % 2 ^ w.val ≤ wordsNat x.val / 2 ^ pos.val :=
            Nat.mod_le _ _
          have hev_half : (2 ^ (w.val - 1)) % 2 = 0 := by
            rw [show w.val - 1 = (w.val - 2) + 1 by omega, pow_succ]; omega
          omega
        · intro i hi1 hi2
          rw [hnaf1_ne i hi2 (by omega)]; exact hhi_z i (by omega) hi2
        · intro i hi
          by_cases hip : i < pos.val
          · rw [hnaf1_ne i (by omega) (by omega)]; exact hlo_dig i hip
          · by_cases hieq : i = pos.val
            · subst hieq; exact Or.inr ⟨hd_odd, hd_lo, hd_hi⟩
            · rw [hnaf1_ne i (by omega) (by omega)]; exact Or.inl (hhi_z i (by omega) (by omega))
        · -- `nafPrefix naf1 (min (pos + w) 224) = nafPrefix naf pos + d * 2^pos`
          have hpre_eq : nafPrefix naf1 (min pos1.val 224) =
              nafPrefix naf pos.val + (naf1.val[pos.val]!.val : Int) * (2 : Int) ^ pos.val := by
            have hstep_p : nafPrefix naf1 (pos.val + 1) =
                nafPrefix naf pos.val + (naf1.val[pos.val]!.val : Int) * (2 : Int) ^ pos.val := by
              rw [nafPrefix_succ, nafPrefix_eq_of_eq naf1 naf pos.val (fun j hj => hnaf1_ne j (by omega) (by omega))]
            suffices ∀ m, pos.val + 1 ≤ m → m ≤ min pos1.val 224 → nafPrefix naf1 m = nafPrefix naf1 (pos.val + 1) by
              rw [this (min pos1.val 224) (by omega) (le_refl _), hstep_p]
            intro m hm1 hm2
            induction m with
            | zero => omega
            | succ k ih =>
              by_cases hkeq : k = pos.val
              · subst hkeq; rfl
              · rw [nafPrefix_succ, ih (by omega) (by omega),
                    hnaf1_ne k (by omega) (by omega), hhi_z k (by omega) (by omega), zero_mul, add_zero]
          rw [hpre_eq, hpos1, pow_add]
          have hdiv_w : wordsNat x.val / 2 ^ (pos.val + w.val) = (wordsNat x.val / 2 ^ pos.val) / 2 ^ w.val := by
            rw [pow_add, ← Nat.div_div_eq_div_mul]
          have hdm := Nat.div_add_mod (wordsNat x.val / 2 ^ pos.val) (2 ^ w.val)
          rw [hdiv_w]
          have hstep_z : (naf1.val[pos.val]!.val : Int) +
              (2 ^ w.val : Int) * (((wordsNat x.val / 2 ^ pos.val) / 2 ^ w.val + carry1.val : Nat) : Int) =
              ((wordsNat x.val / 2 ^ pos.val + carry.val : Nat) : Int) := by
            push_cast; linarith [hd_eq, hwin_eq]
          linear_combination hinv + (2 : Int) ^ pos.val * hstep_z
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hpos224 : 224 ≤ pos.val := by scalar_tac
      rw [Nat.min_eq_right hpos224] at hlo_dig hinv
      have hcarry0 : carry.val = 0 := hcarry_end hpos224
      have hxdiv0 : wordsNat x.val / 2 ^ pos.val = 0 := by
        apply Nat.div_eq_of_lt
        exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hxdiv0, hcarry0] at hinv
      simp only [add_zero, Nat.cast_zero, mul_zero] at hinv
      exact ⟨hinv, hlo_dig⟩

/-- Value represented by the 90 signed comb `(idxs, negs)` entries. -/
def combSum (idxs negs : Array U8 90#usize) : Int :=
  (List.range 10).foldl (fun acc col =>
    acc + (2 : Int) ^ col *
      (List.range 9).foldl (fun acc2 c =>
        let slot := col * 9 + c
        let idx := idxs.val[slot]!.val
        let neg := negs.val[slot]!.val
        let mag : Int := (2 : Int) ^ (10 * c) *
          ((2 : Int) ^ 360 +
            (if idx % 2 = 1 then 1 else -1) +
            (if (idx / 2) % 2 = 1 then 1 else -1) * (2 : Int) ^ 90 +
            (if (idx / 4) % 2 = 1 then 1 else -1) * (2 : Int) ^ 180 +
            (if (idx / 8) % 2 = 1 then 1 else -1) * (2 : Int) ^ 270)
        acc2 + (if neg = 1 then -mag else mag)) 0) 0

/-- Bit `p` of an odd `< 2^450` integer (with sentinel bit `450` equal to `1`). -/
private def combBit (k p : Nat) : Nat :=
  if p = 450 then 1 else (k / 2 ^ p) % 2

/-- Signed bit `2 * combBit k (p + 1) - 1 ∈ {-1, +1}` for `p < 450`. -/
private def combSign (k p : Nat) : Int :=
  2 * (combBit k (p + 1) : Int) - 1

private theorem foldl_range_eq_finset_sum (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih]

/-- Hamburg (2012) signed-comb telescoping identity: for any odd `k < 2^450`,
    `∑_{p=0}^{449} (2 * combBit k (p + 1) - 1) * 2^p = k`. -/
private theorem comb_telescoping (k : Nat) (hk_odd : k % 2 = 1) (hk_lt : k < 2 ^ 450) :
    ∑ p ∈ Finset.range 450, combSign k p * (2 : Int) ^ p = (k : Int) := by
  have hgen : ∀ n ≤ 450,
      ∑ p ∈ Finset.range n, combSign k p * (2 : Int) ^ p =
        (2 : Int) ^ n * (combBit k n : Int) + ((k % 2 ^ n : Nat) : Int) - (2 : Int) ^ n := by
    intro n hn
    induction n with
    | zero =>
      simp [combBit, hk_odd]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hbm : combBit k m = (k / 2 ^ m) % 2 := by unfold combBit; simp [show m ≠ 450 by omega]
      have hmod_step : k % 2 ^ (m + 1) = k % 2 ^ m + 2 ^ m * ((k / 2 ^ m) % 2) := by
        rw [pow_succ]
        have h1 := Nat.div_add_mod (k % (2 ^ m * 2)) (2 ^ m)
        rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at h1
        linarith
      have hmod_z : ((k % 2 ^ (m + 1) : Nat) : Int) =
          ((k % 2 ^ m : Nat) : Int) + (2 : Int) ^ m * (combBit k m : Int) := by
        rw [hmod_step, hbm]; push_cast; ring
      unfold combSign
      rw [pow_succ, hmod_z]
      ring
  have h450 := hgen 450 (le_refl _)
  rw [h450, show combBit k 450 = 1 by rfl, Nat.mod_eq_of_lt hk_lt]
  push_cast; ring

/-- Extracting bit `p` (`p < 512`) from an 8-word array `s8`. -/
private theorem wordsNat8_bit (s8 : Array U64 8#usize) (p : Nat) (hp : p < 512) :
    (s8.val[p / 64]!.val / 2 ^ (p % 64)) % 2 = (wordsNat s8.val / 2 ^ p) % 2 := by
  have hlen : s8.val.length = 8 := s8.property
  have hwi : p / 64 < 8 := by omega
  have hbi : p % 64 < 64 := Nat.mod_lt _ (by norm_num)
  have hsplit : wordsNat s8.val =
      wordsNat (s8.val.take (p / 64)) +
        2 ^ (64 * (p / 64)) * (s8.val[p / 64]!.val + 2 ^ 64 * wordsNat (s8.val.drop (p / 64 + 1))) := by
    have hs : s8.val = s8.val.take (p / 64) ++ (s8.val[p / 64]! :: s8.val.drop (p / 64 + 1)) := by
      have h1 := List.take_append_drop (p / 64) s8.val
      have h2 : s8.val.drop (p / 64) = s8.val[p / 64]! :: s8.val.drop (p / 64 + 1) := by
        rw [getElem!_pos s8.val (p / 64) (by omega)]
        exact List.drop_eq_getElem_cons (by omega)
      rw [← h2]; exact h1.symm
    conv_lhs => rw [hs]
    rw [wordsNat_append, wordsNat_cons, show (s8.val.take (p / 64)).length = p / 64 by simp [hlen]; omega]
  have hlo_lt : wordsNat (s8.val.take (p / 64)) < 2 ^ (64 * (p / 64)) := by
    simpa [show (s8.val.take (p / 64)).length = p / 64 by simp [hlen]; omega] using
      wordsNat_lt (s8.val.take (p / 64))
  have hdiv1 : wordsNat s8.val / 2 ^ (64 * (p / 64)) =
      s8.val[p / 64]!.val + 2 ^ 64 * wordsNat (s8.val.drop (p / 64 + 1)) := by
    rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
  have hp_eq : p = 64 * (p / 64) + p % 64 := (Nat.div_add_mod p 64).symm
  have hdiv2 : wordsNat s8.val / 2 ^ p =
      (s8.val[p / 64]!.val + 2 ^ 64 * wordsNat (s8.val.drop (p / 64 + 1))) / 2 ^ (p % 64) := by
    conv_lhs => rw [hp_eq, pow_add, ← Nat.div_div_eq_div_mul, hdiv1]
  have hpow64 : 2 ^ 64 = 2 ^ (p % 64) * 2 ^ (64 - p % 64) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have h2dvd : 2 ∣ 2 ^ (64 - p % 64) := by
    rw [show 64 - p % 64 = (63 - p % 64) + 1 by omega, pow_succ]; exact dvd_mul_left _ _
  rw [hdiv2, hpow64, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
  obtain ⟨q, hq⟩ := h2dvd
  rw [hq, mul_assoc, Nat.add_mul_mod_self_left]

/-- Helper spec for the bit-extraction closure inside `recode_signed_comb`. -/
private theorem recode_comb_bit_spec (s8 : Array U64 8#usize) (p : Usize) (hp : p.val < 512) :
    low.generic.curve448.recode_signed_comb.closure.Insts.CoreOpsFunctionFnTupleUsizeU8.call s8 p
      ⦃ b => b.val = (wordsNat s8.val / 2 ^ p.val) % 2 ⦄ := by
  unfold low.generic.curve448.recode_signed_comb.closure.Insts.CoreOpsFunctionFnTupleUsizeU8.call
  step as ⟨wi, hwi⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hwi_v : wi.val = p.val / 64 := by rw [hwi, Nat.shiftRight_eq_div_pow]
  simp only [lift, bind_ok]
  have hbi_v : (p &&& 63#usize).val = p.val % 64 := by
    rw [UScalar.val_and, show (63#usize).val = 2 ^ 6 - 1 by scalar_tac, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨w, hw⟩
  step as ⟨i1, hi1⟩
  have hi2_v : (i1 &&& 1#u64).val = (s8.val[p.val / 64]!.val / 2 ^ (p.val % 64)) % 2 := by
    rw [UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        hi1, Nat.shiftRight_eq_div_pow, hbi_v, hw,
        ← getElem!_pos s8.val wi.val (by rw [s8.property]; scalar_tac), hwi_v]
  have hcast : (UScalar.cast .U8 (i1 &&& 1#u64)).val = (i1 &&& 1#u64).val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [hi2_v]; simp only [UScalarTy.numBits]; omega)]
  rw [hcast, hi2_v, wordsNat8_bit s8 p.val hp]

/-- Direct Aeneas proof of `low::generic::curve448::recode_signed_comb`.
    Proves every output `(idx, neg)` is in-bounds (`idx < 16`, `neg ≤ 1`) and
    `combSum idxs negs ≡ leNat s_div_4.val [ZMOD n448]`. -/
@[step]
theorem recode_signed_comb_spec (s_div_4 : Array U8 56#usize) (hs : leNat s_div_4.val < n448) :
    recode_signed_comb s_div_4 ⦃ res =>
      (∀ slot < 90, res.1.val[slot]!.val < 16 ∧ res.2.val[slot]!.val ≤ 1) ∧
      combSum res.1 res.2 ≡ (leNat s_div_4.val : Int) [ZMOD (n448 : Int)] ⦄ := by
  unfold recode_signed_comb
  step with bytes56_to_words7_spec s_div_4 as ⟨w, hw_val⟩
  step as ⟨w0, hw0⟩
  simp only [lift, bind_ok]
  have hw0_bit : (w0 &&& 1#u64).val = wordsNat w.val % 2 := by
    have h1 : (w0 &&& 1#u64).val = w0.val % 2 := by
      rw [UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have hw0_eq : w0 = w.val[0]! := by
      rw [hw0, ← getElem!_pos w.val 0 (by rw [w.property]; scalar_tac)]
    rw [h1, hw0_eq]
    cases hlist : w.val with
    | nil => have := w.property; simp [hlist] at this
    | cons hd tl =>
      simp only [List.getElem!_cons_zero, wordsNat_cons]
      omega
  set bit_even : U64 := 1#u64 ^^^ (w0 &&& 1#u64)
  have hbe_v : bit_even.val = if wordsNat w.val % 2 = 0 then 1 else 0 := by
    have hxor : bit_even.val = 1 ^^^ (w0 &&& 1#u64).val := by simp [bit_even]
    rw [hxor, hw0_bit]
    by_cases h0 : wordsNat w.val % 2 = 0
    · simp [h0]
    · simp [show wordsNat w.val % 2 = 1 by omega]
  set even_mask : U64 := core.num.U64.wrapping_sub 0#u64 bit_even
  have hmask_v : even_mask.val = if wordsNat w.val % 2 = 0 then 2 ^ 64 - 1 else 0 := by
    have hws := u64_wrapping_sub_zero_bit bit_even (by rw [hbe_v]; split_ifs <;> omega)
    by_cases h0 : wordsNat w.val % 2 = 0
    · simp only [h0, ↓reduceIte]; exact hws.2 (by rw [hbe_v, ite_eq_left h0])
    · simp only [h0, ↓reduceIte]; exact hws.1 (by rw [hbe_v, ite_eq_right h0])
  simp only [core.hint.black_box, bind_ok]
  -- Loop 0: s_odd = w + (if w is even then ORDER_WORDS else 0)
  have hloop0 :
      recode_signed_comb_loop0 { start := 0#usize, «end» := 7#usize } w even_mask
        (Array.repeat 7#usize 0#u64) 0#u64 ⦃ out =>
        wordsNat out.1.val + 2 ^ 448 * out.2.val =
          wordsNat w.val + if wordsNat w.val % 2 = 0 then n448 else 0 ⦄ := by
    unfold recode_signed_comb_loop0
    apply loop.spec_decr_nat
      (measure := fun (it, _, _) => 7 - it.start.val)
      (inv := fun (it, so, cr) =>
        it.start.val ≤ 7 ∧ it.end = 7#usize ∧ cr.val ≤ 1 ∧
        wordsNat (so.val.take it.start.val) + 2 ^ (64 * it.start.val) * cr.val =
          wordsNat (w.val.take it.start.val) +
            if wordsNat w.val % 2 = 0 then wordsNat (ORDER_WORDS.val.take it.start.val) else 0)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, by norm_num, by simp [wordsNat_nil]⟩
    · rintro ⟨it, so, cr⟩ ⟨hst, hit_end, hcr_le, hinv⟩
      dsimp only at hst hit_end hcr_le hinv ⊢
      unfold recode_signed_comb_loop0.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (7#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set i := it.start
        have hiv : i.val < 7 := by scalar_tac
        step as ⟨oi, hoi⟩
        simp only [lift, bind_ok]
        step as ⟨wi, hwi⟩
        have hadd_v : (oi &&& even_mask).val = if wordsNat w.val % 2 = 0 then oi.val else 0 := by
          have h1 : (oi &&& even_mask).val = oi.val &&& even_mask.val := by simp
          rw [h1, hmask_v]
          split_ifs
          · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have := oi.hBounds; simp [UScalarTy.numBits] at this; exact this)]
          · simp
        have haw := add_word_u64_ct wi (oi &&& even_mask) cr hcr_le
        obtain ⟨s1, c1, h1⟩ : ∃ a b, core.num.U64.overflowing_add wi (oi &&& even_mask) = (a, b) := ⟨_, _, rfl⟩
        simp only [h1, uncurry] at haw ⊢
        obtain ⟨s2, c2, h2⟩ : ∃ a b, core.num.U64.overflowing_add s1 cr = (a, b) := ⟨_, _, rfl⟩
        simp only [h2] at haw ⊢
        step as ⟨so1, hso1⟩
        have htake_so : so1.val.take (i.val + 1) = so.val.take i.val ++ [s2] := by
          have hlen := so.property
          rw [hso1, Std.Array.set_val_eq]
          apply List.ext_getElem (by simp [hlen]; omega)
          intro j hj1 hj2
          have htk : (so.val.take i.val).length = i.val := by simp [hlen]; omega
          by_cases hji : j < i.val
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take,
                List.getElem_set_ne (by omega)]
          · have hjeq : j = i.val := by simp [hlen] at hj1; omega
            subst hjeq
            rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_set_self]; simp [htk]
        refine ⟨by omega, hit1_end, haw.1, ?_, by omega⟩
        rw [hst1, htake_so, wordsNat_append,
            show (so.val.take i.val).length = i.val by simp [so.property]; omega,
            wordsNat_cons, wordsNat_nil, mul_zero, add_zero,
            wordsNat_take_succ w.val i.val (by rw [w.property]; exact hiv),
            wordsNat_take_succ ORDER_WORDS.val i.val (by rw [ORDER_WORDS.property]; exact hiv),
            show 64 * (i.val + 1) = 64 * i.val + 64 by ring, pow_add]
        have hwi' : w.val[i.val]!.val = wi.val := by rw [hwi, getElem!_pos w.val i.val (by rw [w.property]; exact hiv)]
        have hoi' : ORDER_WORDS.val[i.val]!.val = oi.val := by
          rw [hoi, getElem!_pos ORDER_WORDS.val i.val (by rw [ORDER_WORDS.property]; exact hiv)]
        rw [hwi', hoi']
        have haw2 := haw.2
        rw [hadd_v] at haw2
        have hmul := congrArg (2 ^ (64 * i.val) * ·) haw2
        split_ifs at hinv hmul ⊢ <;> linarith
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h7 : it.start.val = 7 := by scalar_tac
        rw [h7, List.take_of_length_le (by rw [so.property]; scalar_tac),
            List.take_of_length_le (by rw [w.property]; scalar_tac),
            List.take_of_length_le (by rw [ORDER_WORDS.property]; scalar_tac), ORDER_WORDS_val] at hinv
        exact hinv
  step with hloop0 as ⟨s_odd1, carry, hs_odd_eq⟩
  step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩; step as ⟨i9, hi9⟩; step as ⟨i10, hi10⟩
  set s8 : Array U64 8#usize := Array.make 8#usize [i4, i5, i6, i7, i8, i9, i10, carry]
  have hs8_val : wordsNat s8.val = wordsNat w.val + if wordsNat w.val % 2 = 0 then n448 else 0 := by
    have hlen : s_odd1.val.length = 7 := s_odd1.property
    have hs_eq : [i4, i5, i6, i7, i8, i9, i10] = s_odd1.val := by
      apply List.ext_getElem (by simp [hlen])
      intro j hj1 hj2
      have hj7 : j < 7 := by rw [hlen] at hj2; exact hj2
      interval_cases j <;> simp [hi4, hi5, hi6, hi7, hi8, hi9, hi10]
    have hsplit : s8.val = s_odd1.val ++ [carry] := by
      show [i4, i5, i6, i7, i8, i9, i10, carry] = s_odd1.val ++ [carry]
      rw [← hs_eq]; rfl
    rw [hsplit, wordsNat_append, hlen, wordsNat_cons, wordsNat_nil, mul_zero, add_zero]
    exact hs_odd_eq
  set k := wordsNat s8.val
  have hk_odd : k % 2 = 1 := by
    have hn_odd : n448 % 2 = 1 := by unfold n448; decide
    rw [hs8_val]; split_ifs <;> omega
  have hk_lt : k < 2 ^ 450 := by
    have h2n : 2 * n448 < 2 ^ 450 := by unfold n448; decide
    rw [hs8_val]; split_ifs <;> omega
  -- Inner loop 3: computes 4-bit `idx` for a given `(base, b_top)`
  have hloop3 : ∀ (base : Usize) (b_top : U8) (hbase : base.val < 90) (hbt : b_top.val ≤ 1),
      recode_signed_comb_loop1_loop0_loop0 { start := 0#usize, «end» := 4#usize } s8 base b_top 0#u8
        ⦃ idx => idx.val < 16 ∧
          ∀ j < 4, (idx.val / 2 ^ j) % 2 = if combBit k (base.val + 90 * j + 1) = b_top.val then 1 else 0 ⦄ := by
    intro base b_top hbase hbt
    unfold recode_signed_comb_loop1_loop0_loop0
    apply loop.spec_decr_nat
      (measure := fun (it, _) => 4 - it.start.val)
      (inv := fun (it, idx) =>
        it.start.val ≤ 4 ∧ it.end = 4#usize ∧ idx.val < 2 ^ it.start.val ∧
        ∀ j < it.start.val, (idx.val / 2 ^ j) % 2 = if combBit k (base.val + 90 * j + 1) = b_top.val then 1 else 0)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, by norm_num, fun _ h => by scalar_tac⟩
    · rintro ⟨it, idx⟩ ⟨hst, hit_end, hidx_lt, hbits⟩
      dsimp only at hst hit_end hidx_lt hbits ⊢
      unfold recode_signed_comb_loop1_loop0_loop0.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (4#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set j := it.start
        have hjv : j.val < 4 := by scalar_tac
        step as ⟨i, hi⟩
        step as ⟨p, hp⟩
        step as ⟨i1, hi1⟩
        step with recode_comb_bit_spec s8 i1 (by omega) as ⟨bj, hbj⟩
        simp only [lift, bind_ok]
        have hbj_cb : bj.val = combBit k (base.val + 90 * j.val + 1) := by
          rw [hbj, hi1, hp, hi]; unfold combBit; simp [k, s8, show base.val + 90 * j.val + 1 ≠ 450 by omega]
        set same : U8 := 1#u8 ^^^ (bj ^^^ b_top)
        have hsame_v : same.val = if combBit k (base.val + 90 * j.val + 1) = b_top.val then 1 else 0 := by
          have h1 : same.val = 1 ^^^ (bj.val ^^^ b_top.val) := by simp [same]
          rw [h1, hbj_cb]
          have hcb_le : combBit k (base.val + 90 * j.val + 1) ≤ 1 := by unfold combBit; split_ifs <;> omega
          interval_cases hcb : combBit k (base.val + 90 * j.val + 1) <;> interval_cases hbtv : b_top.val <;> norm_num
        step as ⟨i3, hi3⟩
        have hi3_v : i3.val = same.val * 2 ^ j.val := by
          have hsz8 : U8.size = 2 ^ 8 := by scalar_tac
          rw [hi3, Nat.shiftLeft_eq, hsz8, Nat.mod_eq_of_lt (by
            have : same.val ≤ 1 := by rw [hsame_v]; split_ifs <;> omega
            have : 2 ^ j.val ≤ 8 := by
              have hle3 : j.val ≤ 3 := by omega
              exact Nat.pow_le_pow_right (by norm_num : 0 < 2) hle3
            nlinarith)]
        have hidx1_v : (idx ||| i3).val = idx.val + same.val * 2 ^ j.val := by
          have h1 : (idx ||| i3).val = idx.val ||| i3.val := by simp
          rw [h1, hi3_v, Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hidx_lt,
              Nat.shiftLeft_eq]; ring
        refine ⟨by omega, hit1_end, ?_, ?_, by omega⟩
        · rw [hst1, hidx1_v, pow_succ]
          have : same.val ≤ 1 := by rw [hsame_v]; split_ifs <;> omega
          nlinarith
        · intro m hm
          rw [hst1] at hm
          rw [hidx1_v]
          by_cases hmj : m = j.val
          · subst hmj
            rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hidx_lt, zero_add,
                hsame_v]; split_ifs <;> norm_num
          · have hmlt : m < j.val := by omega
            have hpow_j : 2 ^ j.val = 2 ^ m * 2 ^ (j.val - m) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            have h2dvd : 2 ∣ 2 ^ (j.val - m) := by
              rw [show j.val - m = (j.val - m - 1) + 1 by omega, pow_succ]; exact dvd_mul_left _ _
            rw [hpow_j, ← mul_assoc, mul_comm same.val (2 ^ m), mul_assoc,
                Nat.add_mul_div_left _ _ (by positivity)]
            obtain ⟨q, hq⟩ := h2dvd
            rw [hq, show same.val * (2 * q) = 2 * (same.val * q) by ring,
                Nat.add_mul_mod_self_left, hbits m hmlt]
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h4 : it.start.val = 4 := by scalar_tac
        rw [h4] at hidx_lt hbits
        exact ⟨by simpa using hidx_lt, hbits⟩
  -- Outer loops 1 & 2: fill all 90 slots `(col, c)`
  let slotGood (idxs negs : Array U8 90#usize) (col c : Nat) : Prop :=
    let slot := col * 9 + c
    let base := col + 10 * c
    idxs.val[slot]!.val < 16 ∧ negs.val[slot]!.val ≤ 1 ∧
    negs.val[slot]!.val = 1 - combBit k (base + 361) ∧
    ∀ j < 4, (idxs.val[slot]!.val / 2 ^ j) % 2 =
      if combBit k (base + 90 * j + 1) = combBit k (base + 361) then 1 else 0
  have hloop2 : ∀ (col : Usize) (hcol : col.val < 10) (idxs0 negs0 : Array U8 90#usize)
      (hprev : ∀ col' < col.val, ∀ c' < 9, slotGood idxs0 negs0 col' c'),
      recode_signed_comb_loop1_loop0 { start := 0#usize, «end» := 9#usize } s8 idxs0 negs0 col ⦃ out =>
        ∀ col' ≤ col.val, ∀ c' < 9, slotGood out.1 out.2 col' c' ⦄ := by
    intro col hcol idxs0 negs0 hprev
    unfold recode_signed_comb_loop1_loop0
    apply loop.spec_decr_nat
      (measure := fun (it, _, _) => 9 - it.start.val)
      (inv := fun (it, idxs, negs) =>
        it.start.val ≤ 9 ∧ it.end = 9#usize ∧
        (∀ col' < col.val, ∀ c' < 9, slotGood idxs negs col' c') ∧
        (∀ c' < it.start.val, slotGood idxs negs col.val c'))
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, hprev, fun _ h => by scalar_tac⟩
    · rintro ⟨it, idxs, negs⟩ ⟨hst, hit_end, hprev', hcur⟩
      dsimp only at hst hit_end hprev' hcur ⊢
      unfold recode_signed_comb_loop1_loop0.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (9#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        set c := it.start
        have hcv : c.val < 9 := by scalar_tac
        step as ⟨i, hi⟩
        step as ⟨base, hbase⟩
        step as ⟨p, hp⟩
        have hbt_branch :
            (if p = 449#usize then ok 1#u8
             else do let i1 ← p + 1#usize
                     low.generic.curve448.recode_signed_comb.closure.Insts.CoreOpsFunctionFnTupleUsizeU8.call s8 i1)
            ⦃ b_top => b_top.val = combBit k (base.val + 361) ∧ b_top.val ≤ 1 ⦄ := by
          by_cases h449 : p = 449#usize
          · have hp449 : base.val + 361 = 450 := by
              have : p.val = 449 := by rw [h449]; rfl
              omega
            simp only [h449, ↓reduceIte, WP.spec_ok, hp449, combBit]; exact ⟨rfl, by norm_num⟩
          · have hne : base.val + 361 ≠ 450 := by
              intro heq; apply h449; apply UScalar.eq_of_val_eq
              rw [hp, show (449#usize).val = 449 by rfl]; omega
            simp only [h449, ↓reduceIte]
            step as ⟨i1, hi1⟩
            step with recode_comb_bit_spec s8 i1 (by omega) as ⟨bt, hbt⟩
            have hbt_cb : bt.val = combBit k (base.val + 361) := by
              rw [hbt, hi1, hp]; unfold combBit; simp [k, s8, hne, show base.val + 360 + 1 = base.val + 361 by omega]
            exact ⟨hbt_cb, by rw [hbt_cb]; unfold combBit; split_ifs <;> omega⟩
        step with hbt_branch as ⟨b_top, hbt_cb, hbt_le⟩
        simp only [lift, bind_ok]
        step with hloop3 base b_top (by omega) hbt_le as ⟨idx, hidx_lt, hidx_bits⟩
        step as ⟨i1, hi1⟩
        step as ⟨slot, hslot⟩
        step as ⟨idxs1, hidxs1⟩
        step as ⟨negs1, hnegs1⟩
        have hneg_v : (1#u8 ^^^ b_top).val = 1 - combBit k (base.val + 361) := by
          have h1 : (1#u8 ^^^ b_top).val = 1 ^^^ b_top.val := by simp
          rw [h1, hbt_cb]; have : combBit k (base.val + 361) ≤ 1 := by unfold combBit; split_ifs <;> omega
          interval_cases hcb : combBit k (base.val + 361) <;> norm_num
        have hget_ne : ∀ s < 90, s ≠ slot.val →
            idxs1.val[s]! = idxs.val[s]! ∧ negs1.val[s]! = negs.val[s]! := fun s hs hne => by
          constructor
          · rw [hidxs1, Std.Array.set_val_eq, getElem!_pos _ s (by simp [idxs.property]; omega),
                List.getElem_set_ne (Ne.symm hne), ← getElem!_pos idxs.val s (by rw [idxs.property]; scalar_tac)]
          · rw [hnegs1, Std.Array.set_val_eq, getElem!_pos _ s (by simp [negs.property]; omega),
                List.getElem_set_ne (Ne.symm hne), ← getElem!_pos negs.val s (by rw [negs.property]; scalar_tac)]
        refine ⟨by omega, hit1_end, ?_, ?_, by omega⟩
        · intro col' hcol' c' hc'
          have hne : col' * 9 + c' ≠ slot.val := by omega
          have ⟨h1, h2⟩ := hget_ne (col' * 9 + c') (by omega) hne
          simpa only [slotGood, h1, h2] using hprev' col' hcol' c' hc'
        · intro c' hc'
          rw [hst1] at hc'
          by_cases hceq : c' = c.val
          · subst hceq
            have hsl_eq : col.val * 9 + c.val = slot.val := by omega
            have hbi : idxs1.val[slot.val]! = idx := by
              rw [hidxs1, Std.Array.set_val_eq, getElem!_pos _ slot.val (by simp [idxs.property]; omega),
                  List.getElem_set_self]
            have hbn : negs1.val[slot.val]! = (1#u8 ^^^ b_top) := by
              rw [hnegs1, Std.Array.set_val_eq, getElem!_pos _ slot.val (by simp [negs.property]; omega),
                  List.getElem_set_self]
            have hbase_eq : col.val + 10 * c.val = base.val := by omega
            dsimp only [slotGood]
            rw [hsl_eq, hbi, hbn, hneg_v, hbase_eq]
            refine ⟨hidx_lt, by omega, rfl, fun j hj => by rw [hidx_bits j hj, hbt_cb]⟩
          · have hne : col.val * 9 + c' ≠ slot.val := by omega
            have ⟨h1, h2⟩ := hget_ne (col.val * 9 + c') (by omega) hne
            simpa only [slotGood, h1, h2] using hcur c' (by omega)
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h9 : it.start.val = 9 := by scalar_tac
        intro col' hcol' c' hc'
        by_cases hlt' : col' < col.val
        · exact hprev' col' hlt' c' hc'
        · have heq : col' = col.val := by omega
          subst heq; exact hcur c' (by omega)
  have hloop1 :
      recode_signed_comb_loop1 { start := 0#usize, «end» := 10#usize } s8
        (Array.repeat 90#usize 0#u8) (Array.repeat 90#usize 0#u8) ⦃ out =>
        ∀ col < 10, ∀ c < 9, slotGood out.1 out.2 col c ⦄ := by
    unfold recode_signed_comb_loop1
    apply loop.spec_decr_nat
      (measure := fun (it, _, _) => 10 - it.start.val)
      (inv := fun (it, idxs, negs) =>
        it.start.val ≤ 10 ∧ it.end = 10#usize ∧
        ∀ col < it.start.val, ∀ c < 9, slotGood idxs negs col c)
    rotate_left 1
    · exact ⟨by scalar_tac, rfl, fun _ h => by scalar_tac⟩
    · rintro ⟨it, idxs, negs⟩ ⟨hst, hit_end, hinv⟩
      dsimp only at hst hit_end hinv ⊢
      unfold recode_signed_comb_loop1.body
      step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
      rw [hit_end] at hit1_end hstep
      by_cases hlt : it.start.val < (10#usize).val
      · simp only [hlt, ↓reduceIte] at hstep
        obtain ⟨rfl, hst1⟩ := hstep
        have h10v : (10#usize).val = 10 := rfl
        step with hloop2 it.start (by omega) idxs negs hinv as ⟨idxs1, negs1, hgood⟩
        refine ⟨by omega, hit1_end, fun col hcol c hc => hgood col (by omega) c hc, by omega⟩
      · simp only [hlt, ↓reduceIte] at hstep
        subst hstep
        simp only [WP.spec_ok]
        have h10 : it.start.val = 10 := by scalar_tac
        exact fun col hcol c hc => hinv col (by omega) c hc
  step with hloop1 as ⟨res_p, hgood⟩
  obtain ⟨idxs, negs⟩ := res_p
  refine ⟨?_, ?_⟩
  · intro slot hslot
    have ⟨h1, h2, _, _⟩ := hgood (slot / 9) (by omega) (slot % 9) (by omega)
    rw [show slot / 9 * 9 + slot % 9 = slot by omega] at h1 h2
    exact ⟨h1, h2⟩
  · -- Show `combSum idxs negs = k`, and `k ≡ leNat s_div_4 [ZMOD n448]`
    have hcomb_eq_k : combSum idxs negs = (k : Int) := by
      rw [← comb_telescoping k hk_odd hk_lt]
      unfold combSum
      rw [foldl_range_eq_finset_sum]
      have hterm : ∀ col ∈ Finset.range 10,
          (2 : Int) ^ col *
            (List.range 9).foldl (fun acc2 c =>
              let slot := col * 9 + c
              let idx := idxs.val[slot]!.val
              let neg := negs.val[slot]!.val
              let mag : Int := (2 : Int) ^ (10 * c) *
                ((2 : Int) ^ 360 +
                  (if idx % 2 = 1 then 1 else -1) +
                  (if (idx / 2) % 2 = 1 then 1 else -1) * (2 : Int) ^ 90 +
                  (if (idx / 4) % 2 = 1 then 1 else -1) * (2 : Int) ^ 180 +
                  (if (idx / 8) % 2 = 1 then 1 else -1) * (2 : Int) ^ 270)
              acc2 + (if neg = 1 then -mag else mag)) 0 =
          ∑ c ∈ Finset.range 9, ∑ j ∈ Finset.range 5,
            combSign k (col + 10 * c + 90 * j) * (2 : Int) ^ (col + 10 * c + 90 * j) := by
        intro col hcol
        rw [Finset.mem_range] at hcol
        rw [foldl_range_eq_finset_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        rw [Finset.mem_range] at hc
        have ⟨_, _, hneg_eq, hbits_eq⟩ := hgood col hcol c hc
        have hb0 := hbits_eq 0 (by omega)
        have hb1 := hbits_eq 1 (by omega)
        have hb2 := hbits_eq 2 (by omega)
        have hb3 := hbits_eq 3 (by omega)
        simp only [pow_zero, Nat.div_one, pow_one] at hb0 hb1
        simp only [show (2 ^ 2 : Nat) = 4 by norm_num, show (2 ^ 3 : Nat) = 8 by norm_num] at hb2 hb3
        have hcb_le : ∀ m, combBit k m ≤ 1 := fun m => by unfold combBit; split_ifs <;> omega
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_one]
        rw [hneg_eq, hb0, hb1, hb2, hb3]
        simp only [combSign, pow_add]
        have hk_def : wordsNat (Array.make 8#usize [i4, i5, i6, i7, i8, i9, i10, carry]).val = k := rfl
        have h0_1 : col + 10 * c + 90 * 0 + 1 = col + 10 * c + 1 := by omega
        have h1_1 : col + 10 * c + 90 * 1 + 1 = col + 10 * c + 90 + 1 := by omega
        have h2_1 : col + 10 * c + 90 * 2 + 1 = col + 10 * c + 180 + 1 := by omega
        have h3_1 : col + 10 * c + 90 * 3 + 1 = col + 10 * c + 270 + 1 := by omega
        have h4_1 : col + 10 * c + 90 * 4 + 1 = col + 10 * c + 361 := by omega
        rw [hk_def, h0_1, h1_1, h2_1, h3_1, h4_1]
        have hcb_top := hcb_le (col + 10 * c + 361)
        have hcb0 := hcb_le (col + 10 * c + 1)
        have hcb1 := hcb_le (col + 10 * c + 90 + 1)
        have hcb2 := hcb_le (col + 10 * c + 180 + 1)
        have hcb3 := hcb_le (col + 10 * c + 270 + 1)
        interval_cases (combBit k (col + 10 * c + 361)) <;>
          interval_cases (combBit k (col + 10 * c + 1)) <;>
          interval_cases (combBit k (col + 10 * c + 90 + 1)) <;>
          interval_cases (combBit k (col + 10 * c + 180 + 1)) <;>
          interval_cases (combBit k (col + 10 * c + 270 + 1)) <;>
          simp <;> ring
      rw [Finset.sum_congr rfl hterm]
      -- Rearrange `∑ col < 10, ∑ c < 9, ∑ j < 5` into `∑ p < 450`
      rw [← Finset.sum_product', ← Finset.sum_product']
      apply Finset.sum_bij (fun (x : (Nat × Nat) × Nat) _ => x.1.1 + 10 * x.1.2 + 90 * x.2)
      · intro ⟨⟨col, c⟩, j⟩ h
        simp only [Finset.mem_product, Finset.mem_range] at h ⊢; omega
      · intro ⟨⟨col1, c1⟩, j1⟩ h1 ⟨⟨col2, c2⟩, j2⟩ h2 heq
        simp only [Finset.mem_product, Finset.mem_range] at h1 h2
        dsimp only at heq
        ext <;> dsimp only <;> omega
      · intro p hp
        rw [Finset.mem_range] at hp
        refine ⟨⟨⟨p % 10, (p / 10) % 9⟩, p / 90⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_product, Finset.mem_range]; omega
      · intro ⟨⟨col, c⟩, j⟩ _; rfl
    rw [hcomb_eq_k]
    change (k : Int) ≡ (leNat s_div_4.val : Int) [ZMOD (n448 : Int)]
    rw [hs8_val, hw_val]
    split_ifs
    · push_cast
      have h0 : (n448 : Int) ≡ 0 [ZMOD (n448 : Int)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
      have hadd := (Int.ModEq.refl (leNat s_div_4.val : Int)).add h0
      rw [add_zero] at hadd
      exact hadd
    · simp

end rind.x86_64.curve448.Scalar
