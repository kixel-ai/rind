module
import Rind.X86_64.CtEqual
public import Rind.Bytes
public import Rind.Curve448
public import Rind.Curve448Group
public import Rind.X86_64.P448.Funs
public import Rind.X86_64.Curve448Fiat
@[expose] public section
open rind.x86_64.p448
open Aeneas Aeneas.Std Result rind.spec rind.curve448_group rind.x86_64.curve448
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option linter.dupNamespace false

/-!
# Curve448 shared `low::p448` field arithmetic

Formally verifies `low::p448` and `low::p448::openssl` translated by Charon + Aeneas
in `Rind.X86_64.P448.Funs`, over fiat-crypto's quote-checked 8×56 Solinas
primitives in `Rind.X86_64.Curve448Fiat`:

- `openssl::mul` (Mike Hamburg's 2-way Karatsuba 8×56 multiplication, loose `≤ 3·2^56` → tight `≤ 2^56`)
- `openssl::square` (Mike Hamburg's symmetric Karatsuba 8×56 squaring, loose `≤ 3·2^56` → tight `≤ 2^56`)
- `Field::{ZERO, ONE, small, from_u56_limbs, decode, encode, select, add, sub, add_a24, loose, mul}`
- `Loose::{mul, square, carry}`
- `Field::{squares, inverse_sqrt, invert, canonical, neg, ct_eq, is_zero, is_odd, sqrt_ratio}`
- `ct_equal::ct_equal_word` and `ct::is_zero`
-/

namespace rind.x86_64.curve448.Field

open low.p448 low.p448.fiat

/-- Alias kept for compatibility with `Curve448Tables` / `Curve448Ifma` / `Curve448Points`. -/
abbrev Fe := fiat_p448_tight_field_element

/-- Every limb is at most `B`. -/
def FeBound (B : Nat) (a : Std.Array U64 8#usize) : Prop :=
  ∀ i : Nat, i < 8 → (a.val[i]!).val ≤ B

/-- Strictly canonical limb width (`< 2^56`). -/
abbrev FeStrict (a : Std.Array U64 8#usize) : Prop := FeBound (2 ^ 56 - 1) a

theorem FeBound.mono {B₁ B₂ : Nat} {a : Std.Array U64 8#usize}
    (h : FeBound B₁ a) (hle : B₁ ≤ B₂) : FeBound B₂ a :=
  fun i hi => le_trans (h i hi) hle

theorem FeTight.to_feBound {a : Field} (h : FeTight a) : FeBound (2 ^ 56) a := h

theorem FeTight.to_feLoose {a : Field} (h : FeTight a) : FeLoose a :=
  fun i hi => le_trans (h i hi) (by omega)

theorem FeBound.to_feTight {a : Field} (h : FeBound (2 ^ 56) a) : FeTight a := h

theorem FeBound.to_feLoose {a : Loose} (h : FeBound (3 * 2 ^ 56) a) : FeLoose a := h

theorem FeStrict.to_feTight {a : Field} (h : FeStrict a) : FeTight a :=
  fun i hi => le_trans (h i hi) (by omega)

theorem FeBound.limb {B : Nat} {a : Std.Array U64 8#usize} (h : FeBound B a)
    {i : Nat} (hi : i < 8) : (a.val[i]!).val ≤ B := h i hi

/-! ## Goldilocks modulus identities and bit helpers -/

/-- Fundamental Goldilocks congruence: `2^448 ≡ 2^224 + 1 (mod p448)`. -/
theorem pow448_zmod : ((2 ^ 448 : Nat) : ZMod p448) = ((2 ^ 224 : Nat) : ZMod p448) + 1 := by
  have h448 : (2 ^ 448 : Nat) = (2 ^ 224) ^ 2 := by rw [← pow_mul]
  have h : (2 ^ 224 : Nat) ^ 2 = p448 + (2 ^ 224 + 1) := by unfold p448; norm_num
  have h' := congrArg (fun n : Nat => (n : ZMod p448)) (h448.trans h)
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add] at h'
  exact h'

/-- `2^56` as a field element in `ZMod p448`. -/
abbrev R56 : ZMod p448 := ((2 ^ 56 : Nat) : ZMod p448)

theorem R56_pow (k : Nat) : ((2 ^ (56 * k) : Nat) : ZMod p448) = R56 ^ k := by
  rw [pow_mul, Nat.cast_pow]

theorem R56_eight : R56 ^ 8 = R56 ^ 4 + 1 := by
  have h8 : ((2 ^ 448 : Nat) : ZMod p448) = R56 ^ 8 := by
    rw [show (448 : Nat) = 56 * 8 by rfl, R56_pow]
  have h4 : ((2 ^ 224 : Nat) : ZMod p448) = R56 ^ 4 := by
    rw [show (224 : Nat) = 56 * 4 by rfl, R56_pow]
  rw [← h8, ← h4]; exact pow448_zmod

theorem feVal_expand (a : Std.Array U64 8#usize) :
    feVal a =
      (a.val[0]!.val : ZMod p448) + R56 * (a.val[1]!.val : ZMod p448) +
      R56 ^ 2 * (a.val[2]!.val : ZMod p448) + R56 ^ 3 * (a.val[3]!.val : ZMod p448) +
      R56 ^ 4 * (a.val[4]!.val : ZMod p448) + R56 ^ 5 * (a.val[5]!.val : ZMod p448) +
      R56 ^ 6 * (a.val[6]!.val : ZMod p448) + R56 ^ 7 * (a.val[7]!.val : ZMod p448) := by
  unfold feVal feNat
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [show (112 : Nat) = 56 * 2 by rfl, show (168 : Nat) = 56 * 3 by rfl,
      show (224 : Nat) = 56 * 4 by rfl, show (280 : Nat) = 56 * 5 by rfl,
      show (336 : Nat) = 56 * 6 by rfl, show (392 : Nat) = 56 * 7 by rfl,
      R56_pow 2, R56_pow 3, R56_pow 4, R56_pow 5, R56_pow 6, R56_pow 7]

theorem feVal_array_expand (x0 x1 x2 x3 x4 x5 x6 x7 : U64) :
    feVal (Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7]) =
      (x0.val : ZMod p448) + R56 * (x1.val : ZMod p448) +
      R56 ^ 2 * (x2.val : ZMod p448) + R56 ^ 3 * (x3.val : ZMod p448) +
      R56 ^ 4 * (x4.val : ZMod p448) + R56 ^ 5 * (x5.val : ZMod p448) +
      R56 ^ 6 * (x6.val : ZMod p448) + R56 ^ 7 * (x7.val : ZMod p448) := by
  rw [feVal_expand]; simp [Array.make]

theorem and_mask56_u64 (x m : U64) (hm : m.val = 2 ^ 56 - 1) :
    (x &&& m).val = x.val % 2 ^ 56 := by
  simp only [UScalar.val_and, hm]; exact Nat.and_two_pow_sub_one_eq_mod x.val 56

theorem shr_u64_val (x : U64) (s : Nat) : (x.val >>> s) = x.val / 2 ^ s :=
  Nat.shiftRight_eq_div_pow x.val s

theorem shr_u128_val (x : U128) (s : Nat) : (x.val >>> s) = x.val / 2 ^ s :=
  Nat.shiftRight_eq_div_pow x.val s

theorem div_mod_56_zmod (n : Nat) :
    ((n % 2 ^ 56 : Nat) : ZMod p448) + R56 * ((n / 2 ^ 56 : Nat) : ZMod p448) = (n : ZMod p448) := by
  have h := Nat.mod_add_div n (2 ^ 56)
  have h' := congrArg (fun k : Nat => (k : ZMod p448)) h
  push_cast at h'
  exact h'

theorem div_mod_55_zmod (n : Nat) :
    ((2 * (n % 2 ^ 55) : Nat) : ZMod p448) + R56 * ((n / 2 ^ 55 : Nat) : ZMod p448) =
      (2 : ZMod p448) * (n : ZMod p448) := by
  have h : 2 * (n % 2 ^ 55) + 2 ^ 56 * (n / 2 ^ 55) = 2 * n := by omega
  have h' := congrArg (fun k : Nat => (k : ZMod p448)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h' ⊢
  exact h'

theorem u64_max_eq : U64.max = 2 ^ 64 - 1 := by scalar_tac
theorem u64_size_eq : U64.size = 2 ^ 64 := by scalar_tac
theorem u128_max_eq : U128.max = 2 ^ 128 - 1 := by scalar_tac
theorem u128_size_eq : U128.size = 2 ^ 128 := by scalar_tac

private theorem array_set_getElem!_ne {α : Type} [Inhabited α] {n : Usize}
    (a : Std.Array α n) (i : Usize) (x : α) {j : Nat} (hne : i.val ≠ j) :
    (a.set i x).val[j]! = a.val[j]! := by
  simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem array_set_getElem!_eq {α : Type} [Inhabited α] {n : Usize}
    (a : Std.Array α n) (i : Usize) (x : α) {j : Nat} (hj : j = i.val) (hi : i.val < n.val) :
    (a.set i x).val[j]! = x := by
  subst hj
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen, Option.getD_some]

private theorem u64_wadd_val (x y : U64) :
    (core.num.U64.wrapping_add x y).val = (x.val + y.val) % 2 ^ 64 :=
  BitVec.toNat_add x.bv y.bv

private theorem u64_wmul_val (x y : U64) :
    (core.num.U64.wrapping_mul x y).val = (x.val * y.val) % 2 ^ 64 :=
  BitVec.toNat_mul x.bv y.bv

private theorem u128_wadd_val (x y : U128) :
    (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 :=
  BitVec.toNat_add x.bv y.bv

private theorem u64_cast_u128_val (x : U128) :
    (UScalar.cast .U64 x).val = x.val % 2 ^ 64 :=
  BitVec.toNat_setWidth _ x.bv

private theorem u128_cast_u64_val (x : U64) :
    (UScalar.cast .U128 x).val = x.val := by
  have hx : x.val < 2 ^ 128 := by scalar_tac
  have h : (UScalar.cast .U128 x).val = x.val % 2 ^ 128 := BitVec.toNat_setWidth _ x.bv
  rw [h, Nat.mod_eq_of_lt hx]

private theorem u64_cast_u16_val (x : U16) :
    (UScalar.cast .U64 x).val = x.val := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  have h : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := BitVec.toNat_setWidth _ x.bv
  rw [h, Nat.mod_eq_of_lt hx]

/-! ## `ZMod (2^128)` bridge for `U128` wrapping arithmetic -/

private theorem zmod128_add (x y : U128) :
    ((core.num.U128.wrapping_add x y).val : ZMod (2 ^ 128)) =
      (x.val : ZMod (2 ^ 128)) + (y.val : ZMod (2 ^ 128)) := by
  have h : (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 := by
    rw [core.num.U128.wrapping_add, UScalar.wrapping_add]
    exact BitVec.toNat_add x.bv y.bv
  rw [h, ZMod.natCast_mod]; push_cast; rfl

private theorem zmod128_sub (x y : U128) :
    ((core.num.U128.wrapping_sub x y).val : ZMod (2 ^ 128)) =
      (x.val : ZMod (2 ^ 128)) - (y.val : ZMod (2 ^ 128)) := by
  have h : (core.num.U128.wrapping_sub x y).val = (x.val + 2 ^ 128 - y.val) % 2 ^ 128 := by
    have hx : x.val < 2 ^ 128 := by scalar_tac
    have hy : y.val < 2 ^ 128 := by scalar_tac
    rw [core.num.U128.wrapping_sub, UScalar.wrapping_sub]
    have hbv : (x.bv - y.bv).toNat = (2 ^ 128 - y.bv.toNat + x.bv.toNat) % 2 ^ 128 :=
      BitVec.toNat_sub x.bv y.bv
    have hxv : x.bv.toNat = x.val := rfl
    have hyv : y.bv.toNat = y.val := rfl
    change (x.bv - y.bv).toNat = (x.val + 2 ^ 128 - y.val) % 2 ^ 128
    rw [hbv, hxv, hyv]; congr 1; omega
  rw [h, ZMod.natCast_mod]
  have hy : y.val ≤ x.val + 2 ^ 128 := by scalar_tac
  rw [Nat.cast_sub hy, Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem u128_val_eq_of_zmod {x : U128} {n : Nat}
    (hn : n < 2 ^ 128) (hz : (x.val : ZMod (2 ^ 128)) = (n : ZMod (2 ^ 128))) :
    x.val = n := by
  have hx : x.val < 2 ^ 128 := by scalar_tac
  have hmod : x.val % 2 ^ 128 = n % 2 ^ 128 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hn] at hmod

/-! ## Range iterator helpers and byte/array helpers -/

private theorem array_u8_eq_spec {N : Usize} (a b : Std.Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r ↔ a.val = b.val ⦄ := by
  have he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.val_to_slice]
  rw [he]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a.to_slice b.to_slice
    (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff, Array.val_to_slice, Array.val_to_slice]

private theorem range_usize_next (s e : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := s, «end» := e } ⦃ res =>
      if s.val < e.val then
        res.1 = some s ∧ res.2.start.val = s.val + 1 ∧ res.2.«end» = e
      else
        res.1 = none ∧ res.2 = { start := s, «end» := e } ⦄ := by
  unfold core.iter.range.IteratorRange.next
  simp only [core.iter.range.StepUsize, core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked]
  by_cases hlt : s.val < e.val
  · have hb : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = ok true := by
      simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hlt]
    have hmax : s.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
      have hend := e.hBounds
      have h1 : (1#usize).val = 1 := rfl
      scalar_tac
    simp only [hb, bind_ok, ↓reduceIte, hlt]
    rw [dite_eq_left_of_eq_true (eq_true hmax)]
    simp [UScalar.ofNatCore_val_eq]
  · have hb : liftFun2 core.cmp.impls.PartialOrdUsize.lt s e = ok false := by
      simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hlt]
    simp [hb, hlt]

private theorem range_incl_next (s e : Usize) (exh : Bool) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize { start := s, «end» := e, exhausted := exh } ⦃ res =>
      if exh = false ∧ s.val ≤ e.val then
        res.1 = some s ∧
        (if s.val < e.val then
          res.2.start.val = s.val + 1 ∧ res.2.«end» = e ∧ res.2.exhausted = false
        else
          res.2.exhausted = true)
      else
        res.1 = none ⦄ := by
  apply WP.spec_mono (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec
    { start := s, «end» := e, exhausted := exh })
  rintro ⟨o, it'⟩ ho
  dsimp only at ho ⊢
  split_ifs at ho with h1 h2
  · obtain ⟨rfl, -⟩ := ho
    have hneg : ¬ (exh = false ∧ s.val ≤ e.val) := by
      intro ⟨hex, hle⟩; simp [hex] at h1; omega
    simp [hneg]
  · obtain ⟨rfl, hst', hen, hex⟩ := ho
    have hex0 : exh = false := by cases exh <;> simp_all
    have hle : s.val ≤ e.val := by simp [hex0] at h1; omega
    have hlt : s.val < e.val := by omega
    simp only [hex0, hle, hlt, and_self, ↓reduceIte]
    exact ⟨trivial, hst', hen, hex⟩
  · obtain ⟨rfl, hst', hen, hex⟩ := ho
    have hex0 : exh = false := by cases exh <;> simp_all
    have hle : s.val ≤ e.val := by simp [hex0] at h1; omega
    have hlt : ¬ s.val < e.val := by omega
    simp only [hex0, hle, hlt, and_self, ↓reduceIte]
    exact ⟨trivial, hex⟩

/-! ## `low::p448::openssl::mul` and `low::p448::openssl::square` -/

@[step]
theorem openssl_MASK_spec : low.p448.openssl.MASK ⦃ r => r.val = 2 ^ 56 - 1 ⦄ := by
  unfold low.p448.openssl.MASK
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  scalar_tac

@[step]
theorem openssl_wide_spec (x y : U64) :
    low.p448.openssl.wide x y ⦃ r => r.val = x.val * y.val ⦄ := by
  unfold low.p448.openssl.wide
  simp only [lift, core.convert.num.FromU128U64.from, bind_ok, WP.spec_ok]
  unfold core.num.U128.wrapping_mul
  have hx : x.val < 2 ^ 64 := by scalar_tac
  have hy : y.val < 2 ^ 64 := by scalar_tac
  have h1 : (UScalar.cast .U128 x).bv.toNat = x.val := u128_cast_u64_val x
  have h2 : (UScalar.cast .U128 y).bv.toNat = y.val := u128_cast_u64_val y
  have hmul_lt : x.val * y.val < 2 ^ 128 := by
    have : x.val * y.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  change ((UScalar.cast .U128 x).bv * (UScalar.cast .U128 y).bv).toNat = x.val * y.val
  rw [BitVec.toNat_mul, h1, h2]
  change (x.val * y.val) % 2 ^ 128 = x.val * y.val
  exact Nat.mod_eq_of_lt hmul_lt

private theorem openssl_mul_loop0_spec (a b : Loose) (ha : FeLoose a) (hb : FeLoose b) :
    low.p448.openssl.mul_loop0 { start := 0#usize, «end» := 4#usize } a b
      (Array.repeat 4#usize 0#u64) (Array.repeat 4#usize 0#u64) (Array.repeat 4#usize 0#u64)
    ⦃ res =>
      (∀ i < 4, (res.1.val[i]!).val = (a.val[i]!).val + (a.val[i + 4]!).val) ∧
      (∀ i < 4, (res.2.1.val[i]!).val = (b.val[i]!).val + (b.val[i + 4]!).val) ∧
      (∀ i < 4, (res.2.2.val[i]!).val = (b.val[i]!).val + 2 * (b.val[i + 4]!).val) ⦄ := by
  unfold low.p448.openssl.mul_loop0
  apply loop.spec_decr_nat
    (inv := fun (st : core.ops.range.Range Usize × Std.Array U64 4#usize ×
        Std.Array U64 4#usize × Std.Array U64 4#usize) =>
      st.1.«end» = 4#usize ∧ st.1.start.val ≤ 4 ∧
      (∀ k < st.1.start.val, (st.2.1.val[k]!).val = (a.val[k]!).val + (a.val[k + 4]!).val) ∧
      (∀ k < st.1.start.val, (st.2.2.1.val[k]!).val = (b.val[k]!).val + (b.val[k + 4]!).val) ∧
      (∀ k < st.1.start.val, (st.2.2.2.val[k]!).val = (b.val[k]!).val + 2 * (b.val[k + 4]!).val))
    (measure := fun st => 4 - st.1.start.val)
  rotate_left 1
  · refine ⟨rfl, by decide, fun k hk => by simp at hk, fun k hk => by simp at hk, fun k hk => by simp at hk⟩
  · rintro ⟨iter, aa, bb, bbb⟩ ⟨hend, hle, haa, hbb, hbbb⟩
    dsimp only at hend hle haa hbb hbbb ⊢
    unfold low.p448.openssl.mul_loop0.body
    step with range_usize_next iter.start iter.«end» as ⟨o, iter1, hnext⟩
    rw [hend] at hnext
    by_cases hlt : iter.start.val < 4
    · simp only [UScalar.ofNatCore_val_eq, hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, hstart1, hend1⟩
      rw [ho]
      dsimp only
      have hi4 : iter.start.val + 4 < 8 := by omega
      have ha0 := ha iter.start.val (by omega)
      have ha4 := ha (iter.start.val + 4) hi4
      have hb0 := hb iter.start.val (by omega)
      have hb4 := hb (iter.start.val + 4) hi4
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      simp only [lift]
      step as ⟨a1, ha1⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨bb1, hbb1⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨a2, ha2⟩
      have hi1_v : i1.val = (a.val[iter.start.val]!).val := by
        rw [hi1, ← getElem!_pos _ _ (by rw [a.property]; simp [UScalar.ofNatCore_val_eq]; omega)]
      have hi3_v : i3.val = (a.val[iter.start.val + 4]!).val := by
        rw [hi3, ← getElem!_pos _ _ (by rw [a.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi2]
      have hi5_v : i5.val = (b.val[iter.start.val]!).val := by
        rw [hi5, ← getElem!_pos _ _ (by rw [b.property]; simp [UScalar.ofNatCore_val_eq]; omega)]
      have hi6_v : i6.val = (b.val[iter.start.val + 4]!).val := by
        rw [hi6, ← getElem!_pos _ _ (by rw [b.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi2]
      have hi9_v : i9.val = (b.val[iter.start.val + 4]!).val := by
        rw [hi9, ← getElem!_pos _ _ (by rw [b.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi2]
      have hw_aa : (core.num.U64.wrapping_add i1 i3).val = (a.val[iter.start.val]!).val + (a.val[iter.start.val + 4]!).val := by
        rw [u64_wadd_val, hi1_v, hi3_v, Nat.mod_eq_of_lt (by omega)]
      have hw_bb : (core.num.U64.wrapping_add i5 i6).val = (b.val[iter.start.val]!).val + (b.val[iter.start.val + 4]!).val := by
        rw [u64_wadd_val, hi5_v, hi6_v, Nat.mod_eq_of_lt (by omega)]
      have hi8_eq : i8.val = (b.val[iter.start.val]!).val + (b.val[iter.start.val + 4]!).val := by
        have hlen4 : iter.start.val < bb1.val.length := by rw [bb1.property]; simp [UScalar.ofNatCore_val_eq, hlt]
        have h1 : i8 = bb1.val[iter.start.val]! := by rw [hi8, ← getElem!_pos bb1.val iter.start.val hlen4]
        rw [h1, hbb1, array_set_getElem!_eq _ _ _ rfl (by simp [UScalar.ofNatCore_val_eq, hlt]), hw_bb]
      have hw_bbb : (core.num.U64.wrapping_add i8 i9).val = (b.val[iter.start.val]!).val + 2 * (b.val[iter.start.val + 4]!).val := by
        rw [u64_wadd_val, hi8_eq, hi9_v, Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨hend1, by omega, ?_, ?_, ?_, by omega⟩
      · intro k hk
        by_cases hkeq : k = iter.start.val
        · subst hkeq; rw [ha1, array_set_getElem!_eq _ _ _ rfl (by simp [UScalar.ofNatCore_val_eq, hlt]), hw_aa]
        · rw [ha1, array_set_getElem!_ne _ _ _ (Ne.symm hkeq)]; exact haa k (by omega)
      · intro k hk
        by_cases hkeq : k = iter.start.val
        · subst hkeq; rw [hbb1, array_set_getElem!_eq _ _ _ rfl (by simp [UScalar.ofNatCore_val_eq, hlt]), hw_bb]
        · rw [hbb1, array_set_getElem!_ne _ _ _ (Ne.symm hkeq)]; exact hbb k (by omega)
      · intro k hk
        by_cases hkeq : k = iter.start.val
        · subst hkeq; rw [ha2, array_set_getElem!_eq _ _ _ rfl (by simp [UScalar.ofNatCore_val_eq, hlt]), hw_bbb]
        · rw [ha2, array_set_getElem!_ne _ _ _ (Ne.symm hkeq)]; exact hbbb k (by omega)
    · simp only [UScalar.ofNatCore_val_eq, hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, _⟩
      rw [ho]
      simp only [WP.spec_ok]
      have h4 : iter.start.val = 4 := by omega
      rw [h4] at haa hbb hbbb
      exact ⟨haa, hbb, hbbb⟩

private theorem openssl_mul_loop1_loop0_spec
    (a b : Loose) (aa bb : Std.Array U64 4#usize) (i : Usize) (lo0 hi0 : U128)
    (hi_lt : i.val < 4)
    (ha : FeLoose a) (hb : FeLoose b)
    (haa : ∀ k < 4, (aa.val[k]!).val = (a.val[k]!).val + (a.val[k + 4]!).val)
    (hbb : ∀ k < 4, (bb.val[k]!).val = (b.val[k]!).val + (b.val[k + 4]!).val)
    (hlo0 : lo0.val < 2 ^ 65) (hhi0 : hi0.val < 2 ^ 65) :
    low.p448.openssl.mul_loop1_loop0 { start := 0#usize, «end» := i, exhausted := false }
      a b aa bb lo0 hi0 i 0#u128
    ⦃ res =>
      res.1.val = lo0.val + ∑ j ∈ Finset.range (i.val + 1), (a.val[j + 4]!).val * (b.val[i.val - j + 4]!).val ∧
      res.2.1.val = hi0.val + ∑ j ∈ Finset.range (i.val + 1), (aa.val[j]!).val * (bb.val[i.val - j]!).val ∧
      res.2.2.val = ∑ j ∈ Finset.range (i.val + 1), (a.val[j]!).val * (b.val[i.val - j]!).val ⦄ := by
  unfold low.p448.openssl.mul_loop1_loop0
  let stepBound : Nat := 36 * 2 ^ 112
  let P (k : Nat) (lo hi cross : U128) : Prop :=
    lo.val = lo0.val + ∑ j ∈ Finset.range k, (a.val[j + 4]!).val * (b.val[i.val - j + 4]!).val ∧
    hi.val = hi0.val + ∑ j ∈ Finset.range k, (aa.val[j]!).val * (bb.val[i.val - j]!).val ∧
    cross.val = ∑ j ∈ Finset.range k, (a.val[j]!).val * (b.val[i.val - j]!).val
  have hsum_bd : ∀ k ≤ i.val + 1,
      (∑ j ∈ Finset.range k, (a.val[j + 4]!).val * (b.val[i.val - j + 4]!).val ≤ k * (9 * 2 ^ 112)) ∧
      (∑ j ∈ Finset.range k, (aa.val[j]!).val * (bb.val[i.val - j]!).val ≤ k * (36 * 2 ^ 112)) ∧
      (∑ j ∈ Finset.range k, (a.val[j]!).val * (b.val[i.val - j]!).val ≤ k * (9 * 2 ^ 112)) := by
    intro k hk
    refine ⟨?_, ?_, ?_⟩
    · calc ∑ j ∈ Finset.range k, (a.val[j + 4]!).val * (b.val[i.val - j + 4]!).val
          ≤ ∑ _j ∈ Finset.range k, (3 * 2 ^ 56) * (3 * 2 ^ 56) := Finset.sum_le_sum fun j hj => by
            have hj' : j < 4 := by simp at hj; omega
            exact Nat.mul_le_mul (ha (j + 4) (by omega)) (hb (i.val - j + 4) (by omega))
        _ = k * (9 * 2 ^ 112) := by simp
    · calc ∑ j ∈ Finset.range k, (aa.val[j]!).val * (bb.val[i.val - j]!).val
          ≤ ∑ _j ∈ Finset.range k, (6 * 2 ^ 56) * (6 * 2 ^ 56) := Finset.sum_le_sum fun j hj => by
            have hj' : j < 4 := by simp at hj; omega
            have h1 : (aa.val[j]!).val ≤ 6 * 2 ^ 56 := by
              rw [haa j hj']; have := ha j (by omega); have := ha (j + 4) (by omega); omega
            have h2 : (bb.val[i.val - j]!).val ≤ 6 * 2 ^ 56 := by
              rw [hbb (i.val - j) (by omega)]; have := hb (i.val - j) (by omega); have := hb (i.val - j + 4) (by omega); omega
            exact Nat.mul_le_mul h1 h2
        _ = k * (36 * 2 ^ 112) := by simp
    · calc ∑ j ∈ Finset.range k, (a.val[j]!).val * (b.val[i.val - j]!).val
          ≤ ∑ _j ∈ Finset.range k, (3 * 2 ^ 56) * (3 * 2 ^ 56) := Finset.sum_le_sum fun j hj => by
            have hj' : j < 4 := by simp at hj; omega
            exact Nat.mul_le_mul (ha j (by omega)) (hb (i.val - j) (by omega))
        _ = k * (9 * 2 ^ 112) := by simp
  apply loop.spec_decr_nat
    (inv := fun st =>
      if st.1.exhausted = false then
        st.1.«end» = i ∧ st.1.start.val ≤ i.val ∧ P st.1.start.val st.2.1 st.2.2.1 st.2.2.2
      else
        P (i.val + 1) st.2.1 st.2.2.1 st.2.2.2)
    (measure := fun st => if st.1.exhausted = false then (i.val + 1 - st.1.start.val) else 0)
  rotate_left 1
  · simp [P]
  · rintro ⟨iter, lo, hi, cross⟩ hinv
    dsimp only at hinv ⊢
    unfold low.p448.openssl.mul_loop1_loop0.body
    step with range_incl_next iter.start iter.«end» iter.exhausted as ⟨o, iter1, hnext⟩
    by_cases hexh : iter.exhausted = false
    · simp only [hexh, ↓reduceIte] at hinv
      rcases hinv with ⟨hend, hle, hlo, hhi, hcross⟩
      rw [hend] at hnext
      simp only [hexh, hle, and_self, ↓reduceIte] at hnext
      rcases hnext with ⟨rfl, hstep⟩
      dsimp only
      have hj4 : iter.start.val < 4 := by omega
      have himj4 : i.val - iter.start.val < 4 := by omega
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with openssl_wide_spec i1 i3 as ⟨i4, hi4⟩
      simp only [lift]
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step with openssl_wide_spec i5 i6 as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      step as ⟨i11, hi11⟩
      step with openssl_wide_spec i9 i11 as ⟨i12, hi12⟩
      have hbd := hsum_bd (iter.start.val + 1) (by omega)
      have hbd_lo := hbd.1; have hbd_hi := hbd.2.1; have hbd_cr := hbd.2.2
      have hi1_v : i1.val = (a.val[iter.start.val]!).val := by
        rw [hi1, ← getElem!_pos _ _ (by rw [a.property]; simp [UScalar.ofNatCore_val_eq]; omega)]
      have hi3_v : i3.val = (b.val[i.val - iter.start.val]!).val := by
        rw [hi3, ← getElem!_pos _ _ (by rw [b.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi2]
      have hi5_v : i5.val = (aa.val[iter.start.val]!).val := by
        rw [hi5, ← getElem!_pos _ _ (by rw [aa.property]; simp [UScalar.ofNatCore_val_eq]; omega)]
      have hi6_v : i6.val = (bb.val[i.val - iter.start.val]!).val := by
        rw [hi6, ← getElem!_pos _ _ (by rw [bb.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi2]
      have hi9_v : i9.val = (a.val[iter.start.val + 4]!).val := by
        rw [hi9, ← getElem!_pos _ _ (by rw [a.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi8]
      have hi11_v : i11.val = (b.val[i.val - iter.start.val + 4]!).val := by
        rw [hi11, ← getElem!_pos _ _ (by rw [b.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi10, hi2]
      have h_cr : (core.num.U128.wrapping_add cross i4).val =
          ∑ j ∈ Finset.range (iter.start.val + 1), (a.val[j]!).val * (b.val[i.val - j]!).val := by
        rw [Finset.sum_range_succ, u128_wadd_val, hcross, hi4, hi1_v, hi3_v, Nat.mod_eq_of_lt]
        rw [← Finset.sum_range_succ]; omega
      have h_hi : (core.num.U128.wrapping_add hi i7).val =
          hi0.val + ∑ j ∈ Finset.range (iter.start.val + 1), (aa.val[j]!).val * (bb.val[i.val - j]!).val := by
        rw [Finset.sum_range_succ, u128_wadd_val, hhi, hi7, hi5_v, hi6_v, Nat.mod_eq_of_lt]
        · omega
        · rw [Nat.add_assoc, ← Finset.sum_range_succ]; omega
      have h_lo : (core.num.U128.wrapping_add lo i12).val =
          lo0.val + ∑ j ∈ Finset.range (iter.start.val + 1), (a.val[j + 4]!).val * (b.val[i.val - j + 4]!).val := by
        rw [Finset.sum_range_succ, u128_wadd_val, hlo, hi12, hi9_v, hi11_v, Nat.mod_eq_of_lt]
        · omega
        · rw [Nat.add_assoc, ← Finset.sum_range_succ]; omega
      by_cases hlt : iter.start.val < i.val
      · simp only [hlt, ↓reduceIte] at hstep
        rcases hstep with ⟨hs1, he1, hex1⟩
        refine ⟨?_, ?_⟩
        · simp only [hex1, ↓reduceIte]
          exact ⟨he1, by omega, by rw [hs1]; exact ⟨h_lo, h_hi, h_cr⟩⟩
        · simp only [hexh, hex1, ↓reduceIte]; omega
      · simp only [hlt, ↓reduceIte] at hstep
        have heq : iter.start.val = i.val := by omega
        refine ⟨?_, ?_⟩
        · simp only [hstep, Bool.true_eq_false, ↓reduceIte]
          rw [← heq]; exact ⟨h_lo, h_hi, h_cr⟩
        · simp only [hexh, hstep, Bool.true_eq_false, ↓reduceIte]; omega
    · have hexh_t : iter.exhausted = true := by cases hx : iter.exhausted <;> simp_all
      simp only [hexh_t, Bool.true_eq_false, ↓reduceIte] at hinv
      simp only [hexh_t, Bool.true_eq_false, false_and, ↓reduceIte] at hnext
      rw [hnext]; simp only [WP.spec_ok]; exact hinv

private theorem openssl_mul_loop1_loop1_spec
    (a b : Loose) (aa bb bbb : Std.Array U64 4#usize) (i start : Usize) (lo0 hi0 cross0 : U128)
    (hi_lt : i.val < 4) (hstart : start.val = i.val + 1)
    (ha : FeLoose a) (hb : FeLoose b)
    (haa : ∀ k < 4, (aa.val[k]!).val = (a.val[k]!).val + (a.val[k + 4]!).val)
    (hbb : ∀ k < 4, (bb.val[k]!).val = (b.val[k]!).val + (b.val[k + 4]!).val)
    (hbbb : ∀ k < 4, (bbb.val[k]!).val = (b.val[k]!).val + 2 * (b.val[k + 4]!).val)
    (hlo0 : lo0.val ≤ 2 ^ 65 + 4 * 9 * 2 ^ 112)
    (hhi0 : hi0.val ≤ 2 ^ 65 + 4 * 36 * 2 ^ 112)
    (hcr0 : cross0.val ≤ 4 * 9 * 2 ^ 112) :
    low.p448.openssl.mul_loop1_loop1 { start := start, «end» := 4#usize }
      a b aa bb bbb lo0 hi0 i cross0
    ⦃ res =>
      res.1.val = lo0.val + ∑ j ∈ Finset.Ico (i.val + 1) 4, (a.val[j + 4]!).val * (bb.val[i.val + 4 - j]!).val ∧
      res.2.1.val = hi0.val + ∑ j ∈ Finset.Ico (i.val + 1) 4, (aa.val[j]!).val * (bbb.val[i.val + 4 - j]!).val ∧
      res.2.2.val = cross0.val + ∑ j ∈ Finset.Ico (i.val + 1) 4, (a.val[j]!).val * (b.val[i.val + 8 - j]!).val ⦄ := by
  unfold low.p448.openssl.mul_loop1_loop1
  have hsum_bd : ∀ k, i.val + 1 ≤ k → k ≤ 4 →
      (∑ j ∈ Finset.Ico (i.val + 1) k, (a.val[j + 4]!).val * (bb.val[i.val + 4 - j]!).val ≤ (k - (i.val + 1)) * (18 * 2 ^ 112)) ∧
      (∑ j ∈ Finset.Ico (i.val + 1) k, (aa.val[j]!).val * (bbb.val[i.val + 4 - j]!).val ≤ (k - (i.val + 1)) * (54 * 2 ^ 112)) ∧
      (∑ j ∈ Finset.Ico (i.val + 1) k, (a.val[j]!).val * (b.val[i.val + 8 - j]!).val ≤ (k - (i.val + 1)) * (9 * 2 ^ 112)) := by
    intro k hk1 hk2
    refine ⟨?_, ?_, ?_⟩
    · calc ∑ j ∈ Finset.Ico (i.val + 1) k, (a.val[j + 4]!).val * (bb.val[i.val + 4 - j]!).val
          ≤ ∑ _j ∈ Finset.Ico (i.val + 1) k, (3 * 2 ^ 56) * (6 * 2 ^ 56) := Finset.sum_le_sum fun j hj => by
            simp only [Finset.mem_Ico] at hj
            have h1 := ha (j + 4) (by omega)
            have h2 : (bb.val[i.val + 4 - j]!).val ≤ 6 * 2 ^ 56 := by
              rw [hbb (i.val + 4 - j) (by omega)]
              have := hb (i.val + 4 - j) (by omega); have := hb (i.val + 4 - j + 4) (by omega); omega
            exact Nat.mul_le_mul h1 h2
        _ = (k - (i.val + 1)) * (18 * 2 ^ 112) := by simp
    · calc ∑ j ∈ Finset.Ico (i.val + 1) k, (aa.val[j]!).val * (bbb.val[i.val + 4 - j]!).val
          ≤ ∑ _j ∈ Finset.Ico (i.val + 1) k, (6 * 2 ^ 56) * (9 * 2 ^ 56) := Finset.sum_le_sum fun j hj => by
            simp only [Finset.mem_Ico] at hj
            have h1 : (aa.val[j]!).val ≤ 6 * 2 ^ 56 := by
              rw [haa j (by omega)]; have := ha j (by omega); have := ha (j + 4) (by omega); omega
            have h2 : (bbb.val[i.val + 4 - j]!).val ≤ 9 * 2 ^ 56 := by
              rw [hbbb (i.val + 4 - j) (by omega)]
              have := hb (i.val + 4 - j) (by omega); have := hb (i.val + 4 - j + 4) (by omega); omega
            exact Nat.mul_le_mul h1 h2
        _ = (k - (i.val + 1)) * (54 * 2 ^ 112) := by simp
    · calc ∑ j ∈ Finset.Ico (i.val + 1) k, (a.val[j]!).val * (b.val[i.val + 8 - j]!).val
          ≤ ∑ _j ∈ Finset.Ico (i.val + 1) k, (3 * 2 ^ 56) * (3 * 2 ^ 56) := Finset.sum_le_sum fun j hj => by
            simp only [Finset.mem_Ico] at hj
            exact Nat.mul_le_mul (ha j (by omega)) (hb (i.val + 8 - j) (by omega))
        _ = (k - (i.val + 1)) * (9 * 2 ^ 112) := by simp
  apply loop.spec_decr_nat
    (inv := fun st =>
      st.1.«end» = 4#usize ∧ i.val + 1 ≤ st.1.start.val ∧ st.1.start.val ≤ 4 ∧
      st.2.1.val = lo0.val + ∑ j ∈ Finset.Ico (i.val + 1) st.1.start.val, (a.val[j + 4]!).val * (bb.val[i.val + 4 - j]!).val ∧
      st.2.2.1.val = hi0.val + ∑ j ∈ Finset.Ico (i.val + 1) st.1.start.val, (aa.val[j]!).val * (bbb.val[i.val + 4 - j]!).val ∧
      st.2.2.2.val = cross0.val + ∑ j ∈ Finset.Ico (i.val + 1) st.1.start.val, (a.val[j]!).val * (b.val[i.val + 8 - j]!).val)
    (measure := fun st => 4 - st.1.start.val)
  rotate_left 1
  · dsimp only
    refine ⟨rfl, by omega, by omega, by rw [hstart]; simp, by rw [hstart]; simp, by rw [hstart]; simp⟩
  · rintro ⟨iter, lo, hi, cross⟩ ⟨hend, hge, hle, hlo, hhi, hcr⟩
    dsimp only at hend hge hle hlo hhi hcr ⊢
    unfold low.p448.openssl.mul_loop1_loop1.body
    step with range_usize_next iter.start iter.«end» as ⟨o, iter1, hnext⟩
    rw [hend] at hnext
    by_cases hlt : iter.start.val < 4
    · simp only [UScalar.ofNatCore_val_eq, hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, hstart1, hend1⟩
      rw [ho]
      dsimp only
      simp only [lift]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step with openssl_wide_spec i1 i4 as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step with openssl_wide_spec i6 i9 as ⟨i10, hi10⟩
      step as ⟨i11, hi11⟩
      step as ⟨i12, hi12⟩
      step as ⟨i13, hi13⟩
      step as ⟨i14, hi14⟩
      step with openssl_wide_spec i12 i14 as ⟨i15, hi15⟩
      have hbd := hsum_bd (iter.start.val + 1) (by omega) (by omega)
      have hico : Finset.Ico (i.val + 1) (iter.start.val + 1) =
          insert iter.start.val (Finset.Ico (i.val + 1) iter.start.val) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : iter.start.val ∉ Finset.Ico (i.val + 1) iter.start.val := by simp
      have hi1_v : i1.val = (a.val[iter.start.val]!).val := by
        rw [hi1, ← getElem!_pos _ _ (by rw [a.property]; simp [UScalar.ofNatCore_val_eq]; omega)]
      have hi4_v : i4.val = (b.val[i.val + 8 - iter.start.val]!).val := by
        rw [hi4, ← getElem!_pos _ _ (by rw [b.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi3, hi2]
      have hi6_v : i6.val = (aa.val[iter.start.val]!).val := by
        rw [hi6, ← getElem!_pos _ _ (by rw [aa.property]; simp [UScalar.ofNatCore_val_eq]; omega)]
      have hi9_v : i9.val = (bbb.val[i.val + 4 - iter.start.val]!).val := by
        rw [hi9, ← getElem!_pos _ _ (by rw [bbb.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi8, hi7]
      have hi12_v : i12.val = (a.val[iter.start.val + 4]!).val := by
        rw [hi12, ← getElem!_pos _ _ (by rw [a.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi11]
      have hi14_v : i14.val = (bb.val[i.val + 4 - iter.start.val]!).val := by
        rw [hi14, ← getElem!_pos _ _ (by rw [bb.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi13, hi7]
      have h_cr : (core.num.U128.wrapping_add cross i5).val =
          cross0.val + ∑ j ∈ Finset.Ico (i.val + 1) (iter.start.val + 1), (a.val[j]!).val * (b.val[i.val + 8 - j]!).val := by
        rw [hico, Finset.sum_insert hnotmem, u128_wadd_val, hcr, hi5, hi1_v, hi4_v, Nat.mod_eq_of_lt]
        · omega
        · have hbd3 := hbd.2.2; rw [hico, Finset.sum_insert hnotmem] at hbd3; omega
      have h_hi : (core.num.U128.wrapping_add hi i10).val =
          hi0.val + ∑ j ∈ Finset.Ico (i.val + 1) (iter.start.val + 1), (aa.val[j]!).val * (bbb.val[i.val + 4 - j]!).val := by
        rw [hico, Finset.sum_insert hnotmem, u128_wadd_val, hhi, hi10, hi6_v, hi9_v, Nat.mod_eq_of_lt]
        · omega
        · have hbd2 := hbd.2.1; rw [hico, Finset.sum_insert hnotmem] at hbd2; omega
      have h_lo : (core.num.U128.wrapping_add lo i15).val =
          lo0.val + ∑ j ∈ Finset.Ico (i.val + 1) (iter.start.val + 1), (a.val[j + 4]!).val * (bb.val[i.val + 4 - j]!).val := by
        rw [hico, Finset.sum_insert hnotmem, u128_wadd_val, hlo, hi15, hi12_v, hi14_v, Nat.mod_eq_of_lt]
        · omega
        · have hbd1 := hbd.1; rw [hico, Finset.sum_insert hnotmem] at hbd1; omega
      refine ⟨hend1, by omega, by omega, ?_, ?_, ?_, by omega⟩
      · rw [hstart1]; exact h_lo
      · rw [hstart1]; exact h_hi
      · rw [hstart1]; exact h_cr
    · simp only [UScalar.ofNatCore_val_eq, hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, _⟩
      rw [ho]
      simp only [WP.spec_ok]
      have h4 : iter.start.val = 4 := by omega
      rw [h4] at hlo hhi hcr
      exact ⟨hlo, hhi, hcr⟩

/-- Algebraic per-limb terms of `openssl::mul` at index `i ∈ {0, 1, 2, 3}`. -/
private def mulLoTerm (a b : Loose) (i : Nat) : Nat :=
  (∑ j ∈ Finset.range (i + 1), (a.val[j + 4]!).val * (b.val[i - j + 4]!).val) +
  (∑ j ∈ Finset.Ico (i + 1) 4, (a.val[j + 4]!).val * ((b.val[i + 4 - j]!).val + (b.val[i + 4 - j + 4]!).val)) +
  ((∑ j ∈ Finset.range (i + 1), (a.val[j]!).val * (b.val[i - j]!).val) +
   (∑ j ∈ Finset.Ico (i + 1) 4, (a.val[j]!).val * (b.val[i + 8 - j]!).val))

private def mulHiTerm (a b : Loose) (i : Nat) : Nat :=
  (∑ j ∈ Finset.range (i + 1),
      (((a.val[j]!).val + (a.val[j + 4]!).val) * ((b.val[i - j]!).val + (b.val[i - j + 4]!).val) -
      (a.val[j]!).val * (b.val[i - j]!).val)) +
  (∑ j ∈ Finset.Ico (i + 1) 4,
      (((a.val[j]!).val + (a.val[j + 4]!).val) * ((b.val[i + 4 - j]!).val + 2 * (b.val[i + 4 - j + 4]!).val) -
      (a.val[j]!).val * (b.val[i + 8 - j]!).val))

private theorem openssl_mul_poly_zmod (a b : Loose) :
    (∑ i ∈ Finset.range 4, R56 ^ i * (mulLoTerm a b i : ZMod p448)) +
    R56 ^ 4 * (∑ i ∈ Finset.range 4, R56 ^ i * (mulHiTerm a b i : ZMod p448)) =
    feVal a * feVal b := by
  rw [feVal_expand a, feVal_expand b]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mulLoTerm, mulHiTerm,
    Finset.Ico_eq_empty_of_le (by omega : 4 ≤ 4)]
  simp only [show Finset.Ico 1 4 = {1, 2, 3} by decide,
             show Finset.Ico 2 4 = {2, 3} by decide,
             show Finset.Ico 3 4 = {3} by decide,
             Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
             Finset.sum_empty, Nat.reduceEqDiff, or_self,
             not_false_eq_true, add_zero]
  -- Simplify Nat subtractions inside `mulHiTerm` (each term is manifestly ≥ 0).
  have hsub1 : ∀ x y z w : Nat, ((x + y) * (z + w) - x * z : Nat) = x * w + y * z + y * w := by
    intro x y z w; zify [Nat.mul_le_mul (Nat.le_add_right x y) (Nat.le_add_right z w)]; ring
  have hsub2 : ∀ x y z w : Nat, ((x + y) * (z + 2 * w) - x * w : Nat) = x * z + x * w + y * z + 2 * y * w := by
    intro x y z w
    have hle : x * w ≤ (x + y) * (z + 2 * w) := Nat.mul_le_mul (Nat.le_add_right x y) (by omega)
    zify [hle]; ring
  simp only [Nat.reduceSub, Nat.reduceAdd, hsub1, hsub2]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h8 : R56 ^ 8 = R56 ^ 4 + 1 := R56_eight
  linear_combination
    ((a.val[1]!.val : ZMod p448) * (b.val[7]!.val : ZMod p448) +
     (a.val[2]!.val : ZMod p448) * (b.val[6]!.val : ZMod p448) +
     (a.val[3]!.val : ZMod p448) * (b.val[5]!.val : ZMod p448) +
     (a.val[4]!.val : ZMod p448) * (b.val[4]!.val : ZMod p448) +
     (a.val[5]!.val : ZMod p448) * (b.val[3]!.val : ZMod p448) +
     (a.val[6]!.val : ZMod p448) * (b.val[2]!.val : ZMod p448) +
     (a.val[7]!.val : ZMod p448) * (b.val[1]!.val : ZMod p448)) * (-h8) +
    ((a.val[2]!.val : ZMod p448) * (b.val[7]!.val : ZMod p448) +
     (a.val[3]!.val : ZMod p448) * (b.val[6]!.val : ZMod p448) +
     (a.val[4]!.val : ZMod p448) * (b.val[5]!.val : ZMod p448) +
     (a.val[5]!.val : ZMod p448) * (b.val[4]!.val : ZMod p448) +
     (a.val[6]!.val : ZMod p448) * (b.val[3]!.val : ZMod p448) +
     (a.val[7]!.val : ZMod p448) * (b.val[2]!.val : ZMod p448)) * (-(R56 * h8)) +
    ((a.val[3]!.val : ZMod p448) * (b.val[7]!.val : ZMod p448) +
     (a.val[4]!.val : ZMod p448) * (b.val[6]!.val : ZMod p448) +
     (a.val[5]!.val : ZMod p448) * (b.val[5]!.val : ZMod p448) +
     (a.val[6]!.val : ZMod p448) * (b.val[4]!.val : ZMod p448) +
     (a.val[7]!.val : ZMod p448) * (b.val[3]!.val : ZMod p448)) * (-(R56 ^ 2 * h8)) +
    ((a.val[4]!.val : ZMod p448) * (b.val[7]!.val : ZMod p448) +
     (a.val[5]!.val : ZMod p448) * (b.val[6]!.val : ZMod p448) +
     (a.val[6]!.val : ZMod p448) * (b.val[5]!.val : ZMod p448) +
     (a.val[7]!.val : ZMod p448) * (b.val[4]!.val : ZMod p448)) * (-(R56 ^ 3 * h8)) +
    ((a.val[5]!.val : ZMod p448) * (b.val[7]!.val : ZMod p448) +
     (a.val[6]!.val : ZMod p448) * (b.val[6]!.val : ZMod p448) +
     (a.val[7]!.val : ZMod p448) * (b.val[5]!.val : ZMod p448)) * (-(R56 ^ 4 * h8 + h8)) +
    ((a.val[6]!.val : ZMod p448) * (b.val[7]!.val : ZMod p448) +
     (a.val[7]!.val : ZMod p448) * (b.val[6]!.val : ZMod p448)) * (-(R56 ^ 5 * h8 + R56 * h8)) +
    ((a.val[7]!.val : ZMod p448) * (b.val[7]!.val : ZMod p448)) * (-(R56 ^ 6 * h8 + R56 ^ 2 * h8))

private theorem openssl_mul_loop1_spec (a b : Loose) (aa bb bbb : Std.Array U64 4#usize)
    (ha : FeLoose a) (hb : FeLoose b)
    (haa : ∀ k < 4, (aa.val[k]!).val = (a.val[k]!).val + (a.val[k + 4]!).val)
    (hbb : ∀ k < 4, (bb.val[k]!).val = (b.val[k]!).val + (b.val[k + 4]!).val)
    (hbbb : ∀ k < 4, (bbb.val[k]!).val = (b.val[k]!).val + 2 * (b.val[k + 4]!).val) :
    low.p448.openssl.mul_loop1 { start := 0#usize, «end» := 4#usize } a b
      (Array.repeat 8#usize 0#u64) aa bb bbb 0#u128 0#u128
    ⦃ res =>
      FeStrict res.1 ∧
      res.2.1.val < 100 * 2 ^ 56 ∧
      res.2.2.val < 200 * 2 ^ 56 ∧
      (∑ i ∈ Finset.range 4, R56 ^ i * ((res.1.val[i]!).val : ZMod p448)) +
        R56 ^ 4 * (res.2.1.val : ZMod p448) =
        ∑ i ∈ Finset.range 4, R56 ^ i * (mulLoTerm a b i : ZMod p448) ∧
      (∑ i ∈ Finset.range 4, R56 ^ i * ((res.1.val[i + 4]!).val : ZMod p448)) +
        R56 ^ 4 * (res.2.2.val : ZMod p448) =
        ∑ i ∈ Finset.range 4, R56 ^ i * (mulHiTerm a b i : ZMod p448) ⦄ := by
  unfold low.p448.openssl.mul_loop1
  apply loop.spec_decr_nat
    (inv := fun st =>
      st.1.«end» = 4#usize ∧ st.1.start.val ≤ 4 ∧
      FeStrict st.2.1 ∧
      st.2.2.1.val < 100 * 2 ^ 56 ∧
      st.2.2.2.val < 200 * 2 ^ 56 ∧
      (∑ k ∈ Finset.range st.1.start.val, R56 ^ k * ((st.2.1.val[k]!).val : ZMod p448)) +
        R56 ^ st.1.start.val * (st.2.2.1.val : ZMod p448) =
        ∑ k ∈ Finset.range st.1.start.val, R56 ^ k * (mulLoTerm a b k : ZMod p448) ∧
      (∑ k ∈ Finset.range st.1.start.val, R56 ^ k * ((st.2.1.val[k + 4]!).val : ZMod p448)) +
        R56 ^ st.1.start.val * (st.2.2.2.val : ZMod p448) =
        ∑ k ∈ Finset.range st.1.start.val, R56 ^ k * (mulHiTerm a b k : ZMod p448))
    (measure := fun st => 4 - st.1.start.val)
  rotate_left 1
  · refine ⟨rfl, by decide, fun i hi => by interval_cases i <;> decide,
      by decide, by decide, by simp, by simp⟩
  · rintro ⟨iter, c, lo, hi⟩ ⟨hend, hle, hc_st, hlo_bd, hhi_bd, hlo_eq, hhi_eq⟩
    dsimp only at hend hle hc_st hlo_bd hhi_bd hlo_eq hhi_eq ⊢
    unfold low.p448.openssl.mul_loop1.body
    step with range_usize_next iter.start iter.«end» as ⟨o, iter1, hnext⟩
    rw [hend] at hnext
    by_cases hlt : iter.start.val < 4
    · simp only [UScalar.ofNatCore_val_eq, hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, hstart1, hend1⟩
      rw [ho]
      dsimp only
      unfold core.ops.range.RangeInclusive.new
      step with openssl_mul_loop1_loop0_spec a b aa bb iter.start lo hi hlt ha hb haa hbb
        (by omega) (by omega) as ⟨lo1, hi1, cross, hlo1, hhi1, hcr1⟩
      step as ⟨i1, hi1_u⟩
      have hlo1_bd : lo1.val ≤ 2 ^ 65 + 4 * 9 * 2 ^ 112 := by
        rw [hlo1]
        have hs : ∑ j ∈ Finset.range (iter.start.val + 1), (a.val[j + 4]!).val * (b.val[iter.start.val - j + 4]!).val ≤
            (iter.start.val + 1) * (9 * 2 ^ 112) := by
          calc _ ≤ ∑ _j ∈ Finset.range (iter.start.val + 1), (3 * 2 ^ 56) * (3 * 2 ^ 56) :=
                Finset.sum_le_sum fun j hj => by
                  simp at hj; exact Nat.mul_le_mul (ha (j + 4) (by omega)) (hb (iter.start.val - j + 4) (by omega))
            _ = _ := by simp
        omega
      have hhi1_bd : hi1.val ≤ 2 ^ 65 + 4 * 36 * 2 ^ 112 := by
        rw [hhi1]
        have hs : ∑ j ∈ Finset.range (iter.start.val + 1), (aa.val[j]!).val * (bb.val[iter.start.val - j]!).val ≤
            (iter.start.val + 1) * (36 * 2 ^ 112) := by
          calc _ ≤ ∑ _j ∈ Finset.range (iter.start.val + 1), (6 * 2 ^ 56) * (6 * 2 ^ 56) :=
                Finset.sum_le_sum fun j hj => by
                  simp at hj
                  have h1 : (aa.val[j]!).val ≤ 6 * 2 ^ 56 := by
                    rw [haa j (by omega)]; have := ha j (by omega); have := ha (j + 4) (by omega); omega
                  have h2 : (bb.val[iter.start.val - j]!).val ≤ 6 * 2 ^ 56 := by
                    rw [hbb (iter.start.val - j) (by omega)]; have := hb (iter.start.val - j) (by omega); have := hb (iter.start.val - j + 4) (by omega); omega
                  exact Nat.mul_le_mul h1 h2
            _ = _ := by simp
        omega
      have hcr1_bd : cross.val ≤ 4 * 9 * 2 ^ 112 := by
        rw [hcr1]
        have hs : ∑ j ∈ Finset.range (iter.start.val + 1), (a.val[j]!).val * (b.val[iter.start.val - j]!).val ≤
            (iter.start.val + 1) * (9 * 2 ^ 112) := by
          calc _ ≤ ∑ _j ∈ Finset.range (iter.start.val + 1), (3 * 2 ^ 56) * (3 * 2 ^ 56) :=
                Finset.sum_le_sum fun j hj => by
                  simp at hj; exact Nat.mul_le_mul (ha j (by omega)) (hb (iter.start.val - j) (by omega))
            _ = _ := by simp
        have hs' : (iter.start.val + 1) * (9 * 2 ^ 112) ≤ 4 * (9 * 2 ^ 112) :=
          Nat.mul_le_mul_right _ (by omega)
        exact le_trans hs (by simpa [Nat.mul_assoc] using hs')
      apply WP.spec_bind (openssl_mul_loop1_loop1_spec a b aa bb bbb iter.start i1 lo1 hi1 cross hlt hi1_u ha hb
        haa hbb hbbb hlo1_bd hhi1_bd hcr1_bd)
      rintro ⟨lo2, hi2, cross1⟩ ⟨hlo2, hhi2, hcr2⟩
      simp only [lift]
      step with openssl_MASK_spec as ⟨mask, hmask⟩
      step as ⟨c1, hc1⟩
      step as ⟨i6, hi6⟩
      step as ⟨a1, ha1⟩
      step as ⟨lo4, hlo4⟩
      step as ⟨hi4, hhi4⟩
      -- Show `lo3 = lo + mulLoTerm` and `hi3 = hi + mulHiTerm` without overflow/underflow.
      have hlo_term_bd : mulLoTerm a b iter.start.val ≤ 99 * 2 ^ 112 := by
        unfold mulLoTerm
        have s1 : ∑ j ∈ Finset.range (iter.start.val + 1), (a.val[j + 4]!).val * (b.val[iter.start.val - j + 4]!).val ≤ (iter.start.val + 1) * (9 * 2 ^ 112) := by
          calc _ ≤ ∑ _j ∈ Finset.range (iter.start.val + 1), (3 * 2 ^ 56) * (3 * 2 ^ 56) :=
                Finset.sum_le_sum fun j hj => by simp at hj; exact Nat.mul_le_mul (ha (j + 4) (by omega)) (hb (iter.start.val - j + 4) (by omega))
            _ = _ := by simp
        have s2 : ∑ j ∈ Finset.Ico (iter.start.val + 1) 4, (a.val[j + 4]!).val * ((b.val[iter.start.val + 4 - j]!).val + (b.val[iter.start.val + 4 - j + 4]!).val) ≤ (4 - (iter.start.val + 1)) * (18 * 2 ^ 112) := by
          calc _ ≤ ∑ _j ∈ Finset.Ico (iter.start.val + 1) 4, (3 * 2 ^ 56) * (6 * 2 ^ 56) :=
                Finset.sum_le_sum fun j hj => by
                  simp only [Finset.mem_Ico] at hj
                  have := hb (iter.start.val + 4 - j) (by omega); have := hb (iter.start.val + 4 - j + 4) (by omega)
                  exact Nat.mul_le_mul (ha (j + 4) (by omega)) (by omega)
            _ = _ := by simp
        have s3 : ∑ j ∈ Finset.range (iter.start.val + 1), (a.val[j]!).val * (b.val[iter.start.val - j]!).val ≤ (iter.start.val + 1) * (9 * 2 ^ 112) := by
          calc _ ≤ ∑ _j ∈ Finset.range (iter.start.val + 1), (3 * 2 ^ 56) * (3 * 2 ^ 56) :=
                Finset.sum_le_sum fun j hj => by simp at hj; exact Nat.mul_le_mul (ha j (by omega)) (hb (iter.start.val - j) (by omega))
            _ = _ := by simp
        have s4 : ∑ j ∈ Finset.Ico (iter.start.val + 1) 4, (a.val[j]!).val * (b.val[iter.start.val + 8 - j]!).val ≤ (4 - (iter.start.val + 1)) * (9 * 2 ^ 112) := by
          calc _ ≤ ∑ _j ∈ Finset.Ico (iter.start.val + 1) 4, (3 * 2 ^ 56) * (3 * 2 ^ 56) :=
                Finset.sum_le_sum fun j hj => by simp only [Finset.mem_Ico] at hj; exact Nat.mul_le_mul (ha j (by omega)) (hb (iter.start.val + 8 - j) (by omega))
            _ = _ := by simp
        omega
      have hhi_term_bd : mulHiTerm a b iter.start.val ≤ 198 * 2 ^ 112 := by
        unfold mulHiTerm
        have s1 : ∑ j ∈ Finset.range (iter.start.val + 1),
            (((a.val[j]!).val + (a.val[j + 4]!).val) * ((b.val[iter.start.val - j]!).val + (b.val[iter.start.val - j + 4]!).val) -
             (a.val[j]!).val * (b.val[iter.start.val - j]!).val) ≤ (iter.start.val + 1) * (36 * 2 ^ 112) := by
          calc _ ≤ ∑ _j ∈ Finset.range (iter.start.val + 1), (6 * 2 ^ 56) * (6 * 2 ^ 56) :=
                Finset.sum_le_sum fun j hj => by
                  simp at hj
                  have := ha j (by omega); have := ha (j + 4) (by omega)
                  have := hb (iter.start.val - j) (by omega); have := hb (iter.start.val - j + 4) (by omega)
                  have hm := Nat.mul_le_mul (show (a.val[j]!).val + (a.val[j + 4]!).val ≤ 6 * 2 ^ 56 by omega)
                    (show (b.val[iter.start.val - j]!).val + (b.val[iter.start.val - j + 4]!).val ≤ 6 * 2 ^ 56 by omega)
                  omega
            _ = _ := by simp
        have s2 : ∑ j ∈ Finset.Ico (iter.start.val + 1) 4,
            (((a.val[j]!).val + (a.val[j + 4]!).val) * ((b.val[iter.start.val + 4 - j]!).val + 2 * (b.val[iter.start.val + 4 - j + 4]!).val) -
             (a.val[j]!).val * (b.val[iter.start.val + 8 - j]!).val) ≤ (4 - (iter.start.val + 1)) * (54 * 2 ^ 112) := by
          calc _ ≤ ∑ _j ∈ Finset.Ico (iter.start.val + 1) 4, (6 * 2 ^ 56) * (9 * 2 ^ 56) :=
                Finset.sum_le_sum fun j hj => by
                  simp only [Finset.mem_Ico] at hj
                  have := ha j (by omega); have := ha (j + 4) (by omega)
                  have := hb (iter.start.val + 4 - j) (by omega); have := hb (iter.start.val + 4 - j + 4) (by omega)
                  have hm := Nat.mul_le_mul (show (a.val[j]!).val + (a.val[j + 4]!).val ≤ 6 * 2 ^ 56 by omega)
                    (show (b.val[iter.start.val + 4 - j]!).val + 2 * (b.val[iter.start.val + 4 - j + 4]!).val ≤ 9 * 2 ^ 56 by omega)
                  omega
            _ = _ := by simp
        omega
      have hlo3_eq : (core.num.U128.wrapping_add lo2 cross1).val = lo.val + mulLoTerm a b iter.start.val := by
        have hsum_eq : lo2.val + cross1.val = lo.val + mulLoTerm a b iter.start.val := by
          rw [hlo2, hlo1, hcr2, hcr1]; unfold mulLoTerm
          have hbb_s : ∑ j ∈ Finset.Ico (iter.start.val + 1) 4, (a.val[j + 4]!).val * (bb.val[iter.start.val + 4 - j]!).val =
              ∑ j ∈ Finset.Ico (iter.start.val + 1) 4, (a.val[j + 4]!).val * ((b.val[iter.start.val + 4 - j]!).val + (b.val[iter.start.val + 4 - j + 4]!).val) :=
            Finset.sum_congr rfl fun j hj => by
              simp only [Finset.mem_Ico] at hj; rw [hbb (iter.start.val + 4 - j) (by omega)]
          rw [hbb_s]; omega
        rw [u128_wadd_val, hsum_eq, Nat.mod_eq_of_lt (by omega)]
      have hhi3_eq : (core.num.U128.wrapping_sub hi2 cross1).val = hi.val + mulHiTerm a b iter.start.val := by
        have hdiff_eq : hi2.val = hi.val + mulHiTerm a b iter.start.val + cross1.val := by
          rw [hhi2, hhi1, hcr2, hcr1]; unfold mulHiTerm
          have hs1 : ∑ j ∈ Finset.range (iter.start.val + 1), (aa.val[j]!).val * (bb.val[iter.start.val - j]!).val =
              (∑ j ∈ Finset.range (iter.start.val + 1),
                (((a.val[j]!).val + (a.val[j + 4]!).val) * ((b.val[iter.start.val - j]!).val + (b.val[iter.start.val - j + 4]!).val) -
                 (a.val[j]!).val * (b.val[iter.start.val - j]!).val)) +
              ∑ j ∈ Finset.range (iter.start.val + 1), (a.val[j]!).val * (b.val[iter.start.val - j]!).val := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp at hj
            rw [haa j (by omega), hbb (iter.start.val - j) (by omega)]
            have hm : (a.val[j]!).val * (b.val[iter.start.val - j]!).val ≤
                ((a.val[j]!).val + (a.val[j + 4]!).val) * ((b.val[iter.start.val - j]!).val + (b.val[iter.start.val - j + 4]!).val) :=
              Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
            omega
          have hs2 : ∑ j ∈ Finset.Ico (iter.start.val + 1) 4, (aa.val[j]!).val * (bbb.val[iter.start.val + 4 - j]!).val =
              (∑ j ∈ Finset.Ico (iter.start.val + 1) 4,
                (((a.val[j]!).val + (a.val[j + 4]!).val) * ((b.val[iter.start.val + 4 - j]!).val + 2 * (b.val[iter.start.val + 4 - j + 4]!).val) -
                 (a.val[j]!).val * (b.val[iter.start.val + 8 - j]!).val)) +
              ∑ j ∈ Finset.Ico (iter.start.val + 1) 4, (a.val[j]!).val * (b.val[iter.start.val + 8 - j]!).val := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_Ico] at hj
            rw [haa j (by omega), hbbb (iter.start.val + 4 - j) (by omega)]
            have heq8 : iter.start.val + 4 - j + 4 = iter.start.val + 8 - j := by omega
            rw [heq8]
            have hm : (a.val[j]!).val * (b.val[iter.start.val + 8 - j]!).val ≤
                ((a.val[j]!).val + (a.val[j + 4]!).val) * ((b.val[iter.start.val + 4 - j]!).val + 2 * (b.val[iter.start.val + 8 - j]!).val) :=
              Nat.mul_le_mul (Nat.le_add_right _ _) (by omega)
            omega
          rw [hs1, hs2]; omega
        apply u128_val_eq_of_zmod (by omega)
        rw [zmod128_sub, hdiff_eq]; push_cast; ring
      have hc_lo_val : (UScalar.cast .U64 (core.num.U128.wrapping_add lo2 cross1) &&& mask).val =
          (lo.val + mulLoTerm a b iter.start.val) % 2 ^ 56 := by
        rw [and_mask56_u64 _ mask hmask, u64_cast_u128_val, hlo3_eq,
            Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
      have hc_hi_val : (UScalar.cast .U64 (core.num.U128.wrapping_sub hi2 cross1) &&& mask).val =
          (hi.val + mulHiTerm a b iter.start.val) % 2 ^ 56 := by
        rw [and_mask56_u64 _ mask hmask, u64_cast_u128_val, hhi3_eq,
            Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
      have hlo4_val : lo4.val = (lo.val + mulLoTerm a b iter.start.val) / 2 ^ 56 := by
        rw [hlo4, shr_u128_val, hlo3_eq]
      have hhi4_val : hi4.val = (hi.val + mulHiTerm a b iter.start.val) / 2 ^ 56 := by
        rw [hhi4, shr_u128_val, hhi3_eq]
      refine ⟨hend1, by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · intro k hk
        by_cases hk2 : k = iter.start.val + 4
        · subst hk2; rw [ha1, array_set_getElem!_eq _ _ _ (by omega) (by simp [UScalar.ofNatCore_val_eq]; omega), hc_hi_val]; omega
        · rw [ha1, array_set_getElem!_ne _ _ _ (by omega)]
          by_cases hk1 : k = iter.start.val
          · subst hk1; rw [hc1, array_set_getElem!_eq _ _ _ rfl (by simp [UScalar.ofNatCore_val_eq]; omega), hc_lo_val]; omega
          · rw [hc1, array_set_getElem!_ne _ _ _ (Ne.symm hk1)]; exact hc_st k hk
      · rw [hlo4_val]; omega
      · rw [hhi4_val]; omega
      · rw [hstart1, Finset.sum_range_succ, Finset.sum_range_succ]
        have hprev : ∑ k ∈ Finset.range iter.start.val, R56 ^ k * ((a1.val[k]!).val : ZMod p448) =
            ∑ k ∈ Finset.range iter.start.val, R56 ^ k * ((c.val[k]!).val : ZMod p448) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp at hk
          rw [ha1, array_set_getElem!_ne _ _ _ (by omega), hc1, array_set_getElem!_ne _ _ _ (by omega)]
        have hcur : (a1.val[iter.start.val]!).val = (lo.val + mulLoTerm a b iter.start.val) % 2 ^ 56 := by
          rw [ha1, array_set_getElem!_ne _ _ _ (by omega), hc1,
              array_set_getElem!_eq _ _ _ rfl (by simp [UScalar.ofNatCore_val_eq]; omega), hc_lo_val]
        rw [hprev, hcur, hlo4_val]
        have hdm := div_mod_56_zmod (lo.val + mulLoTerm a b iter.start.val)
        push_cast at hdm
        linear_combination hlo_eq + R56 ^ iter.start.val * hdm
      · rw [hstart1, Finset.sum_range_succ, Finset.sum_range_succ]
        have hprev : ∑ k ∈ Finset.range iter.start.val, R56 ^ k * ((a1.val[k + 4]!).val : ZMod p448) =
            ∑ k ∈ Finset.range iter.start.val, R56 ^ k * ((c.val[k + 4]!).val : ZMod p448) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp at hk
          rw [ha1, array_set_getElem!_ne _ _ _ (by omega), hc1, array_set_getElem!_ne _ _ _ (by omega)]
        have hcur : (a1.val[iter.start.val + 4]!).val = (hi.val + mulHiTerm a b iter.start.val) % 2 ^ 56 := by
          rw [ha1, array_set_getElem!_eq _ _ _ (by omega) (by simp [UScalar.ofNatCore_val_eq]; omega), hc_hi_val]
        rw [hprev, hcur, hhi4_val]
        have hdm := div_mod_56_zmod (hi.val + mulHiTerm a b iter.start.val)
        push_cast at hdm
        linear_combination hhi_eq + R56 ^ iter.start.val * hdm
    · simp only [UScalar.ofNatCore_val_eq, hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, _⟩
      rw [ho]
      simp only [WP.spec_ok]
      have h4 : iter.start.val = 4 := by omega
      rw [h4] at hlo_eq hhi_eq
      exact ⟨hc_st, hlo_bd, hhi_bd, hlo_eq, hhi_eq⟩

@[step]
theorem openssl_mul_spec (a b : Loose) (ha : FeLoose a) (hb : FeLoose b) :
    low.p448.openssl.mul a b ⦃ r => FeTight r ∧ feVal r = feVal a * feVal b ⦄ := by
  unfold low.p448.openssl.mul
  step with openssl_mul_loop0_spec a b ha hb as ⟨aa1, bb1, bbb1, haa, hbb, hbbb⟩
  step with openssl_mul_loop1_spec a b aa1 bb1 bbb1 ha hb haa hbb hbbb
    as ⟨c1, lo, hi, hc1_st, hlo_bd, hhi_bd, hlo_eq, hhi_eq⟩
  simp only [lift, core.convert.num.FromU128U64.from]
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  step with openssl_MASK_spec as ⟨mask, hmask⟩
  step as ⟨c2, hc2⟩
  step as ⟨c3, hc3⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  step as ⟨c4, hc4⟩
  step as ⟨c5, hc5⟩
  step as ⟨i18, hi18⟩
  step as ⟨i19, hi19⟩
  step as ⟨c6, hc6⟩
  step as ⟨i21, hi21⟩
  step as ⟨i22, hi22⟩
  step as ⟨c7, hc7⟩
  -- Extract bounds on c1[0..7]
  have hc0 := hc1_st 0 (by decide); have hc1_ := hc1_st 1 (by decide)
  have hc2_ := hc1_st 2 (by decide); have hc3_ := hc1_st 3 (by decide)
  have hc4_ := hc1_st 4 (by decide); have hc5_ := hc1_st 5 (by decide)
  have hc6_ := hc1_st 6 (by decide); have hc7_ := hc1_st 7 (by decide)
  -- Exact Nat values of lo1, hi1, a_carry, b_carry
  have hi1_v : i1.val = (c1.val[4]!).val := by rw [hi1]; simp
  have hi3_v : i3.val = (c1.val[0]!).val := by rw [hi3]; simp
  have hlo1_v : (core.num.U128.wrapping_add (core.num.U128.wrapping_add lo hi)
      (⟨BitVec.setWidth UScalarTy.U128.numBits i1.bv⟩ : U128)).val =
      lo.val + hi.val + (c1.val[4]!).val := by
    change (core.num.U128.wrapping_add (core.num.U128.wrapping_add lo hi) (UScalar.cast .U128 i1)).val = _
    rw [u128_wadd_val, u128_wadd_val, u128_cast_u64_val, hi1_v,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hhi1_v : (core.num.U128.wrapping_add hi
      (⟨BitVec.setWidth UScalarTy.U128.numBits i3.bv⟩ : U128)).val =
      hi.val + (c1.val[0]!).val := by
    change (core.num.U128.wrapping_add hi (UScalar.cast .U128 i3)).val = _
    rw [u128_wadd_val, u128_cast_u64_val, hi3_v, Nat.mod_eq_of_lt (by omega)]
  have hi10_v : i10.val = (c1.val[5]!).val := by
    have h1 : i10 = c3.val[5]! := by rw [hi10]; simp
    rw [h1, hc3, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc2, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq])]
  have hi13_v : i13.val = (c1.val[1]!).val := by
    have h1 : i13 = c3.val[1]! := by rw [hi13]; simp
    rw [h1, hc3, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc2, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq])]
  have hi18_v : i18.val = (c1.val[6]!).val := by
    have h1 : i18 = c5.val[6]! := by rw [hi18]; simp
    rw [h1, hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc3, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc2, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq])]
  have hi21_v : i21.val = (c1.val[2]!).val := by
    have h1 : i21 = c6.val[2]! := by rw [hi21]; simp
    rw [h1, hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc3, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc2, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq])]
  have hi11_v : i11.val = (lo.val + hi.val + (c1.val[4]!).val) / 2 ^ 56 := by
    rw [hi11, shr_u128_val, hlo1_v]
  have hi14_v : i14.val = (hi.val + (c1.val[0]!).val) / 2 ^ 56 := by
    rw [hi14, shr_u128_val, hhi1_v]
  have ha_v : (core.num.U64.wrapping_add i10 (UScalar.cast .U64 i11)).val =
      (c1.val[5]!).val + (lo.val + hi.val + (c1.val[4]!).val) / 2 ^ 56 := by
    rw [u64_wadd_val, u64_cast_u128_val, hi10_v, hi11_v,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hb_v : (core.num.U64.wrapping_add i13 (UScalar.cast .U64 i14)).val =
      (c1.val[1]!).val + (hi.val + (c1.val[0]!).val) / 2 ^ 56 := by
    rw [u64_wadd_val, u64_cast_u128_val, hi13_v, hi14_v,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hi19_v : i19.val = ((c1.val[5]!).val + (lo.val + hi.val + (c1.val[4]!).val) / 2 ^ 56) / 2 ^ 56 := by
    rw [hi19, shr_u64_val, ha_v]
  have hi22_v : i22.val = ((c1.val[1]!).val + (hi.val + (c1.val[0]!).val) / 2 ^ 56) / 2 ^ 56 := by
    rw [hi22, shr_u64_val, hb_v]
  have hc7_0 : (c7.val[0]!).val = (hi.val + (c1.val[0]!).val) % 2 ^ 56 := by
    rw [hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc3, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, hhi1_v,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  have hc7_1 : (c7.val[1]!).val = ((c1.val[1]!).val + (hi.val + (c1.val[0]!).val) / 2 ^ 56) % 2 ^ 56 := by
    rw [hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, hb_v]
  have hc7_2 : (c7.val[2]!).val = (c1.val[2]!).val + ((c1.val[1]!).val + (hi.val + (c1.val[0]!).val) / 2 ^ 56) / 2 ^ 56 := by
    rw [hc7, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        u64_wadd_val, hi21_v, hi22_v, Nat.mod_eq_of_lt (by omega)]
  have hc7_3 : (c7.val[3]!).val = (c1.val[3]!).val := by
    rw [hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc3, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc2, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq])]
  have hc7_4 : (c7.val[4]!).val = (lo.val + hi.val + (c1.val[4]!).val) % 2 ^ 56 := by
    rw [hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc3, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc2, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, hlo1_v,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  have hc7_5 : (c7.val[5]!).val = ((c1.val[5]!).val + (lo.val + hi.val + (c1.val[4]!).val) / 2 ^ 56) % 2 ^ 56 := by
    rw [hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, ha_v]
  have hc7_6 : (c7.val[6]!).val = (c1.val[6]!).val + ((c1.val[5]!).val + (lo.val + hi.val + (c1.val[4]!).val) / 2 ^ 56) / 2 ^ 56 := by
    rw [hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        u64_wadd_val, hi18_v, hi19_v, Nat.mod_eq_of_lt (by omega)]
  have hc7_7 : (c7.val[7]!).val = (c1.val[7]!).val := by
    rw [hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc3, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc2, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq])]
  constructor
  · intro i hi_lt
    interval_cases i
    · rw [hc7_0]; omega
    · rw [hc7_1]; omega
    · rw [hc7_2]; omega
    · rw [hc7_3]; omega
    · rw [hc7_4]; omega
    · rw [hc7_5]; omega
    · rw [hc7_6]; omega
    · rw [hc7_7]; omega
  · rw [feVal_expand c7, hc7_0, hc7_1, hc7_2, hc7_3, hc7_4, hc7_5, hc7_6, hc7_7]
    have hdm_hi := div_mod_56_zmod (hi.val + (c1.val[0]!).val)
    have hdm_b := div_mod_56_zmod ((c1.val[1]!).val + (hi.val + (c1.val[0]!).val) / 2 ^ 56)
    have hdm_lo := div_mod_56_zmod (lo.val + hi.val + (c1.val[4]!).val)
    have hdm_a := div_mod_56_zmod ((c1.val[5]!).val + (lo.val + hi.val + (c1.val[4]!).val) / 2 ^ 56)
    have hpoly := openssl_mul_poly_zmod a b
    have hlo_e : ((c1.val[0]!).val : ZMod p448) + R56 * ((c1.val[1]!).val : ZMod p448) +
        R56 ^ 2 * ((c1.val[2]!).val : ZMod p448) + R56 ^ 3 * ((c1.val[3]!).val : ZMod p448) +
        R56 ^ 4 * (lo.val : ZMod p448) =
        ∑ i ∈ Finset.range 4, R56 ^ i * (mulLoTerm a b i : ZMod p448) := by
      simpa [Finset.sum_range_succ, Finset.sum_range_zero] using hlo_eq
    have hhi_e : ((c1.val[4]!).val : ZMod p448) + R56 * ((c1.val[5]!).val : ZMod p448) +
        R56 ^ 2 * ((c1.val[6]!).val : ZMod p448) + R56 ^ 3 * ((c1.val[7]!).val : ZMod p448) +
        R56 ^ 4 * (hi.val : ZMod p448) =
        ∑ i ∈ Finset.range 4, R56 ^ i * (mulHiTerm a b i : ZMod p448) := by
      simpa [Finset.sum_range_succ, Finset.sum_range_zero] using hhi_eq
    have h8 := R56_eight
    push_cast at hdm_hi hdm_b hdm_lo hdm_a ⊢
    linear_combination hdm_hi + R56 * hdm_b + R56 ^ 4 * hdm_lo + R56 ^ 5 * hdm_a +
      hlo_e + R56 ^ 4 * hhi_e + hpoly - (hi.val : ZMod p448) * h8

private theorem openssl_square_loop_spec (a : Loose) (ha : FeLoose a) :
    low.p448.openssl.square_loop { start := 0#usize, «end» := 4#usize } a (Array.repeat 4#usize 0#u64)
    ⦃ aa => ∀ i < 4, (aa.val[i]!).val = (a.val[i]!).val + (a.val[i + 4]!).val ⦄ := by
  unfold low.p448.openssl.square_loop
  apply loop.spec_decr_nat
    (inv := fun st =>
      st.1.«end» = 4#usize ∧ st.1.start.val ≤ 4 ∧
      ∀ k < st.1.start.val, (st.2.val[k]!).val = (a.val[k]!).val + (a.val[k + 4]!).val)
    (measure := fun st => 4 - st.1.start.val)
  rotate_left 1
  · exact ⟨rfl, by decide, fun k hk => by simp [UScalar.ofNatCore_val_eq] at hk⟩
  · rintro ⟨iter, aa⟩ ⟨hend, hle, haa⟩
    dsimp only at hend hle haa ⊢
    unfold low.p448.openssl.square_loop.body
    step with range_usize_next iter.start iter.«end» as ⟨o, iter1, hnext⟩
    rw [hend] at hnext
    by_cases hlt : iter.start.val < 4
    · simp only [UScalar.ofNatCore_val_eq, hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, hstart1, hend1⟩
      rw [ho]
      dsimp only
      have ha0 := ha iter.start.val (by omega)
      have ha4 := ha (iter.start.val + 4) (by omega)
      simp only [lift]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a1, ha1⟩
      have hi1_v : i1.val = (a.val[iter.start.val]!).val := by
        rw [hi1, ← getElem!_pos _ _ (by rw [a.property]; simp [UScalar.ofNatCore_val_eq]; omega)]
      have hi3_v : i3.val = (a.val[iter.start.val + 4]!).val := by
        rw [hi3, ← getElem!_pos _ _ (by rw [a.property]; simp [UScalar.ofNatCore_val_eq]; omega), hi2]
      have hw : (core.num.U64.wrapping_add i1 i3).val = (a.val[iter.start.val]!).val + (a.val[iter.start.val + 4]!).val := by
        rw [u64_wadd_val, hi1_v, hi3_v, Nat.mod_eq_of_lt (by omega)]
      refine ⟨hend1, by omega, fun k hk => ?_, by omega⟩
      by_cases hkeq : k = iter.start.val
      · subst hkeq; rw [ha1, array_set_getElem!_eq _ _ _ rfl (by simp [UScalar.ofNatCore_val_eq, hlt]), hw]
      · rw [ha1, array_set_getElem!_ne _ _ _ (Ne.symm hkeq)]; exact haa k (by omega)
    · simp only [UScalar.ofNatCore_val_eq, hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, _⟩
      rw [ho]
      simp only [WP.spec_ok]
      have h4 : iter.start.val = 4 := by omega
      rw [h4] at haa; exact haa

private theorem openssl_square_zmod_id {K : Type} [CommRing K]
    (R : K) (h8 : R ^ 8 = R ^ 4 + 1)
    (a0 a1 a2 a3 a4 a5 a6 a7 : K)
    (s3_lo s3_lo_r s3_lo_q s3_hi s3_hi_r s3_hi_q : K)
    (s0 s0_r s0_q s1 s1_r s1_q s2 s2_r s2_q s3f s3f_r s3f_q : K)
    (s4 s4_r s4_q s5 s5_r s5_q s6 s6_r s6_q s7f s7f_r s7f_q : K)
    (lowN lowN_r lowN_q midN midN_r midN_q : K)
    (hlow_dm : lowN_r + R * lowN_q = lowN)
    (hmid_dm : midN_r + R * midN_q = midN)
    (hs0_dm : s0_r + R * s0_q = s0)
    (hs1_dm : s1_r + R * s1_q = s1)
    (hs2_dm : s2_r + R * s2_q = s2)
    (hs3f_dm : s3f_r + R * s3f_q = s3f)
    (hs4_dm : s4_r + R * s4_q = s4)
    (hs5_dm : s5_r + R * s5_q = s5)
    (hs6_dm : s6_r + R * s6_q = s6)
    (hs7f_dm : s7f_r + R * s7f_q = s7f)
    (hs3_lo_dm : 2 * s3_lo_r + R * s3_lo_q = 2 * s3_lo)
    (hs3_hi_dm : 2 * s3_hi_r + R * s3_hi_q = 2 * s3_hi)
    (h_lowN : lowN = s0_r + s7f_q)
    (h_midN : midN = s4_r + s3f_q + s7f_q)
    (h_s3f : s3f = s2_q + 2 * s3_lo_r)
    (h_s7f : s7f = s6_q + 2 * s3_hi_r)
    (h_s0 : s0 = s3_hi_q + 2 * (a1 * a7 + a5 * a3 + a5 * a7) + (2 * a2 * a6 + a6 * a6) + a0 * a0 + a4 * a4)
    (h_s4 : s4 = s3_lo_q + s3_hi_q + 2 * (a1 + a5) * (a3 + a7) + 2 * a5 * a7 + (a2 + a6) * (a2 + a6) + a6 * a6 + 2 * a0 * a4 + a4 * a4)
    (h_s1 : s1 = s0_q + 2 * (a2 * a7 + a6 * a3 + a6 * a7) + 2 * a4 * a5 + 2 * a0 * a1)
    (h_s5 : s5 = s4_q + 2 * a6 * a7 + 2 * (a2 + a6) * (a3 + a7) + 2 * (a0 * a5 + a4 * a1 + a4 * a5))
    (h_s2 : s2 = s1_q + (2 * a3 * a7 + a7 * a7) + 2 * a4 * a6 + a5 * a5 + 2 * a0 * a2 + a1 * a1)
    (h_s6 : s6 = s5_q + a7 * a7 + (a3 + a7) * (a3 + a7) + 2 * (a0 * a6 + a4 * a2 + a4 * a6) + (2 * a1 * a5 + a5 * a5))
    (h_s3_lo : s3_lo = a4 * a7 + a5 * a6 + a0 * a3 + a1 * a2)
    (h_s3_hi : s3_hi = (a0 * a7 + a4 * a3 + a4 * a7) + (a1 * a6 + a5 * a2 + a5 * a6)) :
    lowN_r + R * (s1_r + lowN_q) + R ^ 2 * s2_r + R ^ 3 * s3f_r +
      R ^ 4 * midN_r + R ^ 5 * (s5_r + midN_q) + R ^ 6 * s6_r + R ^ 7 * s7f_r =
      (a0 + R * a1 + R ^ 2 * a2 + R ^ 3 * a3 +
        R ^ 4 * a4 + R ^ 5 * a5 + R ^ 6 * a6 + R ^ 7 * a7) *
      (a0 + R * a1 + R ^ 2 * a2 + R ^ 3 * a3 +
        R ^ 4 * a4 + R ^ 5 * a5 + R ^ 6 * a6 + R ^ 7 * a7) := by
  have hl : lowN_r = lowN - R * lowN_q := eq_sub_of_add_eq hlow_dm
  have hm : midN_r = midN - R * midN_q := eq_sub_of_add_eq hmid_dm
  have h0 : s0_r = s0 - R * s0_q := eq_sub_of_add_eq hs0_dm
  have h1 : s1_r = s1 - R * s1_q := eq_sub_of_add_eq hs1_dm
  have h2 : s2_r = s2 - R * s2_q := eq_sub_of_add_eq hs2_dm
  have h3 : s3f_r = s3f - R * s3f_q := eq_sub_of_add_eq hs3f_dm
  have h4 : s4_r = s4 - R * s4_q := eq_sub_of_add_eq hs4_dm
  have h5 : s5_r = s5 - R * s5_q := eq_sub_of_add_eq hs5_dm
  have h6 : s6_r = s6 - R * s6_q := eq_sub_of_add_eq hs6_dm
  have h7 : s7f_r = s7f - R * s7f_q := eq_sub_of_add_eq hs7f_dm
  have h3l : 2 * s3_lo_r = 2 * s3_lo - R * s3_lo_q := eq_sub_of_add_eq hs3_lo_dm
  have h3h : 2 * s3_hi_r = 2 * s3_hi - R * s3_hi_q := eq_sub_of_add_eq hs3_hi_dm
  rw [hl, hm, h_lowN, h_midN, h0, h1, h2, h3, h4, h5, h6, h7, h_s3f, h_s7f, h3l, h3h,
      h_s0, h_s4, h_s1, h_s5, h_s2, h_s6, h_s3_lo, h_s3_hi]
  linear_combination
    -(s7f_q + s3_hi_q +
      (2 * a1 * a7 + 2 * a2 * a6 + 2 * a3 * a5 + a4 * a4) +
      R * (2 * a2 * a7 + 2 * a3 * a6 + 2 * a4 * a5) +
      R ^ 2 * (2 * a3 * a7 + 2 * a4 * a6 + a5 * a5) +
      R ^ 3 * (2 * a4 * a7 + 2 * a5 * a6) +
      (R ^ 4 + 1) * (2 * a5 * a7 + a6 * a6) +
      (R ^ 5 + R) * (2 * a6 * a7) +
      (R ^ 6 + R ^ 2) * (a7 * a7)) * h8

set_option maxHeartbeats 1600000 in
@[step]
theorem openssl_square_spec (a : Loose) (ha : FeLoose a) :
    low.p448.openssl.square a ⦃ r => FeTight r ∧ feVal r = feVal a * feVal a ⦄ := by
  unfold low.p448.openssl.square
  step with openssl_square_loop_spec a ha as ⟨aa1, haa⟩
  -- Unpack the 8 limbs of `a` and 4 limbs of `aa1` as Nats.
  set a0 := (a.val[0]!).val; set a1 := (a.val[1]!).val
  set a2 := (a.val[2]!).val; set a3 := (a.val[3]!).val
  set a4 := (a.val[4]!).val; set a5 := (a.val[5]!).val
  set a6 := (a.val[6]!).val; set a7 := (a.val[7]!).val
  have ha0 : a0 ≤ 3 * 2 ^ 56 := ha 0 (by decide)
  have ha1 : a1 ≤ 3 * 2 ^ 56 := ha 1 (by decide)
  have ha2 : a2 ≤ 3 * 2 ^ 56 := ha 2 (by decide)
  have ha3 : a3 ≤ 3 * 2 ^ 56 := ha 3 (by decide)
  have ha4 : a4 ≤ 3 * 2 ^ 56 := ha 4 (by decide)
  have ha5 : a5 ≤ 3 * 2 ^ 56 := ha 5 (by decide)
  have ha6 : a6 ≤ 3 * 2 ^ 56 := ha 6 (by decide)
  have ha7 : a7 ≤ 3 * 2 ^ 56 := ha 7 (by decide)
  have haa0 : (aa1.val[0]!).val = a0 + a4 := haa 0 (by decide)
  have haa1 : (aa1.val[1]!).val = a1 + a5 := haa 1 (by decide)
  have haa2 : (aa1.val[2]!).val = a2 + a6 := haa 2 (by decide)
  have haa3 : (aa1.val[3]!).val = a3 + a7 := haa 3 (by decide)
  -- Step through the straight-line body.
  simp only [lift, core.convert.num.FromU128U64.from]
  step as ⟨u0, hu0⟩; step as ⟨u3, hu3⟩; step with openssl_wide_spec u0 u3 as ⟨ac2, hac2⟩
  step as ⟨uaa0, huaa0⟩; step as ⟨uaa3, huaa3⟩; step with openssl_wide_spec uaa0 uaa3 as ⟨ac0, hac0⟩
  step as ⟨u4, hu4⟩; step as ⟨u7, hu7⟩; step with openssl_wide_spec u4 u7 as ⟨ac1, hac1⟩
  step as ⟨u1, hu1⟩; step as ⟨u2, hu2⟩; step with openssl_wide_spec u1 u2 as ⟨w12, hw12⟩
  step as ⟨uaa1, huaa1⟩; step as ⟨uaa2, huaa2⟩; step with openssl_wide_spec uaa1 uaa2 as ⟨waa12, hwaa12⟩
  step as ⟨u5, hu5⟩; step as ⟨u6, hu6⟩; step with openssl_wide_spec u5 u6 as ⟨w56, hw56⟩
  step as ⟨sh1, hsh1⟩
  step with openssl_MASK_spec as ⟨mask, hmask⟩
  step as ⟨c1, hc1⟩
  step as ⟨sh2, hsh2⟩
  step as ⟨c2, hc2⟩
  step as ⟨ac0_3, hac0_3⟩; step as ⟨ac1_3, hac1_3⟩
  step with openssl_wide_spec _ uaa3 as ⟨w_aa13, hw_aa13⟩
  step with openssl_wide_spec _ u7 as ⟨w_57, hw_57⟩
  step with openssl_wide_spec uaa2 uaa2 as ⟨w_aa22, hw_aa22⟩
  step with openssl_wide_spec _ u3 as ⟨w_13, hw_13⟩
  step with openssl_wide_spec u6 u6 as ⟨w_66, hw_66⟩
  step with openssl_wide_spec u0 u0 as ⟨w_00, hw_00⟩
  step with openssl_wide_spec u2 u2 as ⟨w_22, hw_22⟩
  step with openssl_wide_spec uaa0 uaa0 as ⟨w_aa00, hw_aa00⟩
  step with openssl_wide_spec u4 u4 as ⟨w_44, hw_44⟩
  step as ⟨c3, hc3⟩
  step as ⟨c4, hc4⟩
  step as ⟨ac0_10, hac0_10⟩; step as ⟨ac1_9, hac1_9⟩
  step with openssl_wide_spec _ uaa3 as ⟨w_aa23, hw_aa23⟩
  step with openssl_wide_spec _ u3 as ⟨w_23, hw_23⟩
  step with openssl_wide_spec _ u7 as ⟨w_67, hw_67⟩
  step with openssl_wide_spec _ u1 as ⟨w_01, hw_01⟩
  step with openssl_wide_spec _ uaa1 as ⟨w_aa01, hw_aa01⟩
  step with openssl_wide_spec _ u5 as ⟨w_45, hw_45⟩
  step as ⟨c5, hc5⟩
  step as ⟨c6, hc6⟩
  step as ⟨ac0_15, hac0_15⟩; step as ⟨ac1_14, hac1_14⟩
  step with openssl_wide_spec uaa3 uaa3 as ⟨w_aa33, hw_aa33⟩
  step with openssl_wide_spec u3 u3 as ⟨w_33, hw_33⟩
  step with openssl_wide_spec u7 u7 as ⟨w_77, hw_77⟩
  step with openssl_wide_spec _ u2 as ⟨w_02, hw_02⟩
  step with openssl_wide_spec _ uaa2 as ⟨w_aa02, hw_aa02⟩
  step with openssl_wide_spec _ u6 as ⟨w_46, hw_46⟩
  step with openssl_wide_spec u1 u1 as ⟨w_11, hw_11⟩
  step with openssl_wide_spec uaa1 uaa1 as ⟨w_aa11, hw_aa11⟩
  step with openssl_wide_spec u5 u5 as ⟨w_55, hw_55⟩
  step as ⟨c7, hc7⟩
  step as ⟨c8, hc8⟩
  step as ⟨ac0_21, hac0_21⟩; step as ⟨ac1_20, hac1_20⟩
  step as ⟨c8_3, hc8_3⟩
  step as ⟨c8_7, hc8_7⟩
  step as ⟨c9, hc9⟩
  step as ⟨c10, hc10⟩
  step as ⟨ac0_23, hac0_23⟩; step as ⟨ac1_22, hac1_22⟩
  step as ⟨c10_4, hc10_4⟩
  step as ⟨c11, hc11⟩
  step as ⟨c11_5, hc11_5⟩
  step as ⟨mid_hi, hmid_hi⟩
  step as ⟨c12, hc12⟩
  step as ⟨c12_0, hc12_0⟩
  step as ⟨c13, hc13⟩
  step as ⟨c13_1, hc13_1⟩
  step as ⟨low_hi, hlow_hi⟩
  step as ⟨c14, hc14⟩
  -- Helper for `wrapping_mul _ 2#u64` on values ≤ 6 * 2^56, plus fast product bounds.
  have hmul2 : ∀ x : U64, x.val ≤ 6 * 2 ^ 56 → (core.num.U64.wrapping_mul x 2#u64).val = 2 * x.val := by
    intro x hx; rw [u64_wmul_val, show (2#u64).val = 2 by rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hmb3 : ∀ x y, x ≤ 3 * 2 ^ 56 → y ≤ 3 * 2 ^ 56 → x * y ≤ 9 * 2 ^ 112 := fun x y hx hy =>
    le_trans (Nat.mul_le_mul hx hy) (by decide)
  have hmb6 : ∀ x y, x ≤ 6 * 2 ^ 56 → y ≤ 6 * 2 ^ 56 → x * y ≤ 36 * 2 ^ 112 := fun x y hx hy =>
    le_trans (Nat.mul_le_mul hx hy) (by decide)
  have hdiv55 : ∀ {x k : Nat}, x ≤ k * 2 ^ 112 → x / 2 ^ 55 ≤ 2 * k * 2 ^ 56 := fun {x k} hx =>
    Nat.div_le_of_le_mul (le_trans hx (by linarith only))
  have hdiv56 : ∀ {x k : Nat}, x ≤ k * 2 ^ 112 → x / 2 ^ 56 ≤ k * 2 ^ 56 := fun {x k} hx =>
    Nat.div_le_of_le_mul (le_trans hx (by linarith only))
  have hadd6 : ∀ {x y : Nat}, x ≤ 3 * 2 ^ 56 → y ≤ 3 * 2 ^ 56 → x + y ≤ 6 * 2 ^ 56 := fun hx hy => by
    linarith only [hx, hy]
  have hle6 : ∀ {x : Nat}, x ≤ 3 * 2 ^ 56 → x ≤ 6 * 2 ^ 56 := fun hx => le_trans hx (by decide)
  have hu0_v : u0.val = a0 := by rw [hu0]; simp [a0]
  have hu1_v : u1.val = a1 := by rw [hu1]; simp [a1]
  have hu2_v : u2.val = a2 := by rw [hu2]; simp [a2]
  have hu3_v : u3.val = a3 := by rw [hu3]; simp [a3]
  have hu4_v : u4.val = a4 := by rw [hu4]; simp [a4]
  have hu5_v : u5.val = a5 := by rw [hu5]; simp [a5]
  have hu6_v : u6.val = a6 := by rw [hu6]; simp [a6]
  have hu7_v : u7.val = a7 := by rw [hu7]; simp [a7]
  have huaa0_v : uaa0.val = a0 + a4 := by rw [huaa0]; simp [← haa0]
  have huaa1_v : uaa1.val = a1 + a5 := by rw [huaa1]; simp [← haa1]
  have huaa2_v : uaa2.val = a2 + a6 := by rw [huaa2]; simp [← haa2]
  have huaa3_v : uaa3.val = a3 + a7 := by rw [huaa3]; simp [← haa3]
  -- Exact Nat values of the four stages (opaque existential bindings, zero `omega` blowup).
  obtain ⟨s3_lo, hs3_lo_def⟩ : ∃ n : Nat, n = a4 * a7 + a5 * a6 + a0 * a3 + a1 * a2 := ⟨_, rfl⟩
  obtain ⟨s3_hi, hs3_hi_def⟩ : ∃ n : Nat, n = (a0 * a7 + a4 * a3 + a4 * a7) + (a1 * a6 + a5 * a2 + a5 * a6) := ⟨_, rfl⟩
  have hs3_lo_bd : s3_lo ≤ 36 * 2 ^ 112 := by
    rw [hs3_lo_def]
    linarith only [hmb3 a4 a7 ha4 ha7, hmb3 a5 a6 ha5 ha6, hmb3 a0 a3 ha0 ha3, hmb3 a1 a2 ha1 ha2]
  have hs3_hi_bd : s3_hi ≤ 54 * 2 ^ 112 := by
    rw [hs3_hi_def]
    linarith only [hmb3 a0 a7 ha0 ha7, hmb3 a4 a3 ha4 ha3, hmb3 a4 a7 ha4 ha7,
                   hmb3 a1 a6 ha1 ha6, hmb3 a5 a2 ha5 ha2, hmb3 a5 a6 ha5 ha6]
  have h_ac1_2 : (core.num.U128.wrapping_add (core.num.U128.wrapping_add ac1 w56) (core.num.U128.wrapping_add ac2 w12)).val = s3_lo := by
    apply u128_val_eq_of_zmod (lt_of_le_of_lt hs3_lo_bd (by decide))
    simp only [zmod128_add, hac1, hw56, hac2, hw12, hu0_v, hu1_v, hu2_v, hu3_v, hu4_v, hu5_v, hu6_v, hu7_v, hs3_lo_def]
    push_cast; ring
  have h_ac0_2 : (core.num.U128.wrapping_sub (core.num.U128.wrapping_add ac0 waa12) (core.num.U128.wrapping_add ac2 w12)).val = s3_hi := by
    apply u128_val_eq_of_zmod (lt_of_le_of_lt hs3_hi_bd (by decide))
    simp only [zmod128_sub, zmod128_add, hac0, hwaa12, hac2, hw12, huaa0_v, huaa1_v, huaa2_v, huaa3_v,
      hu0_v, hu1_v, hu2_v, hu3_v, hs3_hi_def]
    push_cast; ring
  have hshl1_mod : ∀ n : Nat, ((n % 2 ^ 64) * 2 ^ 1) % 2 ^ 64 % 2 ^ 56 = 2 * (n % 2 ^ 55) := fun n => by omega
  have hc2_3 : (c2.val[3]!).val = 2 * (s3_lo % 2 ^ 55) := by
    rw [hc2, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc1, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, hsh1, u64_cast_u128_val, h_ac1_2, u64_size_eq, Nat.shiftLeft_eq]
    exact hshl1_mod s3_lo
  have hc2_7 : (c2.val[7]!).val = 2 * (s3_hi % 2 ^ 55) := by
    rw [hc2, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, hsh2, u64_cast_u128_val, h_ac0_2, u64_size_eq, Nat.shiftLeft_eq]
    exact hshl1_mod s3_hi
  have hac0_3_v : ac0_3.val = s3_hi / 2 ^ 55 := by rw [hac0_3, shr_u128_val, h_ac0_2]
  have hac1_3_v : ac1_3.val = s3_lo / 2 ^ 55 := by rw [hac1_3, shr_u128_val, h_ac1_2]
  -- Stage 1 (limbs 0 and 4):
  obtain ⟨s0, hs0_def⟩ : ∃ n : Nat, n = s3_hi / 2 ^ 55 + 2 * (a1 * a7 + a5 * a3 + a5 * a7) + (2 * (a2 * a6) + a6 * a6) + a0 * a0 + a4 * a4 := ⟨_, rfl⟩
  obtain ⟨s4, hs4_def⟩ : ∃ n : Nat, n = s3_lo / 2 ^ 55 + s3_hi / 2 ^ 55 + 2 * ((a1 + a5) * (a3 + a7)) + 2 * (a5 * a7) + (a2 + a6) * (a2 + a6) + a6 * a6 + 2 * (a0 * a4) + a4 * a4 := ⟨_, rfl⟩
  have hs0_bd : s0 ≤ 120 * 2 ^ 112 := by
    rw [hs0_def]
    linarith only [hdiv55 hs3_hi_bd, hmb3 a1 a7 ha1 ha7, hmb3 a5 a3 ha5 ha3, hmb3 a5 a7 ha5 ha7,
                   hmb3 a2 a6 ha2 ha6, hmb3 a6 a6 ha6 ha6, hmb3 a0 a0 ha0 ha0, hmb3 a4 a4 ha4 ha4]
  have hs4_bd : s4 ≤ 170 * 2 ^ 112 := by
    rw [hs4_def]
    linarith only [hdiv55 hs3_lo_bd, hdiv55 hs3_hi_bd,
                   hmb6 (a1 + a5) (a3 + a7) (hadd6 ha1 ha5) (hadd6 ha3 ha7),
                   hmb6 (a2 + a6) (a2 + a6) (hadd6 ha2 ha6) (hadd6 ha2 ha6),
                   hmb3 a5 a7 ha5 ha7, hmb3 a6 a6 ha6 ha6, hmb3 a0 a4 ha0 ha4, hmb3 a4 a4 ha4 ha4]
  have h_ac0_9 : (core.num.U128.wrapping_add (core.num.U128.wrapping_sub (core.num.U128.wrapping_add
      (core.num.U128.wrapping_sub (core.num.U128.wrapping_add (core.num.U128.wrapping_add ac0_3 w_aa13) w_aa22) w_13) w_00) w_22) w_44).val = s0 := by
    apply u128_val_eq_of_zmod (lt_of_le_of_lt hs0_bd (by decide))
    simp only [zmod128_add, zmod128_sub, hac0_3_v, hw_aa13, hw_aa22, hw_13, hw_00, hw_22, hw_44,
      hmul2 uaa1 (by rw [huaa1_v]; exact hadd6 ha1 ha5), hmul2 u1 (by rw [hu1_v]; exact hle6 ha1),
      huaa1_v, huaa2_v, huaa3_v, hu0_v, hu1_v, hu2_v, hu3_v, hu4_v, hs0_def]
    push_cast; ring
  have h_ac1_8 : (core.num.U128.wrapping_add (core.num.U128.wrapping_sub (core.num.U128.wrapping_add
      (core.num.U128.wrapping_add (core.num.U128.wrapping_add ac1_3 w_57)
        (core.num.U128.wrapping_add (core.num.U128.wrapping_add ac0_3 w_aa13) w_aa22)) w_66) w_00) w_aa00).val = s4 := by
    apply u128_val_eq_of_zmod (lt_of_le_of_lt hs4_bd (by decide))
    simp only [zmod128_add, zmod128_sub, hac1_3_v, hac0_3_v, hw_57, hw_aa13, hw_aa22, hw_66, hw_00, hw_aa00,
      hmul2 u5 (by rw [hu5_v]; exact hle6 ha5), hmul2 uaa1 (by rw [huaa1_v]; exact hadd6 ha1 ha5),
      huaa0_v, huaa1_v, huaa2_v, huaa3_v, hu0_v, hu5_v, hu6_v, hu7_v, hs4_def]
    push_cast; ring
  have hac0_10_v : ac0_10.val = s0 / 2 ^ 56 := by rw [hac0_10, shr_u128_val, h_ac0_9]
  have hac1_9_v : ac1_9.val = s4 / 2 ^ 56 := by rw [hac1_9, shr_u128_val, h_ac1_8]
  -- Stage 2 (limbs 1 and 5):
  obtain ⟨s1, hs1_def⟩ : ∃ n : Nat, n = s0 / 2 ^ 56 + 2 * (a2 * a7 + a6 * a3 + a6 * a7) + 2 * (a4 * a5) + 2 * (a0 * a1) := ⟨_, rfl⟩
  obtain ⟨s5, hs5_def⟩ : ∃ n : Nat, n = s4 / 2 ^ 56 + 2 * (a6 * a7) + 2 * ((a2 + a6) * (a3 + a7)) + 2 * (a0 * a5 + a4 * a1 + a4 * a5) := ⟨_, rfl⟩
  have hs1_bd : s1 ≤ 100 * 2 ^ 112 := by
    rw [hs1_def]
    linarith only [hdiv56 hs0_bd, hmb3 a2 a7 ha2 ha7, hmb3 a6 a3 ha6 ha3, hmb3 a6 a7 ha6 ha7,
                   hmb3 a4 a5 ha4 ha5, hmb3 a0 a1 ha0 ha1]
  have hs5_bd : s5 ≤ 150 * 2 ^ 112 := by
    rw [hs5_def]
    linarith only [hdiv56 hs4_bd, hmb6 (a2 + a6) (a3 + a7) (hadd6 ha2 ha6) (hadd6 ha3 ha7),
                   hmb3 a6 a7 ha6 ha7, hmb3 a0 a5 ha0 ha5, hmb3 a4 a1 ha4 ha1, hmb3 a4 a5 ha4 ha5]
  have h_ac0_14 : (core.num.U128.wrapping_add (core.num.U128.wrapping_add (core.num.U128.wrapping_add
      (core.num.U128.wrapping_sub ac0_10 w_23) w_aa23) w_45) w_01).val = s1 := by
    apply u128_val_eq_of_zmod (lt_of_le_of_lt hs1_bd (by decide))
    simp only [zmod128_add, zmod128_sub, hac0_10_v, hw_23, hw_aa23, hw_45, hw_01,
      hmul2 u2 (by rw [hu2_v]; exact hle6 ha2), hmul2 uaa2 (by rw [huaa2_v]; exact hadd6 ha2 ha6),
      hmul2 u4 (by rw [hu4_v]; exact hle6 ha4), hmul2 u0 (by rw [hu0_v]; exact hle6 ha0),
      huaa2_v, huaa3_v, hu0_v, hu1_v, hu2_v, hu3_v, hu4_v, hu5_v, hs1_def]
    push_cast; ring
  have h_ac1_13 : (core.num.U128.wrapping_sub (core.num.U128.wrapping_add (core.num.U128.wrapping_add
      (core.num.U128.wrapping_add ac1_9 w_67) w_aa23) w_aa01) w_01).val = s5 := by
    apply u128_val_eq_of_zmod (lt_of_le_of_lt hs5_bd (by decide))
    simp only [zmod128_add, zmod128_sub, hac1_9_v, hw_67, hw_aa23, hw_aa01, hw_01,
      hmul2 u6 (by rw [hu6_v]; exact hle6 ha6), hmul2 uaa2 (by rw [huaa2_v]; exact hadd6 ha2 ha6),
      hmul2 uaa0 (by rw [huaa0_v]; exact hadd6 ha0 ha4), hmul2 u0 (by rw [hu0_v]; exact hle6 ha0),
      huaa0_v, huaa1_v, huaa2_v, huaa3_v, hu0_v, hu1_v, hu6_v, hu7_v, hs5_def]
    push_cast; ring
  have hac0_15_v : ac0_15.val = s1 / 2 ^ 56 := by rw [hac0_15, shr_u128_val, h_ac0_14]
  have hac1_14_v : ac1_14.val = s5 / 2 ^ 56 := by rw [hac1_14, shr_u128_val, h_ac1_13]
  -- Stage 3 (limbs 2 and 6):
  obtain ⟨s2, hs2_def⟩ : ∃ n : Nat, n = s1 / 2 ^ 56 + (2 * (a3 * a7) + a7 * a7) + 2 * (a4 * a6) + a5 * a5 + 2 * (a0 * a2) + a1 * a1 := ⟨_, rfl⟩
  obtain ⟨s6, hs6_def⟩ : ∃ n : Nat, n = s5 / 2 ^ 56 + a7 * a7 + (a3 + a7) * (a3 + a7) + 2 * (a0 * a6 + a4 * a2 + a4 * a6) + (2 * (a1 * a5) + a5 * a5) := ⟨_, rfl⟩
  have hs2_bd : s2 ≤ 100 * 2 ^ 112 := by
    rw [hs2_def]
    linarith only [hdiv56 hs1_bd, hmb3 a3 a7 ha3 ha7, hmb3 a7 a7 ha7 ha7, hmb3 a4 a6 ha4 ha6,
                   hmb3 a5 a5 ha5 ha5, hmb3 a0 a2 ha0 ha2, hmb3 a1 a1 ha1 ha1]
  have hs6_bd : s6 ≤ 150 * 2 ^ 112 := by
    rw [hs6_def]
    linarith only [hdiv56 hs5_bd, hmb6 (a3 + a7) (a3 + a7) (hadd6 ha3 ha7) (hadd6 ha3 ha7),
                   hmb3 a7 a7 ha7 ha7, hmb3 a0 a6 ha0 ha6, hmb3 a4 a2 ha4 ha2,
                   hmb3 a4 a6 ha4 ha6, hmb3 a1 a5 ha1 ha5, hmb3 a5 a5 ha5 ha5]
  have h_ac0_20 : (core.num.U128.wrapping_add (core.num.U128.wrapping_add (core.num.U128.wrapping_add
      (core.num.U128.wrapping_add (core.num.U128.wrapping_sub ac0_15 w_33) w_aa33) w_46) w_55)
      (core.num.U128.wrapping_add w_02 w_11)).val = s2 := by
    apply u128_val_eq_of_zmod (lt_of_le_of_lt hs2_bd (by decide))
    simp only [zmod128_add, zmod128_sub, hac0_15_v, hw_33, hw_aa33, hw_46, hw_55, hw_02, hw_11,
      hmul2 u4 (by rw [hu4_v]; exact hle6 ha4), hmul2 u0 (by rw [hu0_v]; exact hle6 ha0),
      huaa3_v, hu0_v, hu1_v, hu2_v, hu3_v, hu4_v, hu5_v, hu6_v, hs2_def]
    push_cast; ring
  have h_ac1_19 : (core.num.U128.wrapping_sub (core.num.U128.wrapping_add (core.num.U128.wrapping_add
      (core.num.U128.wrapping_add (core.num.U128.wrapping_add ac1_14 w_77) w_aa33) w_aa02) w_aa11)
      (core.num.U128.wrapping_add w_02 w_11)).val = s6 := by
    apply u128_val_eq_of_zmod (lt_of_le_of_lt hs6_bd (by decide))
    simp only [zmod128_add, zmod128_sub, hac1_14_v, hw_77, hw_aa33, hw_aa02, hw_aa11, hw_02, hw_11,
      hmul2 uaa0 (by rw [huaa0_v]; exact hadd6 ha0 ha4), hmul2 u0 (by rw [hu0_v]; exact hle6 ha0),
      huaa0_v, huaa1_v, huaa2_v, huaa3_v, hu0_v, hu1_v, hu2_v, hu7_v, hs6_def]
    push_cast; ring
  have hac0_21_v : ac0_21.val = s2 / 2 ^ 56 := by rw [hac0_21, shr_u128_val, h_ac0_20]
  have hac1_20_v : ac1_20.val = s6 / 2 ^ 56 := by rw [hac1_20, shr_u128_val, h_ac1_19]
  -- Stage 4 (limbs 3 and 7, then final fold into limbs 4,5 and 0,1):
  have hc8_3_v : c8_3.val = 2 * (s3_lo % 2 ^ 55) := by
    have h1 : c8_3 = c8.val[3]! := by rw [hc8_3]; simp
    rw [h1, hc8, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc3, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]), hc2_3]
  have hc8_7_v : c8_7.val = 2 * (s3_hi % 2 ^ 55) := by
    have h1 : c8_7 = c8.val[7]! := by rw [hc8_7]; simp
    rw [h1, hc8, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc3, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]), hc2_7]
  obtain ⟨s3f, hs3f_def⟩ : ∃ n : Nat, n = s2 / 2 ^ 56 + 2 * (s3_lo % 2 ^ 55) := ⟨_, rfl⟩
  obtain ⟨s7f, hs7f_def⟩ : ∃ n : Nat, n = s6 / 2 ^ 56 + 2 * (s3_hi % 2 ^ 55) := ⟨_, rfl⟩
  have hs3f_bd : s3f ≤ 101 * 2 ^ 56 := by
    rw [hs3f_def]; linarith only [hdiv56 hs2_bd, Nat.mod_lt s3_lo (by decide : 0 < 2 ^ 55)]
  have hs7f_bd : s7f ≤ 151 * 2 ^ 56 := by
    rw [hs7f_def]; linarith only [hdiv56 hs6_bd, Nat.mod_lt s3_hi (by decide : 0 < 2 ^ 55)]
  have hs3f_q : s3f / 2 ^ 56 ≤ 101 := Nat.div_le_of_le_mul (by linarith only [hs3f_bd])
  have hs7f_q : s7f / 2 ^ 56 ≤ 151 := Nat.div_le_of_le_mul (by linarith only [hs7f_bd])
  have h_ac0_22 : (core.num.U128.wrapping_add ac0_21
      (⟨BitVec.setWidth UScalarTy.U128.numBits c8_3.bv⟩ : U128)).val = s3f := by
    change (core.num.U128.wrapping_add ac0_21 (UScalar.cast .U128 c8_3)).val = s3f
    rw [u128_wadd_val, u128_cast_u64_val, hac0_21_v, hc8_3_v, ← hs3f_def,
        Nat.mod_eq_of_lt (lt_of_le_of_lt hs3f_bd (by decide))]
  have h_ac1_21 : (core.num.U128.wrapping_add ac1_20
      (⟨BitVec.setWidth UScalarTy.U128.numBits c8_7.bv⟩ : U128)).val = s7f := by
    change (core.num.U128.wrapping_add ac1_20 (UScalar.cast .U128 c8_7)).val = s7f
    rw [u128_wadd_val, u128_cast_u64_val, hac1_20_v, hc8_7_v, ← hs7f_def,
        Nat.mod_eq_of_lt (lt_of_le_of_lt hs7f_bd (by decide))]
  have hac0_23_v : ac0_23.val = s3f / 2 ^ 56 := by rw [hac0_23, shr_u128_val, h_ac0_22]
  have hac1_22_v : ac1_22.val = s7f / 2 ^ 56 := by rw [hac1_22, shr_u128_val, h_ac1_21]
  have hc10_4_v : c10_4.val = s4 % 2 ^ 56 := by
    have h1 : c10_4 = c10.val[4]! := by rw [hc10_4]; simp
    rw [h1, hc10, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc9, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc8, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, h_ac1_8,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  have hc11_5_v : c11_5.val = s5 % 2 ^ 56 := by
    have h1 : c11_5 = c11.val[5]! := by rw [hc11_5]; simp
    rw [h1, hc11, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc10, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc9, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc8, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, h_ac1_13,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  have hc12_0_v : c12_0.val = s0 % 2 ^ 56 := by
    have h1 : c12_0 = c12.val[0]! := by rw [hc12_0]; simp
    rw [h1, hc12, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc11, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc10, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc9, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc8, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc4, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc3, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, h_ac0_9,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  have hc13_1_v : c13_1.val = s1 % 2 ^ 56 := by
    have h1 : c13_1 = c13.val[1]! := by rw [hc13_1]; simp
    rw [h1, hc13, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc12, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc11, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc10, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc9, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc8, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc7, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc6, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc5, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, h_ac0_14,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  obtain ⟨midN, hmidN_def⟩ : ∃ n : Nat, n = s4 % 2 ^ 56 + (s3f / 2 ^ 56 + s7f / 2 ^ 56) := ⟨_, rfl⟩
  obtain ⟨lowN, hlowN_def⟩ : ∃ n : Nat, n = s0 % 2 ^ 56 + s7f / 2 ^ 56 := ⟨_, rfl⟩
  have hmidN_lt : midN < 2 * 2 ^ 56 := by
    rw [hmidN_def]; linarith only [hs3f_q, hs7f_q, Nat.mod_lt s4 (by decide : 0 < 2 ^ 56)]
  have hlowN_lt : lowN < 2 * 2 ^ 56 := by
    rw [hlowN_def]; linarith only [hs7f_q, Nat.mod_lt s0 (by decide : 0 < 2 ^ 56)]
  have hmid_v : (core.num.U64.wrapping_add c10_4 (core.num.U64.wrapping_add (UScalar.cast .U64 ac0_23) (UScalar.cast .U64 ac1_22))).val = midN := by
    rw [u64_wadd_val, u64_wadd_val, u64_cast_u128_val, u64_cast_u128_val, hc10_4_v, hac0_23_v, hac1_22_v,
        Nat.mod_eq_of_lt (show s3f / 2 ^ 56 < 2 ^ 64 by linarith only [hs3f_q]),
        Nat.mod_eq_of_lt (show s7f / 2 ^ 56 < 2 ^ 64 by linarith only [hs7f_q]),
        Nat.mod_eq_of_lt (show s3f / 2 ^ 56 + s7f / 2 ^ 56 < 2 ^ 64 by linarith only [hs3f_q, hs7f_q]),
        ← hmidN_def, Nat.mod_eq_of_lt (lt_trans hmidN_lt (by decide))]
  have hlow_v : (core.num.U64.wrapping_add c12_0 (UScalar.cast .U64 ac1_22)).val = lowN := by
    rw [u64_wadd_val, u64_cast_u128_val, hc12_0_v, hac1_22_v,
        Nat.mod_eq_of_lt (show s7f / 2 ^ 56 < 2 ^ 64 by linarith only [hs7f_q]),
        ← hlowN_def, Nat.mod_eq_of_lt (lt_trans hlowN_lt (by decide))]
  have hmid_hi_v : mid_hi.val = midN / 2 ^ 56 := by rw [hmid_hi, shr_u64_val, hmid_v]
  have hlow_hi_v : low_hi.val = lowN / 2 ^ 56 := by rw [hlow_hi, shr_u64_val, hlow_v]
  have hlow_q_le : lowN / 2 ^ 56 ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith only [hlowN_lt]))
  have hmid_q_le : midN / 2 ^ 56 ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith only [hmidN_lt]))
  -- Extract all 8 final limbs of `c14`
  have hc14_0 : (c14.val[0]!).val = lowN % 2 ^ 56 := by
    rw [hc14, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc13, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, hlow_v]
  have hc14_1 : (c14.val[1]!).val = s1 % 2 ^ 56 + lowN / 2 ^ 56 := by
    rw [hc14, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        u64_wadd_val, hc13_1_v, hlow_hi_v,
        Nat.mod_eq_of_lt (by linarith only [hlow_q_le, Nat.mod_lt s1 (by decide : 0 < 2 ^ 56)])]
  have hc14_2 : (c14.val[2]!).val = s2 % 2 ^ 56 := by
    rw [hc14, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc13, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc12, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc11, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc10, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc9, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc8, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc7, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, h_ac0_20,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  have hc14_3 : (c14.val[3]!).val = s3f % 2 ^ 56 := by
    rw [hc14, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc13, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc12, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc11, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc10, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc9, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, h_ac0_22,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  have hc14_4 : (c14.val[4]!).val = midN % 2 ^ 56 := by
    rw [hc14, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc13, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc12, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc11, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, hmid_v]
  have hc14_5 : (c14.val[5]!).val = s5 % 2 ^ 56 + midN / 2 ^ 56 := by
    rw [hc14, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc13, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc12, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        u64_wadd_val, hc11_5_v, hmid_hi_v,
        Nat.mod_eq_of_lt (by linarith only [hmid_q_le, Nat.mod_lt s5 (by decide : 0 < 2 ^ 56)])]
  have hc14_6 : (c14.val[6]!).val = s6 % 2 ^ 56 := by
    rw [hc14, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc13, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc12, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc11, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc10, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc9, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc8, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, h_ac1_19,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  have hc14_7 : (c14.val[7]!).val = s7f % 2 ^ 56 := by
    rw [hc14, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc13, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc12, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc11, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]),
        hc10, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]),
        and_mask56_u64 _ mask hmask, u64_cast_u128_val, h_ac1_21,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 56 ∣ 2 ^ 64)]
  constructor
  · intro i hi_lt
    have hmod_le : ∀ n : Nat, n % 2 ^ 56 ≤ 2 ^ 56 := fun n => Nat.le_of_lt (Nat.mod_lt n (by decide))
    interval_cases i
    · rw [hc14_0]; exact hmod_le lowN
    · rw [hc14_1]; linarith only [hlow_q_le, Nat.mod_lt s1 (by decide : 0 < 2 ^ 56)]
    · rw [hc14_2]; exact hmod_le s2
    · rw [hc14_3]; exact hmod_le s3f
    · rw [hc14_4]; exact hmod_le midN
    · rw [hc14_5]; linarith only [hmid_q_le, Nat.mod_lt s5 (by decide : 0 < 2 ^ 56)]
    · rw [hc14_6]; exact hmod_le s6
    · rw [hc14_7]; exact hmod_le s7f
  · have ha_val : feVal a = (a0 : ZMod p448) + R56 * a1 + R56 ^ 2 * a2 + R56 ^ 3 * a3 +
        R56 ^ 4 * a4 + R56 ^ 5 * a5 + R56 ^ 6 * a6 + R56 ^ 7 * a7 := feVal_expand a
    rw [feVal_expand c14, ha_val, hc14_0, hc14_1, hc14_2, hc14_3, hc14_4, hc14_5, hc14_6, hc14_7]
    simp only [Nat.cast_add]
    have hdm55 : ∀ n : Nat,
        (2 : ZMod p448) * ((n % 2 ^ 55 : Nat) : ZMod p448) + R56 * ((n / 2 ^ 55 : Nat) : ZMod p448) =
        (2 : ZMod p448) * (n : ZMod p448) := fun n => by
      have h := div_mod_55_zmod n
      simp only [Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    have hz_lowN : (lowN : ZMod p448) = ((s0 % 2 ^ 56 : Nat) : ZMod p448) + ((s7f / 2 ^ 56 : Nat) : ZMod p448) := by
      rw [hlowN_def]; simp only [Nat.cast_add]
    have hz_midN : (midN : ZMod p448) = ((s4 % 2 ^ 56 : Nat) : ZMod p448) + ((s3f / 2 ^ 56 : Nat) : ZMod p448) + ((s7f / 2 ^ 56 : Nat) : ZMod p448) := by
      rw [hmidN_def]; simp only [Nat.cast_add, add_assoc]
    have hz_s3f : (s3f : ZMod p448) = ((s2 / 2 ^ 56 : Nat) : ZMod p448) + 2 * ((s3_lo % 2 ^ 55 : Nat) : ZMod p448) := by
      rw [hs3f_def]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hz_s7f : (s7f : ZMod p448) = ((s6 / 2 ^ 56 : Nat) : ZMod p448) + 2 * ((s3_hi % 2 ^ 55 : Nat) : ZMod p448) := by
      rw [hs7f_def]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hz_s0 : (s0 : ZMod p448) = ((s3_hi / 2 ^ 55 : Nat) : ZMod p448) +
        2 * ((a1 : ZMod p448) * a7 + a5 * a3 + a5 * a7) + (2 * a2 * a6 + a6 * a6) + a0 * a0 + a4 * a4 := by
      rw [hs0_def]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hz_s4 : (s4 : ZMod p448) = ((s3_lo / 2 ^ 55 : Nat) : ZMod p448) + ((s3_hi / 2 ^ 55 : Nat) : ZMod p448) +
        2 * ((a1 : ZMod p448) + a5) * (a3 + a7) + 2 * a5 * a7 + (a2 + a6) * (a2 + a6) + a6 * a6 + 2 * a0 * a4 + a4 * a4 := by
      rw [hs4_def]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hz_s1 : (s1 : ZMod p448) = ((s0 / 2 ^ 56 : Nat) : ZMod p448) +
        2 * ((a2 : ZMod p448) * a7 + a6 * a3 + a6 * a7) + 2 * a4 * a5 + 2 * a0 * a1 := by
      rw [hs1_def]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hz_s5 : (s5 : ZMod p448) = ((s4 / 2 ^ 56 : Nat) : ZMod p448) +
        2 * (a6 : ZMod p448) * a7 + 2 * (a2 + a6) * (a3 + a7) + 2 * (a0 * a5 + a4 * a1 + a4 * a5) := by
      rw [hs5_def]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hz_s2 : (s2 : ZMod p448) = ((s1 / 2 ^ 56 : Nat) : ZMod p448) +
        (2 * (a3 : ZMod p448) * a7 + a7 * a7) + 2 * a4 * a6 + a5 * a5 + 2 * a0 * a2 + a1 * a1 := by
      rw [hs2_def]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hz_s6 : (s6 : ZMod p448) = ((s5 / 2 ^ 56 : Nat) : ZMod p448) +
        (a7 : ZMod p448) * a7 + (a3 + a7) * (a3 + a7) + 2 * (a0 * a6 + a4 * a2 + a4 * a6) + (2 * a1 * a5 + a5 * a5) := by
      rw [hs6_def]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hz_s3_lo : (s3_lo : ZMod p448) = (a4 : ZMod p448) * a7 + a5 * a6 + a0 * a3 + a1 * a2 := by
      rw [hs3_lo_def]; simp only [Nat.cast_add, Nat.cast_mul]
    have hz_s3_hi : (s3_hi : ZMod p448) = ((a0 : ZMod p448) * a7 + a4 * a3 + a4 * a7) + (a1 * a6 + a5 * a2 + a5 * a6) := by
      rw [hs3_hi_def]; simp only [Nat.cast_add, Nat.cast_mul]
    exact @openssl_square_zmod_id (ZMod p448) _ R56 R56_eight
      (a0 : ZMod p448) (a1 : ZMod p448) (a2 : ZMod p448) (a3 : ZMod p448)
      (a4 : ZMod p448) (a5 : ZMod p448) (a6 : ZMod p448) (a7 : ZMod p448)
      (s3_lo : ZMod p448) ((s3_lo % 2 ^ 55 : Nat) : ZMod p448) ((s3_lo / 2 ^ 55 : Nat) : ZMod p448)
      (s3_hi : ZMod p448) ((s3_hi % 2 ^ 55 : Nat) : ZMod p448) ((s3_hi / 2 ^ 55 : Nat) : ZMod p448)
      (s0 : ZMod p448) ((s0 % 2 ^ 56 : Nat) : ZMod p448) ((s0 / 2 ^ 56 : Nat) : ZMod p448)
      (s1 : ZMod p448) ((s1 % 2 ^ 56 : Nat) : ZMod p448) ((s1 / 2 ^ 56 : Nat) : ZMod p448)
      (s2 : ZMod p448) ((s2 % 2 ^ 56 : Nat) : ZMod p448) ((s2 / 2 ^ 56 : Nat) : ZMod p448)
      (s3f : ZMod p448) ((s3f % 2 ^ 56 : Nat) : ZMod p448) ((s3f / 2 ^ 56 : Nat) : ZMod p448)
      (s4 : ZMod p448) ((s4 % 2 ^ 56 : Nat) : ZMod p448) ((s4 / 2 ^ 56 : Nat) : ZMod p448)
      (s5 : ZMod p448) ((s5 % 2 ^ 56 : Nat) : ZMod p448) ((s5 / 2 ^ 56 : Nat) : ZMod p448)
      (s6 : ZMod p448) ((s6 % 2 ^ 56 : Nat) : ZMod p448) ((s6 / 2 ^ 56 : Nat) : ZMod p448)
      (s7f : ZMod p448) ((s7f % 2 ^ 56 : Nat) : ZMod p448) ((s7f / 2 ^ 56 : Nat) : ZMod p448)
      (lowN : ZMod p448) ((lowN % 2 ^ 56 : Nat) : ZMod p448) ((lowN / 2 ^ 56 : Nat) : ZMod p448)
      (midN : ZMod p448) ((midN % 2 ^ 56 : Nat) : ZMod p448) ((midN / 2 ^ 56 : Nat) : ZMod p448)
      (div_mod_56_zmod lowN) (div_mod_56_zmod midN)
      (div_mod_56_zmod s0) (div_mod_56_zmod s1) (div_mod_56_zmod s2) (div_mod_56_zmod s3f)
      (div_mod_56_zmod s4) (div_mod_56_zmod s5) (div_mod_56_zmod s6) (div_mod_56_zmod s7f)
      (hdm55 s3_lo) (hdm55 s3_hi)
      hz_lowN hz_midN hz_s3f hz_s7f hz_s0 hz_s4 hz_s1 hz_s5 hz_s2 hz_s6 hz_s3_lo hz_s3_hi

/-! ## `low::p448::Field` and `low::p448::Loose` methods -/

theorem feVal_ZERO : feVal fiat_p448_tight_field_element.ZERO = 0 := by
  rw [feVal_expand]; simp [fiat_p448_tight_field_element.ZERO, Array.repeat]

theorem feTight_ZERO : FeTight fiat_p448_tight_field_element.ZERO := by
  intro i hi; unfold fiat_p448_tight_field_element.ZERO
  interval_cases i <;> decide

@[step]
theorem Field.small_spec (n : U16) :
    fiat_p448_tight_field_element.small n ⦃ r =>
      FeTight r ∧ feVal r = (n.val : ZMod p448) ⦄ := by
  unfold fiat_p448_tight_field_element.small fiat_p448_tight_field_element.ZERO
  simp only [lift]
  step as ⟨a1, ha1⟩
  have hn : n.val < 2 ^ 16 := by scalar_tac
  have hcast : (UScalar.cast .U64 n).val = n.val := u64_cast_u16_val n
  constructor
  · intro i hi
    by_cases h0 : i = 0
    · subst h0
      rw [ha1, array_set_getElem!_eq _ _ _ (by simp [UScalar.ofNatCore_val_eq]) (by simp [UScalar.ofNatCore_val_eq]), hcast]
      omega
    · rw [ha1, array_set_getElem!_ne _ _ _ (by simp [UScalar.ofNatCore_val_eq]; omega)]
      interval_cases i <;> decide
  · rw [feVal_expand, ha1]
    simp [Array.repeat, hcast]

@[step]
theorem Field.ONE_spec :
    fiat_p448_tight_field_element.ONE ⦃ r => FeTight r ∧ feVal r = 1 ⦄ := by
  unfold fiat_p448_tight_field_element.ONE
  step with Field.small_spec 1#u16 as ⟨r, hrt, hrv⟩
  exact ⟨hrt, by simpa using hrv⟩

@[step]
theorem Field.from_u56_limbs_spec (limbs : Std.Array U64 8#usize) :
    fiat_p448_tight_field_element.from_u56_limbs limbs ⦃ r => r = limbs ⦄ := by
  unfold fiat_p448_tight_field_element.from_u56_limbs
  simp [WP.spec_ok]

@[step]
theorem Field.decode_spec (bytes : Std.Array U8 56#usize) :
    fiat_p448_tight_field_element.decode bytes ⦃ r =>
      FeTight r ∧ feVal r = (leNat bytes.val : ZMod p448) ⦄ := by
  unfold fiat_p448_tight_field_element.decode
  exact fiat_p448_from_bytes_spec _ bytes

@[step]
theorem Field.encode_spec (a : Field) (ha : FeTight a) :
    fiat_p448_tight_field_element.encode a ⦃ r =>
      leNat r.val = feNat a % p448 ∧
      (leNat r.val : ZMod p448) = feVal a ∧
      leNat r.val < p448 ⦄ := by
  unfold fiat_p448_tight_field_element.encode
  step with fiat_p448_to_bytes_spec _ a ha as ⟨r, hr⟩
  refine ⟨hr, ?_, ?_⟩
  · rw [hr, ZMod.natCast_mod]; rfl
  · rw [hr]; exact Nat.mod_lt _ (by unfold p448; decide)

@[step]
theorem Field.select_spec (a b : Field) (bit : U8) (hbit : bit.val ≤ 1) :
    fiat_p448_tight_field_element.select a b bit ⦃ r =>
      r = if bit.val = 0 then a else b ⦄ := by
  unfold fiat_p448_tight_field_element.select
  step with fiat_p448_selectznz_spec _ bit a b hbit as ⟨r, hr⟩
  exact hr

@[step]
theorem Field.add_spec (a b : Field) (ha : FeTight a) (hb : FeTight b) :
    fiat_p448_tight_field_element.add a b ⦃ r =>
      FeLoose r ∧ feVal r = feVal a + feVal b ⦄ := by
  unfold fiat_p448_tight_field_element.add
  exact fiat_p448_add_spec _ a b ha hb

@[step]
theorem Field.sub_spec (a b : Field) (ha : FeTight a) (hb : FeTight b) :
    fiat_p448_tight_field_element.sub a b ⦃ r =>
      FeLoose r ∧ feVal r = feVal a - feVal b ⦄ := by
  unfold fiat_p448_tight_field_element.sub
  exact fiat_p448_sub_spec _ a b ha hb

@[step]
theorem Field.loose_spec (a : Field) (ha : FeTight a) :
    fiat_p448_tight_field_element.loose a ⦃ r =>
      r = a ∧ FeLoose r ⦄ := by
  unfold fiat_p448_tight_field_element.loose
  exact fiat_p448_relax_spec _ a ha

/-! Each iteration splits 39081 times one loose limb at bit 56. The final
carry has weight R⁸, so the last two additions give it weights 1 and R⁴. -/

private def a24Carry (e : Loose) : Nat → Nat
  | 0 => 0
  | i + 1 => e.val[i]!.val * 39081 / 2 ^ 56

private theorem a24Carry_bound (e : Loose) (he : FeLoose e) (i : Nat) (hi : i ≤ 8) :
    a24Carry e i ≤ 117243 := by
  cases i with
  | zero => simp [a24Carry]
  | succ i =>
    have := he i (by omega)
    rw [a24Carry]
    omega

private def a24Limb (a : Field) (e : Loose) (i : Nat) : Nat :=
  a.val[i]!.val + e.val[i]!.val * 39081 % 2 ^ 56 + a24Carry e i

private theorem a24Limb_bound (a : Field) (e : Loose) (ha : FeTight a) (he : FeLoose e)
    (i : Nat) (hi : i < 8) : a24Limb a e i ≤ 2 * 2 ^ 56 + 117243 := by
  have := ha i hi
  have hc := a24Carry_bound e he i (by omega)
  unfold a24Limb
  omega

private theorem a24Limb_val (a : Field) (e : Loose) (i : Nat) :
    (a24Limb a e i : ZMod p448) =
      a.val[i]!.val + (a24_448 : ZMod p448) * e.val[i]!.val +
        a24Carry e i - R56 * a24Carry e (i + 1) := by
  have h := div_mod_56_zmod (e.val[i]!.val * 39081)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [a24Limb, Nat.cast_add, Nat.cast_add, show a24Carry e (i+1) = e.val[i]!.val * 39081 / 2 ^ 56 by rfl, a24_448, Nat.cast_ofNat]
  linear_combination h

private theorem a24Value (a : Field) (e r : Loose)
    (hr : ∀ i < 8, r.val[i]!.val = a24Limb a e i + if i = 0 ∨ i = 4 then a24Carry e 8 else 0) :
    feVal r = feVal a + (a24_448 : ZMod p448) * feVal e := by
  rw [feVal_expand, feVal_expand, feVal_expand]
  simp only [hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
    hr 4 (by decide), hr 5 (by decide), hr 6 (by decide), hr 7 (by decide),
    Nat.cast_add, a24Limb_val, show a24Carry e 0 = 0 by rfl]
  norm_num only [or_self, true_or, or_true, ↓reduceIte, Nat.cast_zero]
  linear_combination -(a24Carry e 8 : ZMod p448) * R56_eight

private theorem a24Loop (a : Field) (e : Loose) (ha : FeTight a) (he : FeLoose e) :
    fiat_p448_tight_field_element.add_a24_loop
      { start := 0#usize, «end» := 8#usize } e a 0#u64 ⦃ r =>
      (∀ i < 8, r.1.val[i]!.val = a24Limb a e i) ∧ r.2.val = a24Carry e 8 ⦄ := by
  unfold fiat_p448_tight_field_element.add_a24_loop
  apply loop.spec_decr_nat
    (inv := fun (st : core.ops.range.Range Usize × Loose × Loose × U64) =>
      st.1.«end» = 8#usize ∧ st.1.start.val ≤ 8 ∧ st.2.1 = e ∧
      (∀ i < 8, st.2.2.1.val[i]!.val =
        if i < st.1.start.val then a24Limb a e i else a.val[i]!.val) ∧
      st.2.2.2.val = a24Carry e st.1.start.val)
    (measure := fun st => 8 - st.1.start.val)
  rotate_left 1
  · exact ⟨rfl, by simp, rfl, by simp, rfl⟩
  · rintro ⟨it, e', s, c⟩ ⟨hend, hle, heq, hs, hc⟩
    dsimp only at hend hle heq hs hc ⊢
    subst e'
    unfold fiat_p448_tight_field_element.add_a24_loop.body
    step with range_usize_next it.start it.«end» as ⟨o, it', hnext⟩
    rw [hend] at hnext
    by_cases hi : it.start.val < 8
    · simp only [UScalar.ofNatCore_val_eq, hi, ↓reduceIte] at hnext
      obtain ⟨ho, hn, hend'⟩ := hnext
      rw [ho]
      dsimp only
      have he' := he it.start.val hi
      have ha' := ha it.start.val hi
      have hc' := a24Carry_bound e he it.start.val hle
      step as ⟨x, hx⟩
      have hx' : x.val = e.val[it.start.val]!.val := by
        rw [hx, ← getElem!_pos _ _ (by rw [e.property]; exact hi)]
      simp only [lift, core.convert.num.FromU128U64.from,
        fiat_p448_tight_field_element.add_a24.BITS, low.p448.LIMBS]
      step as ⟨y, hy⟩
      step as ⟨bits, hb⟩
      have hb' : bits.val = 56 := by scalar_tac
      step as ⟨radix, hr⟩
      step as ⟨mask, hm⟩
      have hm' : mask.val = 2 ^ 56 - 1 := by scalar_tac
      have hy' : y.val = a.val[it.start.val]!.val := by
        rw [hy, ← getElem!_pos _ _ (by rw [s.property]; exact hi)]
        simpa using hs it.start.val hi
      step as ⟨s', hs'⟩
      step as ⟨q, hq⟩
      let p := core.num.U128.wrapping_mul (UScalar.cast .U128 x) 39081#u128
      have hp : p.val = e.val[it.start.val]!.val * 39081 := by
        have hp' : p.val = ((UScalar.cast .U128 x).val * 39081) % 2 ^ 128 :=
          BitVec.toNat_mul _ _
        rw [hp', u128_cast_u64_val, hx', Nat.mod_eq_of_lt (by omega)]
      have hm'' : (p &&& mask).val = e.val[it.start.val]!.val * 39081 % 2 ^ 56 := by
        rw [UScalar.val_and, hm', hp, Nat.and_two_pow_sub_one_eq_mod]
      have hq' : q.val = e.val[it.start.val]!.val * 39081 / 2 ^ 56 := by
        change q.val = p.val >>> bits.val at hq
        rw [hq, hb', hp, Nat.shiftRight_eq_div_pow]
      refine ⟨hend', by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [hs']
        by_cases heq : j = it.start.val
        · subst j
          rw [array_set_getElem!_eq _ _ _ rfl hi, ite_eq_left (by omega)]
          change (core.num.U64.wrapping_add (core.num.U64.wrapping_add y
            (UScalar.cast .U64 (p &&& mask))) c).val = _
          rw [u64_wadd_val, u64_wadd_val, hy', u64_cast_u128_val, hm'', hc, a24Limb]
          omega
        · rw [array_set_getElem!_ne _ _ _ (Ne.symm heq), hs j hj]
          split_ifs <;> first | rfl | omega
      · rw [u64_cast_u128_val, hq', hn, a24Carry, Nat.mod_eq_of_lt (by omega)]
    · simp only [UScalar.ofNatCore_val_eq, hi, ↓reduceIte] at hnext
      rw [hnext.1]
      simp only [WP.spec_ok]
      have h8 : it.start.val = 8 := by omega
      rw [h8] at hs hc
      exact ⟨fun i h => by simpa [h] using hs i h, hc⟩

@[step]
theorem Field.add_a24_spec (a : Field) (e : Loose) (ha : FeTight a) (he : FeLoose e) :
    fiat_p448_tight_field_element.add_a24 a e ⦃ r =>
      FeLoose r ∧ feVal r = feVal a + (a24_448 : ZMod p448) * feVal e ⦄ := by
  unfold fiat_p448_tight_field_element.add_a24
  step with Field.loose_spec a ha as ⟨s, hs, _⟩
  subst s
  simp only [low.p448.LIMBS, lift]
  step with a24Loop a e ha he as ⟨t, c, ht, hc⟩
  step as ⟨x, hx⟩
  step as ⟨t1, ht1⟩
  step as ⟨i, hi⟩
  have hi' : i.val = 4 := by scalar_tac
  step as ⟨y, hy⟩
  step as ⟨r, hr⟩
  have hx' : x.val = a24Limb a e 0 := by rw [hx]; simpa using ht 0 (by decide)
  have hy' : y.val = a24Limb a e 4 := by
    rw [hy, ← getElem!_pos _ _ (by rw [t1.property]; simp [hi']), hi', ht1,
      array_set_getElem!_ne _ _ _ (by decide), ht 4 (by decide)]
  have hc' := a24Carry_bound e he 8 le_rfl
  have hout : ∀ j < 8, r.val[j]!.val =
      a24Limb a e j + if j = 0 ∨ j = 4 then a24Carry e 8 else 0 := by
    intro j hj
    have hb := a24Limb_bound a e ha he j hj
    rw [hr]
    by_cases h4 : j = 4
    · subst j
      rw [array_set_getElem!_eq _ _ _ hi'.symm (by simp [hi']), u64_wadd_val,
        hy', hc, ite_eq_left (Or.inr rfl), Nat.mod_eq_of_lt (by omega)]
    rw [array_set_getElem!_ne _ _ _ (by omega), ht1]
    by_cases h0 : j = 0
    · subst j
      rw [array_set_getElem!_eq t 0#usize _ (j := 0) rfl (by decide), u64_wadd_val,
        hx', hc, ite_eq_left (Or.inl rfl), Nat.mod_eq_of_lt (by omega)]
    rw [array_set_getElem!_ne _ _ _ (by simp [Ne.symm h0]), ht j hj, ite_eq_right (by tauto), add_zero]
  refine ⟨?_, a24Value a e r hout⟩
  intro j hj
  rw [hout j hj]
  have := a24Limb_bound a e ha he j hj
  split <;> omega

@[step]
theorem Loose.carry_spec (a : Loose) (ha : FeLoose a) :
    fiat_p448_loose_field_element.carry a ⦃ r =>
      FeTight r ∧ feVal r = feVal a ⦄ := by
  unfold fiat_p448_loose_field_element.carry
  exact fiat_p448_carry_spec _ a ha

@[step]
theorem Loose.mul_spec (a b : Loose) (ha : FeLoose a) (hb : FeLoose b) :
    fiat_p448_loose_field_element.mul a b ⦃ r =>
      FeTight r ∧ feVal r = feVal a * feVal b ⦄ := by
  unfold fiat_p448_loose_field_element.mul
  exact openssl_mul_spec a b ha hb

@[step]
theorem Loose.square_spec (a : Loose) (ha : FeLoose a) :
    fiat_p448_loose_field_element.square a ⦃ r =>
      FeTight r ∧ feVal r = feVal a * feVal a ⦄ := by
  unfold fiat_p448_loose_field_element.square
  exact openssl_square_spec a ha

@[step]
theorem Field.mul_spec (a b : Field) (ha : FeTight a) (hb : FeTight b) :
    fiat_p448_tight_field_element.mul a b ⦃ r =>
      FeTight r ∧ feVal r = feVal a * feVal b ⦄ := by
  unfold fiat_p448_tight_field_element.mul
  step with Field.loose_spec a ha as ⟨la, hla_eq, hla⟩
  step with Field.loose_spec b hb as ⟨lb, hlb_eq, hlb⟩
  step with Loose.mul_spec la lb hla hlb as ⟨r, hrt, hrv⟩
  exact ⟨hrt, by rw [hrv, hla_eq, hlb_eq]⟩

@[step]
theorem Field.neg_spec (a : Field) (ha : FeTight a) :
    fiat_p448_tight_field_element.neg a ⦃ r =>
      FeTight r ∧ feVal r = -feVal a ⦄ := by
  unfold fiat_p448_tight_field_element.neg
  step with fiat_p448_opp_spec _ a ha as ⟨neg, hneg_l, hneg_v⟩
  step with Loose.carry_spec neg hneg_l as ⟨r, hrt, hrv⟩
  exact ⟨hrt, by rw [hrv, hneg_v]⟩

/-! ## `ct::is_zero`, `ct_equal_word`, `ct_eq`, `is_zero`, `is_odd`, `canonical` -/

@[step]
theorem ct_is_zero_spec (x : U64) :
    rind.x86_64.p448.low.ct.is_zero x ⦃ r => r.val = if x.val = 0 then 1 else 0 ⦄ :=
  rind.x86_64.is_zero_spec x

@[step]
theorem ct_equal_word_spec (a b : Slice U8) (hlen : a.length = b.length) :
    rind.x86_64.p448.low.generic.ct_equal.ct_equal_word a b ⦃ r =>
      r.val = if a.val = b.val then 1 else 0 ⦄ := by
  unfold rind.x86_64.p448.low.generic.ct_equal.ct_equal_word rind.x86_64.p448.low.entry.Entry.assert_held
  have hlen_eq : (Slice.len a != Slice.len b) = false := by
    simp [Slice.len, hlen]
  simp only [hlen_eq, Bool.false_eq_true, ↓reduceIte]
  have hlen16 (s : Slice U8) : (Slice.len s = 16#usize) = (s.length = 16) :=
    propext ⟨fun h => by simpa using congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  unfold core.array.TryFromSharedArraySlice.try_from
  simp only [hlen16]
  by_cases h16 : a.length = 16
  · have hb16 : b.length = 16 := by omega
    simp only [h16, hb16, ↓reduceDIte]
    step with rind.x86_64.ct_compare_16_spec as ⟨d, hd⟩
    apply rind.x86_64.ct_equal_diff
    simpa using hd
  · have hb16 : b.length ≠ 16 := by omega
    simp only [h16, hb16, ↓reduceDIte]
    step with rind.x86_64.ct_compare_bytes_spec a b as ⟨d, hd⟩
    apply rind.x86_64.ct_equal_diff
    rw [core.convert.num.FromUsizeU8.from_val_eq, hd, ← hlen, Nat.min_self,
      List.take_of_length_le (by simp [Slice.length]),
      List.take_of_length_le (by simp [Slice.length, hlen])]

@[step]
theorem Field.ct_eq_spec (a b : Field) (ha : FeTight a) (hb : FeTight b) :
    fiat_p448_tight_field_element.ct_eq a b ⦃ r =>
      r.val = if feVal a = feVal b then 1 else 0 ⦄ := by
  unfold fiat_p448_tight_field_element.ct_eq
  step with Field.encode_spec a ha as ⟨ba, hba_n, hba_z, hba_lt⟩
  simp only [lift]
  step with Field.encode_spec b hb as ⟨bb, hbb_n, hbb_z, hbb_lt⟩
  step with ct_equal_word_spec (Array.to_slice ba) (Array.to_slice bb) (by simp) as ⟨r, hr⟩
  rw [hr]
  have hiff : ba.val = bb.val ↔ feVal a = feVal b := by
    constructor
    · intro heq; rw [← hba_z, ← hbb_z, heq]
    · intro heq
      have hmod : leNat ba.val = leNat bb.val := by
        have h1 : (leNat ba.val : ZMod p448) = (leNat bb.val : ZMod p448) := by rw [hba_z, hbb_z, heq]
        have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
        rwa [Nat.mod_eq_of_lt hba_lt, Nat.mod_eq_of_lt hbb_lt] at h2
      exact leNat_inj ba.val bb.val (by simp) hmod
  simp only [Array.val_to_slice, hiff]

@[step]
theorem Field.is_zero_spec (a : Field) (ha : FeTight a) :
    fiat_p448_tight_field_element.is_zero a ⦃ r =>
      r.val = if feVal a = 0 then 1 else 0 ⦄ := by
  unfold fiat_p448_tight_field_element.is_zero
  step with Field.ct_eq_spec a fiat_p448_tight_field_element.ZERO ha feTight_ZERO as ⟨r, hr⟩
  rwa [feVal_ZERO] at hr

@[step]
theorem Field.is_odd_spec (a : Field) (ha : FeTight a) :
    fiat_p448_tight_field_element.is_odd a ⦃ b =>
      b = decide ((feVal a).val % 2 = 1) ⦄ := by
  unfold fiat_p448_tight_field_element.is_odd
  step with Field.encode_spec a ha as ⟨ba, hba_n, hba_z, hba_lt⟩
  step as ⟨b0, hb0⟩
  simp only [lift]
  have hmod2 : (leNat ba.val) % 2 = b0.val % 2 := by
    have hlen : ba.val.length = 56 := by simp
    cases hlist : ba.val with
    | nil => simp [hlist] at hlen
    | cons x xs =>
      have hx : b0 = x := by
        have hget : (ba.val)[0]! = x := by rw [hlist]; rfl
        have hb0' : b0 = (ba.val)[0]! := by rw [hb0]; simp
        rw [hb0', hget]
      simp only [leNat, List.map_cons, Nat.ofDigits_cons, hx]; omega
  have hval_eq : (feVal a).val = leNat ba.val := by
    rw [← hba_z, ZMod.val_natCast, Nat.mod_eq_of_lt hba_lt]
  have hand : (b0 &&& 1#u8).val = b0.val % 2 := by
    simp only [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod b0.val 1
  rw [hval_eq, hmod2]
  by_cases h1 : b0.val % 2 = 1
  · have : b0 &&& 1#u8 = 1#u8 := by apply UScalar.eq_of_val_eq; rw [hand, h1]; rfl
    simp [this, h1]
  · have : b0 &&& 1#u8 ≠ 1#u8 := by intro heq; have := congrArg UScalar.val heq; rw [hand] at this; exact h1 this
    simp [this, h1]

@[step]
theorem Field.canonical_spec (bytes : Std.Array U8 56#usize) :
    fiat_p448_tight_field_element.canonical bytes ⦃ res =>
      if leNat bytes.val < p448 then
        ∃ r, res = some r ∧ FeTight r ∧ feVal r = (leNat bytes.val : ZMod p448)
      else
        res = none ⦄ := by
  unfold fiat_p448_tight_field_element.canonical
  step with Field.decode_spec bytes as ⟨x, hxt, hxv⟩
  step with Field.encode_spec x hxt as ⟨enc, henc_n, henc_z, henc_lt⟩
  step with array_u8_eq_spec enc bytes as ⟨b, hb⟩
  unfold core.bool.Bool.then_some
  simp only [WP.spec_ok]
  have hiff : enc.val = bytes.val ↔ leNat bytes.val < p448 := by
    constructor
    · intro heq; rw [← heq]; exact henc_lt
    · intro hlt
      have hmod : leNat enc.val = leNat bytes.val := by
        have h1 : (leNat enc.val : ZMod p448) = (leNat bytes.val : ZMod p448) := by rw [henc_z, hxv]
        have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
        rwa [Nat.mod_eq_of_lt henc_lt, Nat.mod_eq_of_lt hlt] at h2
      exact leNat_inj enc.val bytes.val (by simp) hmod
  by_cases hlt : leNat bytes.val < p448
  · have hb_t : b = true := hb.mpr (hiff.mpr hlt)
    simp [hlt, hb_t]; exact ⟨hxt, hxv⟩
  · have hb_f : b = false := by
      cases hb_eq : b
      · rfl
      · exfalso; exact hlt (hiff.mp (hb.mp hb_eq))
    simp [hlt, hb_f]

/-! ## `squares`, `inverse_sqrt`, `invert`, `sqrt_ratio` -/

@[step]
theorem Field.squares_spec (a : Field) (n : Usize) (ha : FeTight a) :
    fiat_p448_tight_field_element.squares a n ⦃ r =>
      FeTight r ∧ feVal r = (feVal a) ^ (2 ^ n.val) ⦄ := by
  unfold fiat_p448_tight_field_element.squares fiat_p448_tight_field_element.squares_loop
  apply loop.spec_decr_nat
    (inv := fun st =>
      st.1.«end» = n ∧ st.1.start.val ≤ n.val ∧
      FeTight st.2 ∧ feVal st.2 = (feVal a) ^ (2 ^ st.1.start.val))
    (measure := fun st => n.val - st.1.start.val)
  rotate_left 1
  · exact ⟨rfl, Nat.zero_le _, ha, by simp⟩
  · rintro ⟨iter, cur⟩ ⟨hend, hle, hcur_t, hcur_v⟩
    dsimp only at hend hle hcur_t hcur_v ⊢
    unfold fiat_p448_tight_field_element.squares_loop.body
    step with range_usize_next iter.start iter.«end» as ⟨o, iter1, hnext⟩
    rw [hend] at hnext
    by_cases hlt : iter.start.val < n.val
    · simp only [hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, hstart1, hend1⟩
      rw [ho]
      dsimp only
      step with Field.loose_spec cur hcur_t as ⟨lcur, hlcur_eq, hlcur⟩
      step with Loose.square_spec lcur hlcur as ⟨cur1, hcur1_t, hcur1_v⟩
      refine ⟨hend1, by omega, hcur1_t, ?_, by omega⟩
      rw [hcur1_v, hlcur_eq, hcur_v, hstart1, pow_succ, mul_two, pow_add]
    · simp only [hlt, ↓reduceIte] at hnext
      rcases hnext with ⟨ho, _⟩
      rw [ho]
      simp only [WP.spec_ok]
      have hdone : iter.start.val = n.val := by omega
      rw [hdone] at hcur_v
      exact ⟨hcur_t, hcur_v⟩

private theorem zmod_pow_p448_sub_two (x : ZMod p448) : x ^ (p448 - 2) = x⁻¹ := by
  have : Fact (Nat.Prime p448) := ⟨p448_prime⟩
  by_cases hx : x = 0
  · subst hx
    have hne : p448 - 2 ≠ 0 := by unfold p448; decide
    rw [zero_pow hne, inv_zero]
  · have hflt : x ^ (p448 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
    have hsplit : p448 - 1 = (p448 - 2) + 1 := by unfold p448; decide
    rw [hsplit, pow_succ] at hflt
    exact eq_inv_of_mul_eq_one_left hflt

private theorem euler_inv_sqrt_448 (x : ZMod p448) :
    ((x ^ ((p448 - 3) / 4)) ^ 2 * x = 1 ↔ x ≠ 0 ∧ IsSquare x) := by
  have : Fact (Nat.Prime p448) := ⟨p448_prime⟩
  have h4 : (p448 - 3) / 4 * 2 + 1 = (p448 - 1) / 2 := by unfold p448; decide +kernel
  have h2 : 2 * ((p448 - 1) / 2) = p448 - 1 := by unfold p448; decide +kernel
  have hpow : (x ^ ((p448 - 3) / 4)) ^ 2 * x = x ^ ((p448 - 1) / 2) := by
    rw [← pow_mul, ← pow_succ, h4]
  constructor
  · intro h1
    have hx0 : x ≠ 0 := by intro h; subst h; simp at h1
    refine ⟨hx0, ⟨(x ^ ((p448 - 3) / 4))⁻¹, ?_⟩⟩
    rw [← sq, inv_pow]
    exact eq_inv_of_mul_eq_one_right h1
  · rintro ⟨hx0, ⟨y, rfl⟩⟩
    have hy0 : y ≠ 0 := by intro h; subst h; exact hx0 (by simp)
    rw [hpow, ← sq, ← pow_mul, h2]
    exact ZMod.pow_card_sub_one_eq_one hy0

@[step]
theorem Field.inverse_sqrt_spec (a : Field) (ha : FeTight a) :
    fiat_p448_tight_field_element.inverse_sqrt a ⦃ r =>
      FeTight r ∧ feVal r = (feVal a) ^ ((p448 - 3) / 4) ⦄ := by
  unfold fiat_p448_tight_field_element.inverse_sqrt
  set x := feVal a
  step with Field.squares_spec a 1#usize ha as ⟨f0, hf0t, hf0⟩
  step with Field.mul_spec f0 a hf0t ha as ⟨x2, hx2t, hx2⟩
  have e2 : feVal x2 = x ^ (2 ^ 2 - 1) := by rw [hx2, hf0]; ring
  step with Field.squares_spec x2 1#usize hx2t as ⟨f1, hf1t, hf1⟩
  step with Field.mul_spec f1 a hf1t ha as ⟨x3, hx3t, hx3⟩
  have e3 : feVal x3 = x ^ (2 ^ 3 - 1) := by rw [hx3, hf1, e2]; ring
  step with Field.squares_spec x3 3#usize hx3t as ⟨f2, hf2t, hf2⟩
  step with Field.mul_spec f2 x3 hf2t hx3t as ⟨x6, hx6t, hx6⟩
  have e6 : feVal x6 = x ^ (2 ^ 6 - 1) := by rw [hx6, hf2, e3, ← pow_mul, ← pow_add]; congr 1
  step with Field.squares_spec x6 6#usize hx6t as ⟨f3, hf3t, hf3⟩
  step with Field.mul_spec f3 x6 hf3t hx6t as ⟨x12, hx12t, hx12⟩
  have e12 : feVal x12 = x ^ (2 ^ 12 - 1) := by rw [hx12, hf3, e6, ← pow_mul, ← pow_add]; congr 1
  step with Field.squares_spec x12 12#usize hx12t as ⟨f4, hf4t, hf4⟩
  step with Field.mul_spec f4 x12 hf4t hx12t as ⟨x24, hx24t, hx24⟩
  have e24 : feVal x24 = x ^ (2 ^ 24 - 1) := by rw [hx24, hf4, e12, ← pow_mul, ← pow_add]; congr 1
  step with Field.squares_spec x24 24#usize hx24t as ⟨f5, hf5t, hf5⟩
  step with Field.mul_spec f5 x24 hf5t hx24t as ⟨x48, hx48t, hx48⟩
  have e48 : feVal x48 = x ^ (2 ^ 48 - 1) := by rw [hx48, hf5, e24, ← pow_mul, ← pow_add]; congr 1
  step with Field.squares_spec x48 6#usize hx48t as ⟨f6, hf6t, hf6⟩
  step with Field.mul_spec f6 x6 hf6t hx6t as ⟨x54, hx54t, hx54⟩
  have e54 : feVal x54 = x ^ (2 ^ 54 - 1) := by rw [hx54, hf6, e48, e6, ← pow_mul, ← pow_add]; congr 1
  step with Field.squares_spec x54 1#usize hx54t as ⟨f7, hf7t, hf7⟩
  step with Field.mul_spec f7 a hf7t ha as ⟨x55, hx55t, hx55⟩
  have e55 : feVal x55 = x ^ (2 ^ 55 - 1) := by rw [hx55, hf7, e54, ← pow_mul, ← pow_succ]; congr 1
  step with Field.squares_spec x55 55#usize hx55t as ⟨f8, hf8t, hf8⟩
  step with Field.mul_spec f8 x55 hf8t hx55t as ⟨x110, hx110t, hx110⟩
  have e110 : feVal x110 = x ^ (2 ^ 110 - 1) := by rw [hx110, hf8, e55, ← pow_mul, ← pow_add]; congr 1
  step with Field.squares_spec x110 1#usize hx110t as ⟨f9, hf9t, hf9⟩
  step with Field.mul_spec f9 a hf9t ha as ⟨x111, hx111t, hx111⟩
  have e111 : feVal x111 = x ^ (2 ^ 111 - 1) := by rw [hx111, hf9, e110, ← pow_mul, ← pow_succ]; congr 1
  step with Field.squares_spec x111 111#usize hx111t as ⟨f10, hf10t, hf10⟩
  step with Field.mul_spec f10 x111 hf10t hx111t as ⟨x222, hx222t, hx222⟩
  have e222 : feVal x222 = x ^ (2 ^ 222 - 1) := by rw [hx222, hf10, e111, ← pow_mul, ← pow_add]; congr 1
  step with Field.squares_spec x222 1#usize hx222t as ⟨f11, hf11t, hf11⟩
  step with Field.mul_spec f11 a hf11t ha as ⟨x223, hx223t, hx223⟩
  have e223 : feVal x223 = x ^ (2 ^ 223 - 1) := by rw [hx223, hf11, e222, ← pow_mul, ← pow_succ]; congr 1
  step with Field.squares_spec x223 223#usize hx223t as ⟨f12, hf12t, hf12⟩
  step with Field.mul_spec f12 x222 hf12t hx222t as ⟨out, houtt, hout⟩
  refine ⟨houtt, ?_⟩
  rw [hout, hf12, e223, e222, ← pow_mul, ← pow_add]
  congr 1

@[step]
theorem Field.invert_spec (a : Field) (ha : FeTight a) :
    fiat_p448_tight_field_element.invert a ⦃ r =>
      FeTight r ∧ feVal r = (feVal a)⁻¹ ⦄ := by
  unfold fiat_p448_tight_field_element.invert
  step with Field.inverse_sqrt_spec a ha as ⟨r0, hr0t, hr0⟩
  step with Field.squares_spec r0 2#usize hr0t as ⟨r1, hr1t, hr1⟩
  step with Field.mul_spec r1 a hr1t ha as ⟨out, houtt, hout⟩
  refine ⟨houtt, ?_⟩
  rw [hout, hr1, hr0, ← pow_mul, ← pow_succ, ← zmod_pow_p448_sub_two (feVal a)]
  congr 1

@[step]
theorem Field.sqrt_ratio_spec (u v : Field) (hu : FeTight u) (hv : FeTight v) (hv0 : feVal v ≠ 0) :
    fiat_p448_tight_field_element.sqrt_ratio u v ⦃ res =>
      FeTight res.1 ∧
      (res.2 = true ↔ IsSquare (feVal u / feVal v)) ∧
      (res.2 = true → (feVal res.1) ^ 2 * feVal v = feVal u) ⦄ := by
  have : Fact (Nat.Prime p448) := ⟨p448_prime⟩
  unfold fiat_p448_tight_field_element.sqrt_ratio
  step with Field.mul_spec u v hu hv as ⟨x, hxt, hxv⟩
  step with Field.inverse_sqrt_spec x hxt as ⟨inv_s, hinv_t, hinv_v⟩
  step with Field.loose_spec inv_s hinv_t as ⟨linv, hlinv_eq, hlinv⟩
  step with Loose.square_spec linv hlinv as ⟨sq_inv, hsq_t, hsq_v⟩
  step with Field.mul_spec sq_inv x hsq_t hxt as ⟨chk, hchk_t, hchk_v⟩
  step with Field.ONE_spec as ⟨one, hone_t, hone_v⟩
  step with Field.ct_eq_spec chk one hchk_t hone_t as ⟨i_eq, hi_eq⟩
  step with Field.is_zero_spec u hu as ⟨i_zu, hi_zu⟩
  step with Field.mul_spec inv_s u hinv_t hu as ⟨r, hrt, hrv⟩
  have hchk_eq : feVal chk = ((feVal x) ^ ((p448 - 3) / 4)) ^ 2 * feVal x := by
    rw [hchk_v, hsq_v, hlinv_eq, hinv_v, sq]
  by_cases hzu : feVal u = 0
  · have hzu1 : i_zu = 1#u64 := by apply UScalar.eq_of_val_eq; simp [hi_zu, hzu]
    simp only [hzu1, ↓reduceIte, WP.spec_ok]
    refine ⟨hrt, ?_, ?_⟩
    · simp [hzu]
    · intro _; rw [hrv, hzu, mul_zero, zero_pow (by norm_num), zero_mul]
  · have hzu0 : i_zu ≠ 1#u64 := by
      intro h; have := congrArg UScalar.val h; simp [hi_zu, hzu] at this
    simp only [hzu0, ↓reduceIte, WP.spec_ok]
    have hsq_iff : IsSquare (feVal u * feVal v) ↔ IsSquare (feVal u / feVal v) := by
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w / feVal v, ?_⟩
        field_simp [hv0]; linear_combination hw
      · rintro ⟨w, hw⟩
        refine ⟨w * feVal v, ?_⟩
        have h1 : w * w * feVal v = feVal u := by
          have := congrArg (· * feVal v) hw
          simpa [div_mul_cancel₀ _ hv0] using this.symm
        linear_combination -feVal v * h1
    have hi_iff : (i_eq = 1#u64) ↔ feVal chk = 1 := by
      constructor
      · intro h; have hv := congrArg UScalar.val h; simp [hi_eq, hone_v] at hv; exact hv
      · intro h; apply UScalar.eq_of_val_eq; simp [hi_eq, hone_v, h]
    refine ⟨hrt, ?_, ?_⟩
    · rw [decide_eq_true_eq, hi_iff, hchk_eq, euler_inv_sqrt_448, hxv, ← hsq_iff]
      exact ⟨fun h => h.2, fun h => ⟨mul_ne_zero hzu hv0, h⟩⟩
    · intro hok
      rw [decide_eq_true_eq, hi_iff, hchk_eq, hxv] at hok
      rw [hrv, hinv_v, hxv]
      linear_combination feVal u * hok

end rind.x86_64.curve448.Field
