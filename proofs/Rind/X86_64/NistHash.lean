import Rind.X86_64.HashToCurve
import Rind.NistGroup
import Rind.Nist
import Rind.LimbArray
import Rind.X86_64.P256Agree
import Rind.X86_64.P384Keygen
import Rind.P256Group
import Rind.P384Group
import Mathlib.NumberTheory.LucasLehmer
open Aeneas Aeneas.Std Result rind.spec

set_option exponentiation.threshold 576

namespace rind.x86_64

/-- Decode Jacobian coordinates to the affine group element of the NIST contracts. -/
def swuPoint {p : Nat} [Fact p.Prime] (x y z : ZMod p) : nist.Point :=
  if z = 0 then none else some ((x / z ^ 2).val, (y / z ^ 3).val)

/-- Complete addition of finite map outputs needs the incomplete assembly add
only when the affine abscissas differ. Equal points use doubling and opposite
points use infinity, regardless of what the incomplete add returned. -/
theorem sum_group {C : Type} (ops : mid.hash_to_curve.Curve C) (p : ℕ)
    [Fact p.Prime] [Fact (3 < p)] (repr : ZMod p → C) (a b z c₂ : ZMod p)
    (h : SwuField ops p repr a b z c₂) (x₀ y₀ z₀ x₁ y₁ z₁ ax ay az dx dy dz : ZMod p)
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (added : ops.add_points (triple repr x₀ y₀ z₀) (triple repr x₁ y₁ z₁) =
      ok (triple repr ax ay az))
    (doubled : ops.double_point (triple repr x₀ y₀ z₀) = ok (triple repr dx dy dz))
    (addCorrect : x₀ / z₀ ^ 2 ≠ x₁ / z₁ ^ 2 →
      swuPoint ax ay az = nist.add p (swuPoint x₀ y₀ z₀) (swuPoint x₁ y₁ z₁))
    (doubleCorrect : swuPoint dx dy dz = nist.add p (swuPoint x₀ y₀ z₀) (swuPoint x₀ y₀ z₀)) :
    ∃ x y z, mid.hash_to_curve.sum ops (triple repr x₀ y₀ z₀) (triple repr x₁ y₁ z₁) =
      ok (triple repr x y z) ∧
      swuPoint x y z = nist.add p (swuPoint x₀ y₀ z₀) (swuPoint x₁ y₁ z₁) := by
  rw [sum_spec ops p repr a b z c₂ h _ _ _ _ _ _ _ _ _ _ _ _ hz₀ hz₁ added doubled]
  by_cases hx : x₀ / z₀ ^ 2 = x₁ / z₁ ^ 2
  · by_cases hy : y₀ / z₀ ^ 3 = y₁ / z₁ ^ 3
    · refine ⟨dx, dy, dz, by simp [hx, hy], ?_⟩
      simpa only [swuPoint, hz₀, hz₁, ite_false, hx, hy] using doubleCorrect
    · refine ⟨ax, ay, 0, by simp [hx, hy], ?_⟩
      simp [swuPoint, hz₀, hz₁, nist.add_val, nist.addF, hx, hy]
  · exact ⟨ax, ay, az, by simp [hx], addCorrect hx⟩


/-- RFC 9380's P-256 suite constants decoded from rind's Montgomery limbs. -/
theorem p256_swu_constants :
    let value := fun (v : mid.p256.FieldElement) => wordsNat v.val * p256RInv % p256
    let c := value mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.SQRT_MINUS_Z
    value mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.ONE = 1 ∧
    value mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.A = p256 - 3 ∧
    value mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.B = b256 ∧
    value mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.Z = p256 - 10 ∧
    c ^ 2 % p256 = 10 := by decide +kernel

/-- The exceptional SWU abscissa has a square ordinate on P-256. -/
theorem p256_swu_exceptional :
    IsSquare (rind.spec.swu.g (-3 : ZMod p256) b256 (b256 / ((-10) * (-3)))) := by
  refine ⟨0xe5fb73d16791ce358fb5adb2d33668a3b24099fd8d401f6685e0e994fb4d756, ?_⟩
  decide +kernel

/-- RFC 9380's P-384 suite constants decoded from rind's Montgomery limbs. -/
theorem p384_swu_constants :
    let value := fun (v : mid.p384.FieldElement) => wordsNat v.val * p384RInv % p384
    let c := value mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.SQRT_MINUS_Z
    value mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.ONE = 1 ∧
    value mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.A = p384 - 3 ∧
    value mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.B = b384 ∧
    value mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.Z = p384 - 12 ∧
    c ^ 2 % p384 = 12 := by decide +kernel

/-- The exceptional SWU abscissa has a square ordinate on P-384. -/
theorem p384_swu_exceptional :
    IsSquare (rind.spec.swu.g (-3 : ZMod p384) b384 (b384 / ((-12) * (-3)))) := by
  refine ⟨0xf409ff49f8f12c68e973c9b47a385ac1cd9bb39c9a6f4c77137597adac5618d1b0be26d5f19a079aaac7bf09e36a5463, ?_⟩
  decide +kernel


/-- The P-521 modulus is the 521st-exponent Mersenne prime. -/
private theorem prime521 : Nat.Prime p521 :=
  lucas_lehmer_sufficiency 521 (by decide) (by norm_num)

local instance : Fact (Nat.Prime p521) := ⟨prime521⟩

/-- The exceptional SWU abscissa has a square ordinate on P-521. -/
theorem p521_swu_exceptional :
    IsSquare (rind.spec.swu.g (-3 : ZMod p521) b521 (b521 / ((-4) * (-3)))) := by
  refine ⟨0x1386c4faab4b9b73ecf30fe24c43a7626603ea9ac33ef6a2456332501e77d10f589f08f8a82959f40b2dd9132b2f24046121095b8eb1b71bd9749bd5aed3e0a14f5, ?_⟩
  decide +kernel

/-- The reduced Montgomery representative x·R mod p. -/
def swuMont {p : Nat} (k : Usize) (r x : ZMod p) := limbArray k (x * r).val

private theorem mont_mul_value {p : Nat} [NeZero p] (r : ZMod p) (inv : Nat)
    (hr : r * (inv : ZMod p) = 1) (a b : ZMod p) :
    inv * (a * r).val * (b * r).val % p = ((a * b) * r).val := by
  rw [← ZMod.val_natCast]
  congr 1
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  linear_combination (a * b * r) * hr

private theorem mont_add_value {p : Nat} [NeZero p] (r a b : ZMod p) :
    ((a * r).val + (b * r).val) % p = ((a + b) * r).val := by
  rw [add_mul, ZMod.val_add]

/-- A range loop of field squarings raises its input to 2^n. -/
private theorem square_loop {C : Type} {p : ℕ} [Fact p.Prime] (repr : ZMod p → C)
    (square : C → Result C) (hs : ∀ a, square (repr a) = ok (repr (a ^ 2)))
    (x : ZMod p) (n : Usize) :
    let body := fun (s : core.ops.range.Range Usize × C) => do
      let (o, it) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize s.1
      match o with
      | none => ok (ControlFlow.done s.2)
      | some _ => let r ← square s.2
                  ok (ControlFlow.cont (it, r))
    loop body (⟨0#usize, n⟩, repr x) = ok (repr (x ^ (2 ^ n.val))) := by
  intro body
  have run : loop body (⟨0#usize, n⟩, repr x) ⦃ v => v = repr (x ^ (2 ^ n.val)) ⦄ := by
    apply loop.spec_decr_nat (fun s => n.val - s.1.start.val)
      (fun s => s.1.start.val ≤ n.val ∧ s.1.end = n ∧ s.2 = repr (x ^ (2 ^ s.1.start.val)))
    · rintro ⟨it, v⟩ ⟨hle, he, hv⟩
      simp only at hle he hv ⊢
      subst v
      dsimp only [body]
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
        subst o
        simp only [hs, bind_tc_eq, bind_ok, WP.spec_ok]
        rw [he] at hlt
        refine ⟨by omega, hen.trans he, ?_, by omega⟩
        rw [hst, pow_succ 2, pow_mul]
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, _⟩
        subst o
        rw [he] at hlt
        simp [show it.start.val = n.val by omega]
    · simp
  cases e : loop body (⟨0#usize, n⟩, repr x) with
  | ret v => exact congrArg ok (by simpa [e] using run)
  | div | vis _ _ => simp [e] at run

private theorem post_eq {C : Type} {m : Result C} {v : C} (h : m ⦃ x => x = v ⦄) : m = ok v := by
  cases m with
  | ret _ => exact congrArg ok (by simpa using h)
  | vis _ _ | div => simp at h

private theorem mont_demont_value {p : ℕ} [NeZero p] (r a : ZMod p) (inv : ℕ)
    (hr : r * (inv : ZMod p) = 1) : inv * (a * r).val % p = a.val := by
  rw [← ZMod.val_natCast]
  congr 1
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  linear_combination a * hr

private theorem low_sign (n : ℕ) :
    UScalar.cast .U8 ((⟨BitVec.ofNat 64 n⟩ : U64) &&& 1#u64) =
      (⟨BitVec.ofNat 8 (n % 2)⟩ : U8) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalar.val_and]
  change ((n % 2^64 &&& 1) % 256) = n % 2 % 256
  rw [show (1 : ℕ) = 2^1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

namespace P256.Swu

abbrev R : ZMod p256 := 2 ^ 256
abbrev repr (a : ZMod p256) : mid.p256.FieldElement := swuMont 4#usize R a

@[simp] theorem value (a : ZMod p256) : wordsNat (repr a).val = (a * R).val :=
  limbArray_value (lt_trans (ZMod.val_lt _) p256_lt)

private theorem inverse : R * (p256RInv : ZMod p256) = 1 := by decide +kernel

theorem mul (h : Runs) (a b : ZMod p256) :
    mid.p256.FieldElement.mont_mul (repr a) (repr b) = ok (repr (a * b)) := by
  apply result_limbArray
  apply WP.spec_mono (mont_mul_spec h _ _ (by simpa [feNat] using (a * R).val_lt)
    (by simpa [feNat] using (b * R).val_lt))
  intro x hx
  simpa only [feNat, value, mont_mul_value R _ inverse] using hx

theorem sqr (h : Runs) (a : ZMod p256) :
    mid.p256.FieldElement.mont_sqr (repr a) = ok (repr (a ^ 2)) := by
  apply result_limbArray
  apply WP.spec_mono (mont_sqr_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro x hx
  simpa only [feNat, value, pow_two, ← mul_assoc, mont_mul_value R _ inverse] using hx

theorem add (a b : ZMod p256) :
    mid.p256.FieldElement.add (repr a) (repr b) = ok (repr (a + b)) := by
  apply result_limbArray
  apply WP.spec_mono (fe_add_spec _ _ (by simpa [feNat] using (a * R).val_lt)
    (by simpa [feNat] using (b * R).val_lt))
  intro x hx
  simpa only [feNat, value, mont_add_value] using hx


theorem sqr_n (h : Runs) (a : ZMod p256) (n : Usize) :
    mid.p256.FieldElement.mont_sqr_n (repr a) n = ok (repr (a ^ (2 ^ n.val))) :=
  square_loop repr mid.p256.FieldElement.mont_sqr (sqr h) a n

theorem pow_c1 (h : Runs) (x : ZMod p256) :
    mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.pow_c1 (repr x) =
      ok (repr (x ^ ((p256 - 3) / 4))) := by
  have mm (m : ℕ) : x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
  simp only [mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.pow_c1, sqr_n h, mul h,
    bind_ok, ← pow_mul, ← pow_add, mm]
  rfl


theorem neg (a : ZMod p256) :
    mid.p256.FieldElement.negate_mod_p (repr a) = ok (repr (-a)) := by
  apply result_limbArray
  unfold mid.p256.FieldElement.negate_mod_p mid.p256.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [neg_mul, ZMod.neg_val'] using hr (a * R).val_lt.le

private theorem demont (h : Runs) (a : ZMod p256) :
    mid.p256.FieldElement.demont (repr a) = ok (limbArray 4#usize a.val) := by
  apply result_limbArray
  apply WP.spec_mono (demont_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro y hy
  simpa only [feNat, value, mont_demont_value R a _ inverse] using hy

theorem sign (h : Runs) (a : ZMod p256) :
    mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.sgn0 (repr a) = ok (⟨BitVec.ofNat 8 (a.val % 2)⟩ : U8) := by
  have fst : Array.index_usize (limbArray 4#usize a.val) 0#usize =
      ok (⟨BitVec.ofNat 64 a.val⟩ : U64) := by rfl
  simp only [mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.sgn0, demont h, fst, lift, bind_ok, low_sign]

theorem equal (a b : ZMod p256) :
    mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.ct_eq (repr a) (repr b) = ok (decide (a = b)) := by
  apply post_eq
  unfold mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.ct_eq
  simp only [lift, bind_ok]
  apply WP.spec_mono (bignum_eq_spec _ _)
  intro y hy
  simp only [Array.val_to_slice, value, (ZMod.val_injective p256).eq_iff] at hy
  have hn : R ≠ 0 := by decide +kernel
  simpa [hn] using hy

theorem select (a b : ZMod p256) (c : Bool) :
    mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.select (repr a) (repr b) c = ok (repr (if c then b else a)) := by
  apply post_eq
  unfold mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.select
  unfold mid.p256.FieldElement.Insts.CoreDefaultDefault.default core.default.DefaultArray.default
  simp only [core.convert.IntoFrom.into, core.convert.FromU64Bool, P384.full_index,
    Array.to_slice_mut, lift, bind_ok]
  step as ⟨w, hl, hw⟩
  cases c <;> apply P384.from_slice_of_wordsNat _ _ _ (by simpa using hl) <;>
    simpa [Array.val_to_slice, show (Aeneas.Std.core.convert.num.FromU64Bool.from false).val = 0 by decide,
      show (Aeneas.Std.core.convert.num.FromU64Bool.from true).val = 1 by decide] using hw

abbrev c₂ : ZMod p256 := (wordsNat mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.SQRT_MINUS_Z.val : ZMod p256) * p256RInv

theorem c₂_sq : c₂ ^ 2 = -(-10 : ZMod p256) := by decide +kernel

/-- The translated field operations satisfy all the assumptions of the SWU map. -/
theorem contract (h : Runs) :
    SwuField mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve p256 repr (-3) b256 (-10) c₂ where
  mul := mul h
  sqr := sqr h
  pow_c1 := pow_c1 h
  eq := equal
  select := select
  add := add
  neg := neg
  sign := sign h
  c2 := congrArg ok (eq_limbArray mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.SQRT_MINUS_Z (by decide +kernel))
  zero := congrArg ok (eq_limbArray mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.ZERO (by decide +kernel))
  one := congrArg ok (eq_limbArray mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.ONE (by decide +kernel))
  coeffA := congrArg ok (eq_limbArray mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.A (by decide +kernel))
  coeffB := congrArg ok (eq_limbArray mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.B (by decide +kernel))
  nonSquare := congrArg ok (eq_limbArray mid.p256.FieldElement.Insts.RindMidHash_to_curveCurve.Z (by decide +kernel))

end P256.Swu

namespace P384.Swu

abbrev R : ZMod p384 := 2 ^ 384
abbrev repr (a : ZMod p384) : mid.p384.FieldElement := swuMont 6#usize R a

@[simp] theorem value (a : ZMod p384) : wordsNat (repr a).val = (a * R).val :=
  limbArray_value (lt_trans (ZMod.val_lt _) p384_lt)

private theorem inverse : R * (p384RInv : ZMod p384) = 1 := by decide +kernel

theorem mul (h : Runs) (a b : ZMod p384) :
    mid.p384.FieldElement.mont_mul (repr a) (repr b) = ok (repr (a * b)) := by
  apply result_limbArray
  apply WP.spec_mono (mont_mul_spec h _ _ (by simpa [feNat] using (a * R).val_lt)
    (by simpa [feNat] using (b * R).val_lt))
  intro x hx
  simpa only [feNat, value, mont_mul_value R _ inverse] using hx

theorem sqr (h : Runs) (a : ZMod p384) :
    mid.p384.FieldElement.mont_sqr (repr a) = ok (repr (a ^ 2)) := by
  apply result_limbArray
  apply WP.spec_mono (mont_sqr_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro x hx
  simpa only [feNat, value, pow_two, ← mul_assoc, mont_mul_value R _ inverse] using hx

theorem add (a b : ZMod p384) :
    mid.p384.FieldElement.add (repr a) (repr b) = ok (repr (a + b)) := by
  apply result_limbArray
  apply WP.spec_mono (fe_add_spec _ _ (by simpa [feNat] using (a * R).val_lt)
    (by simpa [feNat] using (b * R).val_lt))
  intro x hx
  simpa only [feNat, value, mont_add_value] using hx


theorem sqr_n (h : Runs) (a : ZMod p384) (n : Usize) :
    mid.p384.FieldElement.mont_sqr_n (repr a) n = ok (repr (a ^ (2 ^ n.val))) :=
  square_loop repr mid.p384.FieldElement.mont_sqr (sqr h) a n

theorem pow_c1 (h : Runs) (x : ZMod p384) :
    mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.pow_c1 (repr x) =
      ok (repr (x ^ ((p384 - 3) / 4))) := by
  have mm (m : ℕ) : x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
  simp only [mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.pow_c1, sqr_n h, mul h,
    bind_ok, ← pow_mul, ← pow_add, mm]
  rfl


theorem neg (a : ZMod p384) :
    mid.p384.FieldElement.negate_mod_p (repr a) = ok (repr (-a)) := by
  apply result_limbArray
  unfold mid.p384.FieldElement.negate_mod_p mid.p384.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [neg_mul, ZMod.neg_val'] using hr (a * R).val_lt.le

private theorem demont (h : Runs) (a : ZMod p384) :
    mid.p384.FieldElement.demont (repr a) = ok (limbArray 6#usize a.val) := by
  apply result_limbArray
  apply WP.spec_mono (demont_spec h _ (by simpa [feNat] using (a * R).val_lt))
  intro y hy
  simpa only [feNat, value, mont_demont_value R a _ inverse] using hy

theorem sign (h : Runs) (a : ZMod p384) :
    mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.sgn0 (repr a) = ok (⟨BitVec.ofNat 8 (a.val % 2)⟩ : U8) := by
  have fst : Array.index_usize (limbArray 6#usize a.val) 0#usize =
      ok (⟨BitVec.ofNat 64 a.val⟩ : U64) := by rfl
  simp only [mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.sgn0, demont h, fst, lift, bind_ok, low_sign]

theorem equal (a b : ZMod p384) :
    mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.ct_eq (repr a) (repr b) = ok (decide (a = b)) := by
  apply post_eq
  unfold mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.ct_eq
  simp only [lift, bind_ok]
  apply WP.spec_mono (bignum_eq_spec _ _)
  intro y hy
  simp only [Array.val_to_slice, value, (ZMod.val_injective p384).eq_iff] at hy
  have hn : R ≠ 0 := by decide +kernel
  simpa [hn] using hy

theorem select (a b : ZMod p384) (c : Bool) :
    mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.select (repr a) (repr b) c = ok (repr (if c then b else a)) := by
  apply post_eq
  unfold mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.select
  simp only [core.convert.IntoFrom.into, core.convert.FromU8Bool, bind_ok]
  apply WP.spec_mono (fe_select_spec _ _ _)
  intro r hr
  cases c <;> simpa [show (Aeneas.Std.core.convert.num.FromU8Bool.from false).val = 0 by decide,
    show (Aeneas.Std.core.convert.num.FromU8Bool.from true).val = 1 by decide] using hr

abbrev c₂ : ZMod p384 := (wordsNat mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.SQRT_MINUS_Z.val : ZMod p384) * p384RInv

theorem c₂_sq : c₂ ^ 2 = -(-12 : ZMod p384) := by decide +kernel

/-- The translated field operations satisfy all the assumptions of the SWU map. -/
theorem contract (h : Runs) :
    SwuField mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve p384 repr (-3) b384 (-12) c₂ where
  mul := mul h
  sqr := sqr h
  pow_c1 := pow_c1 h
  eq := equal
  select := select
  add := add
  neg := neg
  sign := sign h
  c2 := congrArg ok (eq_limbArray mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.SQRT_MINUS_Z (by decide +kernel))
  zero := congrArg ok (eq_limbArray mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.ZERO (by decide +kernel))
  one := congrArg ok (eq_limbArray mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.ONE (by decide +kernel))
  coeffA := congrArg ok (eq_limbArray mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.A (by decide +kernel))
  coeffB := congrArg ok (eq_limbArray mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.B (by decide +kernel))
  nonSquare := congrArg ok (eq_limbArray mid.p384.FieldElement.Insts.RindMidHash_to_curveCurve.Z (by decide +kernel))

end P384.Swu

namespace P521.Swu

abbrev repr (a : ZMod p521) : mid.p521.FieldElement := limbArray 9#usize a.val

@[simp] theorem value (a : ZMod p521) : wordsNat (repr a).val = a.val :=
  limbArray_value (lt_trans a.val_lt (by decide +kernel : p521 < 2 ^ (64 * (9#usize).val)))

theorem mul (h : Runs) (a b : ZMod p521) :
    mid.p521.FieldElement.mul (repr a) (repr b) = ok (repr (a * b)) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.mul mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [ZMod.val_mul] using hr a.val_lt b.val_lt

theorem sqr (h : Runs) (a : ZMod p521) :
    mid.p521.FieldElement.sqr (repr a) = ok (repr (a ^ 2)) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.sqr mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [pow_two, ZMod.val_mul] using hr a.val_lt

theorem add (a b : ZMod p521) :
    mid.p521.FieldElement.add (repr a) (repr b) = ok (repr (a + b)) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.add mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [ZMod.val_add] using hr a.val_lt b.val_lt

theorem neg (a : ZMod p521) :
    mid.p521.FieldElement.negate (repr a) = ok (repr (-a)) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.negate mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  simpa only [ZMod.neg_val'] using hr a.val_lt.le

theorem sqr_n (h : Runs) (a : ZMod p521) (n : Usize) :
    mid.p521.hash_to_curve.CurveFieldElement.pow_c1.sqr_n (repr a) n =
      ok (repr (a ^ (2 ^ n.val))) :=
  square_loop repr mid.p521.FieldElement.sqr (sqr h) a n

theorem pow_c1 (h : Runs) (x : ZMod p521) :
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.pow_c1 (repr x) =
      ok (repr (x ^ ((p521 - 3) / 4))) := by
  have mm (m : ℕ) : x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
  simp only [mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.pow_c1, sqr h, sqr_n h,
    mul h, bind_ok, ← pow_mul, ← pow_add, mm]
  rfl

theorem constants :
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.ONE = repr 1 ∧
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.A = repr (-3) ∧
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.B = repr b521 ∧
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.Z = repr (-4) ∧
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.SQRT_MINUS_Z = repr 2 := by
  repeat' apply And.intro
  all_goals apply eq_limbArray <;> decide +kernel


theorem sign (a : ZMod p521) :
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.sgn0 (repr a) = ok (⟨BitVec.ofNat 8 (a.val % 2)⟩ : U8) := by
  have fst : Array.index_usize (limbArray 9#usize a.val) 0#usize =
      ok (⟨BitVec.ofNat 64 a.val⟩ : U64) := by rfl
  simp only [mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.sgn0, repr, fst, lift, bind_ok, low_sign]

theorem equal (a b : ZMod p521) :
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.ct_eq (repr a) (repr b) = ok (decide (a = b)) := by
  apply post_eq
  unfold mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.ct_eq
  simp only [lift, bind_ok]
  apply WP.spec_mono (bignum_eq_spec _ _)
  intro y hy
  simp only [Array.val_to_slice, value, (ZMod.val_injective p521).eq_iff] at hy
  exact hy

theorem select (a b : ZMod p521) (c : Bool) :
    mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.select (repr a) (repr b) c = ok (repr (if c then b else a)) := by
  apply post_eq
  unfold mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.select
  unfold mid.p521.FieldElement.select
  unfold mid.p521.FieldElement.Insts.CoreDefaultDefault.default core.default.DefaultArray.default
  simp only [core.convert.IntoFrom.into, core.convert.FromU8Bool, P384.full_index,
    Array.to_slice_mut, lift, bind_ok]
  step as ⟨w, hl, hw⟩
  cases c <;> apply P384.from_slice_of_wordsNat _ _ _ (by simpa using hl) <;>
    simpa [Array.val_to_slice, show (Aeneas.Std.core.convert.num.FromU8Bool.from false).val = 0 by decide,
      show (Aeneas.Std.core.convert.num.FromU8Bool.from true).val = 1 by decide] using hw

abbrev c₂ : ZMod p521 := 2

/-- The translated field operations satisfy all the assumptions of the SWU map. -/
theorem contract (h : Runs) :
    SwuField mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve p521 repr (-3) b521 (-4) c₂ where
  mul := mul h
  sqr := sqr h
  pow_c1 := pow_c1 h
  eq := equal
  select := select
  add := add
  neg := neg
  sign := sign
  c2 := congrArg ok (eq_limbArray mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.SQRT_MINUS_Z (by decide +kernel))
  zero := congrArg ok (eq_limbArray mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.ZERO (by decide +kernel))
  one := congrArg ok (eq_limbArray mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.ONE (by decide +kernel))
  coeffA := congrArg ok (eq_limbArray mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.A (by decide +kernel))
  coeffB := congrArg ok (eq_limbArray mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.B (by decide +kernel))
  nonSquare := congrArg ok (eq_limbArray mid.p521.FieldElement.Insts.RindMidHash_to_curveCurve.Z (by decide +kernel))

end P521.Swu

/-- An accepted RFC expansion is split into exactly two big-endian field
elements. The mapped points are added in the same order as their inputs. -/
theorem hash_to_curve_compose {C H Point : Type} {p : ℕ} [NeZero p]
    (ops : mid.hash_to_curve.Curve C) (xmd : mid.hash_to_curve.Xmd H)
    (repr : ZMod p → C) (represents : Array C 3#usize → Point → Prop)
    (map : ZMod p → Point) (add : Point → Point → Point)
    (l : Usize) (hl : ops.L = ok l) (fits : 2 * l.val ≤ 196)
    (msg dst : Slice U8) (uniform : List U8) (size : uniform.length = 2 * l.val)
    (expand : ∀ (m : Slice (Slice U8)) (out : Slice U8), m.val = [msg] →
      out.length = 2 * l.val → mid.hash_to_curve.expand_message_xmd xmd m dst out
        ⦃ r => r.1 = .Ok () ∧ r.2.val = uniform ⦄)
    (wide : ∀ (s : Slice U8), s.length = l.val →
      ops.from_wide s = ok (repr (beNat s.val)))
    (mapped : ∀ u, mid.hash_to_curve.map_to_curve ops (repr u) ⦃ pt => represents pt (map u) ⦄)
    (added : ∀ pt qt P Q, represents pt P → represents qt Q →
      mid.hash_to_curve.sum ops pt qt ⦃ r => represents r (add P Q) ⦄) :
    mid.hash_to_curve.hash_to_curve ops xmd msg dst ⦃ res =>
      ∃ pt, res = .Ok pt ∧ represents pt
        (add (map (beNat (uniform.take l.val))) (map (beNat (uniform.drop l.val)))) ⦄ := by
  simp only [mid.hash_to_curve.hash_to_curve, hl, bind_ok]
  step as ⟨n, hn⟩
  step as ⟨out, back, hs, hlen, _⟩
  simp only [lift, bind_ok]
  step with expand (Array.make 1#usize [msg]).to_slice out (by rfl) (by simpa [hn] using hlen) as ⟨tag, uniform', eres, bytes⟩
  change tag = .Ok () at eres
  subst tag
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have sl : uniform'.length = 2 * l.val := by
    change uniform'.val.length = _
    simpa only [bytes] using size
  step with core.slice.Slice.split_at.spec uniform' l (by omega) as ⟨u₀, u₁, h₀, h₁, e₀, e₁⟩
  simp only [wide u₀ h₀, wide u₁ (by omega), bind_ok]
  step with mapped as ⟨q₀, hq₀⟩
  step with mapped as ⟨q₁, hq₁⟩
  step with added q₀ q₁ _ _ hq₀ hq₁ as ⟨pt, hpt⟩
  exact ⟨pt, rfl, by simpa only [e₀, e₁, bytes] using hpt⟩

end rind.x86_64
