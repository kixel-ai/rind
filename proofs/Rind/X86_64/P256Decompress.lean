module
public import Rind.X86_64.NistField
public import Rind.X86_64.P256Ecdsa
public import Rind.X86_64.P256Agree
public import Rind.X86_64.P256Base
public import Mathlib.Tactic.NormNum.LegendreSymbol
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# P-256 point decompression

`from_x962_compressed_spec` proves that `mid::p256`'s `from_x962_compressed`
returns the point SEC 1's decompression, `decompress`, names in Mathlib's
group of the curve's points, or an error when there is none.
`Rind.X86_64.EcdsaPublicKey` builds compressed ECDSA public keys on it.
`admin/prove` writes the aarch64 copy by renaming the target.
-/

namespace rind.x86_64.P256Decompress

open P256

/-- The curve's points, Mathlib's group. -/
abbrev C := p256Curve.Point

open Classical in
/-- The point of Mathlib's group that a point of `nist`'s is, or zero off the
curve. -/
noncomputable def toM (P : nist.Point) : C :=
  if h : ∃ X : C, nist.fromM X = P then Classical.choose h else 0

theorem fromM_toM {P : nist.Point} (h : p256OnCurve P) : nist.fromM (toM P) = P := by
  have he := nist.exists_fromM b256_ne_two.1 b256_ne_two.2 h
  rw [toM, dif_pos he]
  exact Classical.choose_spec he

/-- A solution of the curve's equation in the field is a point on it. -/
theorem onCurve_of_eq (x y : ZMod p256) (h : y ^ 2 = x ^ 3 - 3 * x + b256) :
    p256OnCurve (some (x.val, y.val)) := by
  refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast [Nat.cast_sub (by decide : 3 ≤ p256)]
  rw [ZMod.natCast_self, ZMod.natCast_val, ZMod.natCast_val]
  simp only [ZMod.cast_id', id]
  linear_combination h

/-- SEC 1's decompression: a tag of 2 or 3, then the 32 big-endian bytes of an
x below p whose x³ - 3x + b is a square, and the square root of the tag's
parity. p is 3 mod 4, so the root is the right side to the (p + 1)/4 if it has
one. -/
noncomputable def decompress : List U8 → Option C
  | [] => none
  | tag :: xs =>
    if xs.length = 32 ∧ (tag.val = 2 ∨ tag.val = 3) ∧ beNat xs < p256 then
      let x : ZMod p256 := beNat xs
      let rhs := x ^ 3 - 3 * x + b256
      let y := rhs ^ ((p256 + 1) / 4)
      if y ^ 2 = rhs then some (toM (some (x.val, (if y.val % 2 = tag.val % 2 then y else -y).val)))
      else none
    else none

/-- An affine point holds `X`: its coordinates in Montgomery form, each below
p, are `X`'s, or (0, 0) for zero. -/
def ERep (X : C) (e : mid.p256.AffineMontPoint) : Prop :=
  (pairNat e.xy.val).1 < p256 ∧ (pairNat e.xy.val).2 < p256 ∧
    (p256RInv * (pairNat e.xy.val).1 % p256, p256RInv * (pairNat e.xy.val).2 % p256) =
      (nist.fromM X).getD (0, 0)

theorem limb0 (n : Nat) :
    Std.Array.index_usize (limbArray 4#usize n) 0#usize = ok (⟨BitVec.ofNat 64 n⟩ : U64) := by rfl

/-- The inverse of the Montgomery factor R. -/
theorem rinv_R : (p256RInv : ZMod p256) * Swu.R = 1 := by
  decide +kernel

theorem a_mont : mid.p256.CURVE_A_MONT = Swu.repr (-3) := by
  apply eq_limbArray
  decide +kernel

theorem b_mont : mid.p256.CURVE_B_MONT = Swu.repr b256 := by
  apply eq_limbArray
  decide +kernel

theorem as_mont_repr (h : Runs) (w : mid.p256.FieldElement) (hw : feNat w < p256) :
    mid.p256.FieldElement.as_mont w = ok (Swu.repr (feNat w : ZMod p256)) := by
  apply result_limbArray
  apply WP.spec_mono (as_mont_spec h w)
  intro r hr
  change feNat r = ((feNat w : ZMod p256) * (2 ^ 256 : ZMod p256)).val
  rw [hr, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- The square-root candidate is the input to the (p + 1)/4. -/
theorem sqrt_candidate (h : Runs) (a : ZMod p256) :
    mid.p256.FieldElement.mont_sqrt_candidate (Swu.repr a) = ok (Swu.repr (a ^ ((p256 + 1) / 4))) := by
  have mm (m : ℕ) : a ^ m * a = a ^ (m + 1) := (pow_succ a m).symm
  simp only [mid.p256.FieldElement.mont_sqrt_candidate, Swu.sqr_n h, Swu.mul h, bind_ok, ← pow_mul,
    ← pow_add, mm]
  rfl

theorem repr_eq_iff (a b : ZMod p256) : feNat (Swu.repr a) = feNat (Swu.repr b) ↔ a = b := by
  simp only [feNat, Swu.value]
  constructor
  · intro hab
    have h1 := ZMod.val_injective _ hab
    have hR : (Swu.R : ZMod p256) ≠ 0 := by decide +kernel
    exact mul_right_cancel₀ hR h1
  · rintro rfl; rfl

theorem rinv_repr (a : ZMod p256) : p256RInv * feNat (Swu.repr a) % p256 = a.val := by
  rw [feNat, Swu.value, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
    mul_comm a, ← mul_assoc, rinv_R, one_mul]

private theorem flip_val (n : Nat) (tag : U8) :
    (((⟨BitVec.ofNat 64 n⟩ : U64) ^^^ core.convert.num.FromU64U8.from tag) &&& 1#u64).val =
      (n + tag.val) % 2 := by
  have ht : (core.convert.num.FromU64U8.from tag).val = tag.val := by
    simp only [core.convert.num.FromU64U8.from]
    show (BitVec.setWidth 64 tag.bv).toNat = tag.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans tag.bv.isLt (by norm_num))
  rw [UScalar.val_and, UScalar.val_xor, ht]
  change (((n % 2 ^ 64) ^^^ tag.val) &&& 1) = (n + tag.val) % 2
  rw [show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, pow_one, Nat.xor_mod_two_eq]
  omega

theorem pairNat_append (a b : mid.p256.FieldElement) : pairNat (a.val ++ b.val) = (feNat a, feNat b) := by
  have l1 : a.val.length = 4 := a.property
  have l2 : b.val.length = 4 := b.property
  simp only [pairNat, List.take_left' l1, List.drop_left' l1, List.take_of_length_le l2.le, feNat]

/-- What decoding a point returns: a representative of the point that SEC 1
decompression gives, or some error. -/
def Decoded (o : Option C) (r : core.result.Result mid.p256.AffineMontPoint error.Error) : Prop :=
  match o with
  | some P => ∃ e, r = .Ok e ∧ ERep P e
  | none => ∃ err, r = .Err err

/-- `decompress` of a well-formed encoding, with x and the candidate root named. -/
theorem decompress_cons (t : U8) (xs : List U8) (hxl : xs.length = 32) (htag : t.val = 2 ∨ t.val = 3)
    (hlt : beNat xs < p256) (X Y : ZMod p256) (hX : (beNat xs : ZMod p256) = X)
    (hY : (X ^ 3 - 3 * X + b256) ^ ((p256 + 1) / 4) = Y) :
    decompress (t :: xs) = if Y ^ 2 = X ^ 3 - 3 * X + b256 then
      some (toM (some (X.val, (if Y.val % 2 = t.val % 2 then Y else -Y).val))) else none := by
  subst hX hY
  simp only [decompress, hxl, htag, hlt, and_self, ↓reduceIte]

theorem from_x962_compressed_spec (h : Runs) (b : Slice U8) :
    mid.p256.AffineMontPoint.from_x962_compressed b ⦃ r => Decoded (decompress b.val) r ⦄ := by
  unfold mid.p256.AffineMontPoint.from_x962_compressed
  rcases hbv : b.val with _ | ⟨tag, xs⟩
  · have : core.slice.Slice.split_first b = ok none := by
      unfold core.slice.Slice.split_first
      split <;> simp_all
    simp [this, decompress, Decoded, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  obtain ⟨x, hx, hxv⟩ : ∃ x : Slice U8, core.slice.Slice.split_first b = ok (some (tag, x)) ∧ x.val = xs := by
    unfold core.slice.Slice.split_first
    split <;> rename_i h' <;> simp_all
  rw [hx]
  simp only [bind_ok]
  show (match tag with | 2#uscalar => _ | 3#uscalar => _ | _ => _) ⦃ _ ⦄
  split
  rotate_left 2
  · rename_i _ h2 h3
    have hne : ¬(tag.val = 2 ∨ tag.val = 3) := by
      rintro (h' | h')
      · exact h2 (UScalar.eq_of_val_eq (h'.trans rfl))
      · exact h3 (UScalar.eq_of_val_eq (h'.trans rfl))
    simp [Decoded, decompress, hne, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  all_goals
    first
    | obtain ⟨t, hL⟩ : ∃ t : U8, (2#8#uscalar : U8) = t := ⟨_, rfl⟩
      have htag : t.val = 2 ∨ t.val = 3 := by subst hL; decide
      simp only [hL]
    | obtain ⟨t, hL⟩ : ∃ t : U8, (3#8#uscalar : U8) = t := ⟨_, rfl⟩
      have htag : t.val = 2 ∨ t.val = 3 := by subst hL; decide
      simp only [hL]
  all_goals
    clear hL
    step with be_slice_to_u64x4_spec x as ⟨o1, ho1⟩
    by_cases hl : x.length = 32
    swap
    · simp only [hl, ↓reduceIte] at ho1
      subst ho1
      have hl' : ¬xs.length = 32 := by rw [← hxv]; exact hl
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Decoded, decompress, hl', core.convert.IntoFrom.into,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
    simp only [hl, ↓reduceIte] at ho1
    obtain ⟨w, rfl, hw⟩ := ho1
    have hxl : xs.length = 32 := by rw [← hxv]; exact hl
    rw [hxv] at hw
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with below_p_spec w as ⟨bp, hbp⟩
    rw [hw] at hbp
    by_cases hlt : beNat xs < p256
    swap
    · have : bp = false := by simpa [hlt] using hbp
      subst this
      simp [Decoded, decompress, hlt, core.convert.IntoFrom.into,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
    have : bp = true := by simpa [hlt] using hbp
    subst this
    simp only [↓reduceIte]
    have hwp : feNat w < p256 := by rw [feNat, hw]; exact hlt
    rw [as_mont_repr h w hwp]
    simp only [bind_ok, Swu.sqr h, a_mont, Swu.add, Swu.mul h, b_mont, sqrt_candidate h]
    rw [feNat, hw]
    generalize hX : ((beNat xs : Nat) : ZMod p256) = X
    have hrhs : (X ^ 2 + -3) * X + (b256 : ZMod p256) = X ^ 3 - 3 * X + b256 := by ring
    rw [hrhs]
    generalize hY : (X ^ 3 - 3 * X + (b256 : ZMod p256)) ^ ((p256 + 1) / 4) = Y
    rw [decompress_cons t xs hxl htag hlt X Y hX hY]
    step with fe_public_eq_spec _ _ as ⟨b1, hb1⟩
    rw [repr_eq_iff] at hb1
    by_cases hsq : Y ^ 2 = X ^ 3 - 3 * X + b256
    swap
    · have : b1 = false := by simpa [hsq] using hb1
      subst this
      rw [if_neg hsq]
      simp only [Bool.false_eq_true, ↓reduceIte, error.Error.Insts.CoreConvertFromKeyFormatError.from,
        bind_ok, WP.spec_ok, Decoded]
      exact ⟨_, rfl⟩
    have : b1 = true := by simpa [hsq] using hb1
    subst this
    rw [if_pos hsq]
    simp only [↓reduceIte]
    have hYl : Y.val < p256 := ZMod.val_lt Y
    have hy1 : feNat (limbArray 4#usize Y.val) = Y.val := limbArray_value (lt_trans hYl p256_lt)
    rw [Swu.demont h]
    step with fe_negate_spec _ (by rw [hy1]; exact hYl.le) as ⟨ng, hng⟩
    rw [hy1, ← ZMod.neg_val'] at hng
    simp only [limb0, lift, bind_ok, Array.to_slice_mut]
    step with bignum_mux_spec _ (Std.Array.repeat 4#usize 0#u64).to_slice ng.to_slice
      (limbArray 4#usize Y.val).to_slice (by simp) (by simp) as ⟨s3, hl3, hs3⟩
    rw [flip_val] at hs3
    simp only [Array.val_to_slice] at hs3
    have hv : (Std.Array.from_slice (Std.Array.repeat 4#usize 0#u64) s3).val = s3.val :=
      Std.Array.from_slice_val _ _ (by simpa using hl3)
    generalize hy2 : Std.Array.from_slice (Std.Array.repeat 4#usize 0#u64) s3 = y2 at hv
    have hys : feNat y2 = (if Y.val % 2 = t.val % 2 then Y else -Y).val := by
      rw [feNat, hv, hs3]
      by_cases hp : Y.val % 2 = t.val % 2
      · rw [if_neg (by omega), if_pos hp]; exact hy1
      · rw [if_pos (by omega), if_neg hp]; exact hng
    have hsq' : (if Y.val % 2 = t.val % 2 then Y else -Y) ^ 2 = X ^ 3 - 3 * X + b256 := by
      split_ifs <;> simp only [neg_sq, hsq]
    generalize (if Y.val % 2 = t.val % 2 then Y else -Y) = ys at hys hsq' ⊢
    have hon : p256OnCurve (some (X.val, ys.val)) := onCurve_of_eq X ys hsq'
    rw [as_mont_repr h y2 (by rw [hys]; exact ZMod.val_lt _), hys, ZMod.natCast_zmod_val]
    step with from_xy_spec _ _ as ⟨amp, hamp⟩
    refine ⟨amp, rfl, ?_⟩
    rw [ERep, hamp, pairNat_append, rinv_repr, rinv_repr, fromM_toM hon]
    exact ⟨by simpa [feNat] using ZMod.val_lt (X * Swu.R),
      by simpa [feNat] using ZMod.val_lt (ys * Swu.R), rfl⟩

end rind.x86_64.P256Decompress
