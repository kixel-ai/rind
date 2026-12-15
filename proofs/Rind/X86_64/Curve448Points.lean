module
public import Rind.Curve448
public import Rind.Curve448Group
public import Rind.X86_64.Curve448.Funs
public import Rind.X86_64.Curve448Field
public import Rind.X86_64.Curve448Scalar
public import Rind.X86_64.Curve448Tables
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.curve448_group
open rind.x86_64.curve448.Field rind.x86_64.curve448.Scalar rind.x86_64.curve448.Tables
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-!
# Curve448 and Ed448 point arithmetic and high-level API proofs

Directly verifies the Charon + Aeneas translation in `Rind.X86_64.Curve448.Funs`:

1. **Twisted Edwards / Extensible / Niels point operations** on `Im(psi448)`:
   Unconditional completeness (`Z ≠ 0` via `psi448_twAdd_sq_ne_one`) and exact
   homomorphism correctness for `TwistedPoint.{negate, to_extensible, to_projective_niels}`
   and `ExtensiblePoint.{double_assign, add_affine_niels_assign, sub_affine_niels_assign,
   add_projective_niels_assign, sub_projective_niels_assign, to_twisted}`.
2. **4-isogeny, compression, and decompression**:
   `affine_untwisted_to_twisted`, `twisted_to_untwisted`, `compress_untwisted`,
   `compress_untwisted_with_twisted`, `decode_canonical_affine`, `ed448_decode_public_key`.
3. **Unconditional base-point comb multiplication & half-GCD verification**:
   `select_affine_niels`, `basepoint_mul_twisted`, `ed448_base_mul_compress`,
   `ed448_base_mul_keypair`, `ed448_verify_vartime` (using the unconditionally verified
   precomputed tables from `Rind.X86_64.Curve448Tables`).
4. **`mid::ed448` API**:
   Proves `SigningKey.{from_seed, sign, verifying_key}` and
   `VerifyingKey.{from_bytes, as_bytes, verify}` against `ed448PublicKey`,
   `ed448Sign`, and `ed448Verifies`.
-/

namespace rind.x86_64.curve448.Points

open rind.x86_64.curve448
open rind.x86_64.curve448.low.generic.curve448

local instance : Inhabited ProjectiveNielsPoint :=
  ⟨⟨low.p448.fiat_p448_tight_field_element.ZERO,
    low.p448.fiat_p448_tight_field_element.ZERO,
    low.p448.fiat_p448_tight_field_element.ZERO,
    low.p448.fiat_p448_tight_field_element.ZERO⟩⟩

/-! ## Byte/list helpers -/

private theorem leNat_take_56_drop_1 (bs : List U8) (hlen : bs.length = 56) :
    leNat bs = bs[0]!.val + 256 * leNat (bs.drop 1 |>.take 54) + 256 ^ 55 * bs[55]!.val := by
  have hsp : bs = [bs[0]!] ++ (bs.drop 1 |>.take 54) ++ [bs[55]!] := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    have hi56 : i < 56 := by omega
    by_cases h0 : i = 0
    · subst h0
      simp [getElem!_pos bs 0 (by omega)]
    · by_cases h55 : i = 55
      · subst h55
        have hlen1 : ([bs[0]!] ++ (bs.drop 1 |>.take 54)).length = 55 := by simp [hlen]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]
        exact (getElem!_pos bs 55 (by omega)).symm
      · have hlen1 : ([bs[0]!] ++ (bs.drop 1 |>.take 54)).length = 55 := by simp [hlen]
        rw [List.getElem_append_left (by omega)]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_singleton, List.getElem_take, List.getElem_drop]
        congr 1; omega
  conv_lhs => rw [hsp]
  rw [leNat_append, leNat_append, leNat_cons, leNat_nil, leNat_cons, leNat_nil]
  have h1 : ([bs[0]!] : List U8).length = 1 := rfl
  have h55 : ([bs[0]!] ++ (bs.drop 1 |>.take 54)).length = 55 := by simp [hlen]
  rw [h1, h55]
  norm_num

private theorem leNat_set_0_55 (bs : List U8) (hlen : bs.length = 56) (b0 b55 : U8) :
    leNat ((bs.set 0 b0).set 55 b55) =
      b0.val + 256 * leNat (bs.drop 1 |>.take 54) + 256 ^ 55 * b55.val := by
  set bs' := (bs.set 0 b0).set 55 b55
  have hlen' : bs'.length = 56 := by simp [bs', hlen]
  rw [leNat_take_56_drop_1 bs' hlen']
  have h0 : bs'[0]! = b0 := by
    rw [getElem!_pos bs' 0 (by omega)]
    simp [bs', List.getElem_set_ne, List.getElem_set_self]
  have h55 : bs'[55]! = b55 := by
    rw [getElem!_pos bs' 55 (by omega)]
    simp [bs', List.getElem_set_self]
  have hmid : (bs'.drop 1 |>.take 54) = (bs.drop 1 |>.take 54) := by
    apply List.ext_getElem (by simp [hlen, hlen'])
    intro i hi1 hi2
    have hi54 : i < 54 := by simp [hlen'] at hi1; exact hi1
    simp only [bs', List.getElem_take, List.getElem_drop]
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  rw [h0, h55, hmid]

private theorem u8_and_252_val (x : U8) : (x &&& 252#u8).val = x.val / 4 * 4 := by
  have h : ∀ n : Fin 256, (n.val &&& 252) = n.val / 4 * 4 := by decide
  simpa [UScalar.val_and] using h ⟨x.val, x.hBounds⟩

private theorem u8_or_128_val (x : U8) : (x ||| 128#u8).val = 128 + x.val % 128 := by
  have h : ∀ n : Fin 256, (n.val ||| 128) = 128 + n.val % 128 := by decide
  simpa [UScalar.val_or] using h ⟨x.val, x.hBounds⟩

private theorem clamp_bytes56_leNat (scalar : Array U8 56#usize) :
    let b0 := scalar.val[0]! &&& 252#u8
    let b55 := scalar.val[55]! ||| 128#u8
    leNat ((scalar.val.set 0 b0).set 55 b55) = curve448Clamp (leNat scalar.val) := by
  intro b0 b55
  have hlen : scalar.val.length = 56 := scalar.property
  rw [leNat_set_0_55 scalar.val hlen b0 b55, leNat_take_56_drop_1 scalar.val hlen]
  unfold curve448Clamp
  have hb0 : b0.val = scalar.val[0]!.val / 4 * 4 := u8_and_252_val _
  have hb55 : b55.val = 128 + scalar.val[55]!.val % 128 := u8_or_128_val _
  rw [hb0, hb55]
  have hmid_lt : leNat (scalar.val.drop 1 |>.take 54) < 2 ^ 432 := by
    simpa [show (scalar.val.drop 1 |>.take 54).length = 54 by simp [hlen]] using
      leNat_lt (scalar.val.drop 1 |>.take 54)
  have hb0_lt : scalar.val[0]!.val < 256 := scalar.val[0]!.hBounds
  have h2_447 : (2 ^ 447 : Nat) = 256 ^ 55 * 128 := by norm_num
  set m := leNat (scalar.val.drop 1 |>.take 54)
  set a0 := scalar.val[0]!.val
  set a55 := scalar.val[55]!.val
  have hdecomp : a0 + 256 * m + 256 ^ 55 * a55 =
      (a0 + 256 * m + 256 ^ 55 * (a55 % 128)) + 2 ^ 447 * (a55 / 128) := by
    have hdm := Nat.div_add_mod a55 128
    rw [h2_447]; linarith
  have hrem_lt : a0 + 256 * m + 256 ^ 55 * (a55 % 128) < 2 ^ 447 := by
    have : a55 % 128 < 128 := Nat.mod_lt _ (by norm_num)
    have : (256 : Nat) * 2 ^ 432 = 256 ^ 55 := by norm_num
    rw [h2_447]; nlinarith
  have hmod : (a0 + 256 * m + 256 ^ 55 * a55) % 2 ^ 447 = a0 + 256 * m + 256 ^ 55 * (a55 % 128) := by
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod]
  have hdiv4 : (a0 + 256 * m + 256 ^ 55 * (a55 % 128)) / 4 =
      a0 / 4 + 64 * m + (256 ^ 55 / 4) * (a55 % 128) := by
    have h256 : (256 : Nat) ^ 55 = 4 * (256 ^ 55 / 4) := by norm_num
    have heq : a0 + 256 * m + 256 ^ 55 * (a55 % 128) =
        a0 + 4 * (64 * m + (256 ^ 55 / 4) * (a55 % 128)) := by
      rw [h256]; ring
    rw [heq, Nat.add_mul_div_left _ _ (by norm_num)]; omega
  rw [hdiv4, h2_447]
  have h256_4 : (256 ^ 55 / 4) * 4 = 256 ^ 55 := by norm_num
  linarith [show (a0 / 4 + 64 * m + 256 ^ 55 / 4 * (a55 % 128)) * 4 =
      a0 / 4 * 4 + 256 * m + 256 ^ 55 * (a55 % 128) by rw [← h256_4]; ring]

/-! ## Section 2: Projective representations on `Im(psi448)` -/

/-- Tight `TwistedPoint` representing `psi448 P` in extended twisted Edwards coordinates. -/
def TwRepr (tp : TwistedPoint) (P : UntwPoint d448F) : Prop :=
  FeTight tp.x ∧ FeTight tp.y ∧ FeTight tp.z ∧ FeTight tp.t ∧
  feVal tp.z ≠ 0 ∧
  feVal tp.x / feVal tp.z = (psi448 P).1 ∧
  feVal tp.y / feVal tp.z = (psi448 P).2 ∧
  feVal tp.t = feVal tp.x * feVal tp.y / feVal tp.z

/-- `ExtensiblePoint` representing `psi448 P` with `t1 * t2 = X * Y / Z`. -/
def ExtRepr (ep : ExtensiblePoint) (P : UntwPoint d448F) : Prop :=
  FeTight ep.x ∧ FeTight ep.y ∧ FeTight ep.z ∧
  FeTight ep.t1 ∧ FeTight ep.t2 ∧
  feVal ep.z ≠ 0 ∧
  feVal ep.x / feVal ep.z = (psi448 P).1 ∧
  feVal ep.y / feVal ep.z = (psi448 P).2 ∧
  feVal ep.t1 * feVal ep.t2 = feVal ep.x * feVal ep.y / feVal ep.z

/-- Tight `ProjectiveNielsPoint` representing `psi448 P`. -/
def ProjNielsRepr (np : ProjectiveNielsPoint) (P : UntwPoint d448F) : Prop :=
  FeTight np.y_plus_x ∧ FeTight np.y_minus_x ∧ FeTight np.z ∧ FeTight np.td ∧
  feVal np.z ≠ 0 ∧
  (feVal np.y_plus_x + feVal np.y_minus_x) / feVal np.z = (psi448 P).2 ∧
  (feVal np.y_plus_x - feVal np.y_minus_x) / feVal np.z = (psi448 P).1 ∧
  feVal np.td = dTw448F * (psi448 P).1 * (psi448 P).2 * feVal np.z

/-- Projective representation of an untwisted Edwards448 point `(X : Y : Z)`. -/
def UntwProjRepr (x y z : Fe) (P : UntwPoint d448F) : Prop :=
  FeTight x ∧ FeTight y ∧ FeTight z ∧
  feVal z ≠ 0 ∧
  feVal x / feVal z = P.1.1 ∧
  feVal y / feVal z = P.1.2

@[step]
theorem extRepr_IDENTITY : ExtensiblePoint.IDENTITY ⦃ ep => ExtRepr ep 0 ⦄ := by
  unfold ExtensiblePoint.IDENTITY
  step with Field.ONE_spec as ⟨one, hone_t, hone_v⟩
  refine ⟨feTight_ZERO, hone_t, hone_t, feTight_ZERO, hone_t, ?_, ?_, ?_, ?_⟩
  · simp [hone_v]
  · simp [feVal_ZERO, hone_v, psi448_zero]
  · simp [hone_v, psi448_zero]
  · simp [feVal_ZERO, hone_v]

@[step]
theorem ProjectiveNielsPoint.IDENTITY_spec :
    ProjectiveNielsPoint.IDENTITY ⦃ _ => True ⦄ := by
  unfold ProjectiveNielsPoint.IDENTITY
  step with Field.ONE_spec as ⟨_, _, _⟩

@[step]
theorem TwistedPoint.negate_spec (tp : TwistedPoint) (P : UntwPoint d448F) (hP : TwRepr tp P) :
    TwistedPoint.negate tp ⦃ tp' => TwRepr tp' (-P) ⦄ := by
  obtain ⟨hx, hy, hz, ht, hz0, hxv, hyv, htv⟩ := hP
  unfold TwistedPoint.negate
  step with Field.neg_spec tp.x hx as ⟨fx, hfx_t, hfx_v⟩
  step with Field.neg_spec tp.t ht as ⟨ft, hft_t, hft_v⟩
  refine ⟨hfx_t, hy, hz, hft_t, hz0, ?_, ?_, ?_⟩
  · rw [hfx_v, neg_div, hxv, psi448_neg]
  · rw [hyv, psi448_neg]
  · rw [hft_v, hfx_v, htv]; ring

@[step]
theorem TwistedPoint.to_extensible_spec (tp : TwistedPoint) (P : UntwPoint d448F) (hP : TwRepr tp P) :
    TwistedPoint.to_extensible tp ⦃ ep => ExtRepr ep P ⦄ := by
  obtain ⟨hx, hy, hz, ht, hz0, hxv, hyv, htv⟩ := hP
  unfold TwistedPoint.to_extensible
  step with Field.ONE_spec as ⟨one, hone_t, hone_v⟩
  refine ⟨hx, hy, hz, ht, hone_t, hz0, hxv, hyv, ?_⟩
  rw [hone_v, mul_one, htv]

@[step]
theorem TwistedPoint.to_projective_niels_spec (tp : TwistedPoint) (P : UntwPoint d448F) (hP : TwRepr tp P) :
    TwistedPoint.to_projective_niels tp ⦃ np => ProjNielsRepr np P ⦄ := by
  obtain ⟨hx, hy, hz, ht, hz0, hxv, hyv, htv⟩ := hP
  unfold TwistedPoint.to_projective_niels
  step with Field.small_spec NEG_TWISTED_D as ⟨nd, hnd_t, hnd_v⟩
  step with Field.add_spec nd nd hnd_t hnd_t as ⟨two_nd, h2nd_l, h2nd_v⟩
  step with Field.add_spec tp.y tp.x hy hx as ⟨fl0, hfl0_l, hfl0_v⟩
  step with Loose.carry_spec fl0 hfl0_l as ⟨f, hf_t, hf_v⟩
  step with Field.sub_spec tp.y tp.x hy hx as ⟨fl1, hfl1_l, hfl1_v⟩
  step with Loose.carry_spec fl1 hfl1_l as ⟨f1, hf1_t, hf1_v⟩
  step with Field.add_spec tp.z tp.z hz hz as ⟨fl2, hfl2_l, hfl2_v⟩
  step with Loose.carry_spec fl2 hfl2_l as ⟨f2, hf2_t, hf2_v⟩
  step with Field.loose_spec tp.t ht as ⟨fl3, hfl3_eq, hfl3_l⟩
  step with Loose.mul_spec fl3 two_nd hfl3_l h2nd_l as ⟨f3, hf3_t, hf3_v⟩
  step with Field.neg_spec f3 hf3_t as ⟨f4, hf4_t, hf4_v⟩
  have h2z0 : feVal f2 ≠ 0 := by
    rw [hf2_v, hfl2_v, show feVal tp.z + feVal tp.z = 2 * feVal tp.z by ring]
    exact mul_ne_zero two_ne_zero_448 hz0
  have hntd : (NEG_TWISTED_D.val : ZMod p448) = -dTw448F := by
    rw [dTw448F_eq]; unfold NEG_TWISTED_D; norm_num
  refine ⟨hf_t, hf1_t, hf2_t, hf4_t, h2z0, ?_, ?_, ?_⟩
  · rw [hf_v, hfl0_v, hf1_v, hfl1_v, hf2_v, hfl2_v, ← hyv,
        div_eq_div_iff (by rwa [← hfl2_v, ← hf2_v]) hz0]; ring
  · rw [hf_v, hfl0_v, hf1_v, hfl1_v, hf2_v, hfl2_v, ← hxv,
        div_eq_div_iff (by rwa [← hfl2_v, ← hf2_v]) hz0]; ring
  · rw [hf4_v, hf3_v, hfl3_eq, h2nd_v, hnd_v, hntd, hf2_v, hfl2_v, htv, ← hxv, ← hyv]
    field_simp [hz0, two_ne_zero_448]; ring

@[step]
theorem ExtensiblePoint.to_twisted_spec (ep : ExtensiblePoint) (P : UntwPoint d448F) (hP : ExtRepr ep P) :
    ExtensiblePoint.to_twisted ep ⦃ tp => TwRepr tp P ⦄ := by
  obtain ⟨hx, hy, hz, ht1, ht2, hz0, hxv, hyv, htv⟩ := hP
  unfold ExtensiblePoint.to_twisted
  step with Field.mul_spec ep.t1 ep.t2 ht1 ht2 as ⟨ft, hft_t, hft_v⟩
  exact ⟨hx, hy, hz, hft_t, hz0, hxv, hyv, hft_v.trans htv⟩

@[step]
theorem ExtensiblePoint.double_assign_spec (ep : ExtensiblePoint) (P : UntwPoint d448F) (hP : ExtRepr ep P) :
    ExtensiblePoint.double_assign ep ⦃ ep' => ExtRepr ep' (P + P) ⦄ := by
  obtain ⟨hx, hy, hz, _, _, hz0, hxv, hyv, _⟩ := hP
  unfold ExtensiblePoint.double_assign
  step with Field.loose_spec ep.x hx as ⟨lx, hlx_eq, hlx_l⟩
  step with Loose.square_spec lx hlx_l as ⟨a, ha_t, ha_v⟩
  step with Field.loose_spec ep.y hy as ⟨ly, hly_eq, hly_l⟩
  step with Loose.square_spec ly hly_l as ⟨b, hb_t, hb_v⟩
  step with Field.loose_spec ep.z hz as ⟨lz, hlz_eq, hlz_l⟩
  step with Loose.square_spec lz hlz_l as ⟨c, hc_t, hc_v⟩
  step with Field.add_spec a b ha_t hb_t as ⟨hl, hhl_l, hhl_v⟩
  step with Loose.carry_spec hl hhl_l as ⟨h, hh_t, hh_v⟩
  step with Field.sub_spec b a hb_t ha_t as ⟨g, hg_l, hg_v⟩
  step with Field.add_spec ep.x ep.y hx hy as ⟨f0, hf0_l, hf0_v⟩
  step with Loose.square_spec f0 hf0_l as ⟨f1, hf1_t, hf1_v⟩
  step with Field.sub_spec f1 h hf1_t hh_t as ⟨el, hel_l, hel_v⟩
  step with Loose.carry_spec el hel_l as ⟨e, he_t, he_v⟩
  step with Field.add_spec c c hc_t hc_t as ⟨c2l, hc2l_l, hc2l_v⟩
  step with Loose.carry_spec c2l hc2l_l as ⟨c2, hc2_t, hc2_v⟩
  step with Field.add_spec c2 a hc2_t ha_t as ⟨c2al, hc2al_l, hc2al_v⟩
  step with Loose.carry_spec c2al hc2al_l as ⟨c2a, hc2a_t, hc2a_v⟩
  step with Field.sub_spec c2a b hc2a_t hb_t as ⟨f2, hf2_l, hf2_v⟩
  step with Field.loose_spec e he_t as ⟨le_, hle_eq, hle_l⟩
  step with Loose.mul_spec le_ f2 hle_l hf2_l as ⟨f3, hf3_t, hf3_v⟩
  step with Field.loose_spec h hh_t as ⟨lh, hlh_eq, hlh_l⟩
  step with Loose.mul_spec g lh hg_l hlh_l as ⟨f4, hf4_t, hf4_v⟩
  step with Loose.mul_spec f2 g hf2_l hg_l as ⟨f5, hf5_t, hf5_v⟩
  subst lx ly lz le_ lh
  set x := (psi448 P).1
  set y := (psi448 P).2
  set Z := feVal ep.z
  have hxZ : feVal ep.x = x * Z := (div_eq_iff hz0).mp hxv
  have hyZ : feVal ep.y = y * Z := (div_eq_iff hz0).mp hyv
  have htw : -x ^ 2 + y ^ 2 = 1 + dTw448F * x ^ 2 * y ^ 2 := psi448_on_twisted P
  have hd1 : 1 + dTw448F * x * x * y * y ≠ 0 := psi448_twAdd_one_add_ne_zero P P
  have hd2 : 1 - dTw448F * x * x * y * y ≠ 0 := psi448_twAdd_one_sub_ne_zero P P
  have hg_eq : feVal g = Z ^ 2 * (1 + dTw448F * x * x * y * y) := by
    rw [hg_v, hb_v, ha_v, hxZ, hyZ]; linear_combination Z ^ 2 * htw
  have hf2_eq : feVal f2 = Z ^ 2 * (1 - dTw448F * x * x * y * y) := by
    rw [hf2_v, hc2a_v, hc2al_v, hc2_v, hc2l_v, hc_v, ha_v, hb_v, hxZ, hyZ]; linear_combination -(Z ^ 2) * htw
  have he_eq : feVal e = Z ^ 2 * (x * y + y * x) := by
    rw [he_v, hel_v, hf1_v, hf0_v, hh_v, hhl_v, ha_v, hb_v, hxZ, hyZ]; ring
  have hh_eq : feVal h = Z ^ 2 * (y * y + x * x) := by
    rw [hh_v, hhl_v, ha_v, hb_v, hxZ, hyZ]; ring
  have hg0 : feVal g ≠ 0 := by rw [hg_eq]; exact mul_ne_zero (pow_ne_zero 2 hz0) hd1
  have hf20 : feVal f2 ≠ 0 := by rw [hf2_eq]; exact mul_ne_zero (pow_ne_zero 2 hz0) hd2
  have hf50 : feVal f5 ≠ 0 := by rw [hf5_v]; exact mul_ne_zero hf20 hg0
  refine ⟨hf3_t, hf4_t, hf5_t, he_t, hh_t, hf50, ?_, ?_, ?_⟩
  · rw [psi448_add, twAdd, hf3_v, hf5_v, he_eq, hf2_eq, hg_eq]
    change _ = (x * y + y * x) / (1 + dTw448F * x * x * y * y)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) hd2) (mul_ne_zero (pow_ne_zero 2 hz0) hd1)) hd1]
    ring
  · rw [psi448_add, twAdd, hf4_v, hf5_v, hh_eq, hf2_eq, hg_eq]
    change _ = (y * y + x * x) / (1 - dTw448F * x * x * y * y)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) hd2) (mul_ne_zero (pow_ne_zero 2 hz0) hd1)) hd2]
    ring
  · rw [hf3_v, hf4_v, hf5_v]; field_simp [hf20, hg0]

@[step]
theorem ExtensiblePoint.add_affine_niels_assign_spec (ep : ExtensiblePoint) (np : AffineNielsPoint)
    (P Q : UntwPoint d448F) (hP : ExtRepr ep P) (hQ : AffNielsRepr np Q) :
    ExtensiblePoint.add_affine_niels_assign ep np ⦃ ep' => ExtRepr ep' (P + Q) ⦄ := by
  obtain ⟨hx, hy, hz, ht1, ht2, hz0, hxv, hyv, htv⟩ := hP
  obtain ⟨hyp, hym, htd, hyp_v, hym_v, htd_v⟩ := hQ
  unfold ExtensiblePoint.add_affine_niels_assign
  step with Field.mul_spec ep.t1 ep.t2 ht1 ht2 as ⟨t, ht_t, ht_v⟩
  step with Field.sub_spec ep.y ep.x hy hx as ⟨f, hf_l, hf_v⟩
  step with Field.loose_spec np.y_minus_x hym as ⟨lym, hlym_eq, hlym_l⟩
  step with Loose.mul_spec f lym hf_l hlym_l as ⟨a, ha_t, ha_v⟩
  step with Field.add_spec ep.x ep.y hx hy as ⟨f1, hf1_l, hf1_v⟩
  step with Field.loose_spec np.y_plus_x hyp as ⟨lyp, hlyp_eq, hlyp_l⟩
  step with Loose.mul_spec f1 lyp hf1_l hlyp_l as ⟨b, hb_t, hb_v⟩
  step with Field.mul_spec np.td t htd ht_t as ⟨c, hc_t, hc_v⟩
  step with Field.add_spec b a hb_t ha_t as ⟨dl, hdl_l, hdl_v⟩
  step with Loose.carry_spec dl hdl_l as ⟨d, hd_t, hd_v⟩
  step with Field.sub_spec b a hb_t ha_t as ⟨el, hel_l, hel_v⟩
  step with Loose.carry_spec el hel_l as ⟨e, he_t, he_v⟩
  step with Field.sub_spec ep.z c hz hc_t as ⟨f2, hf2_l, hf2_v⟩
  step with Field.add_spec ep.z c hz hc_t as ⟨g, hg_l, hg_v⟩
  step with Field.loose_spec e he_t as ⟨le_, hle_eq, hle_l⟩
  step with Loose.mul_spec le_ f2 hle_l hf2_l as ⟨f3, hf3_t, hf3_v⟩
  step with Field.loose_spec d hd_t as ⟨ld, hld_eq, hld_l⟩
  step with Loose.mul_spec g ld hg_l hld_l as ⟨f4, hf4_t, hf4_v⟩
  step with Loose.mul_spec f2 g hf2_l hg_l as ⟨f5, hf5_t, hf5_v⟩
  subst lym lyp le_ ld
  set x1 := (psi448 P).1; set y1 := (psi448 P).2
  set x2 := (psi448 Q).1; set y2 := (psi448 Q).2
  set Z := feVal ep.z
  have hxZ : feVal ep.x = x1 * Z := (div_eq_iff hz0).mp hxv
  have hyZ : feVal ep.y = y1 * Z := (div_eq_iff hz0).mp hyv
  have htZ : feVal t = x1 * y1 * Z := by rw [ht_v, htv, hxZ, hyZ]; field_simp [hz0]
  have hd1 : 1 + dTw448F * x1 * x2 * y1 * y2 ≠ 0 := psi448_twAdd_one_add_ne_zero P Q
  have hd2 : 1 - dTw448F * x1 * x2 * y1 * y2 ≠ 0 := psi448_twAdd_one_sub_ne_zero P Q
  have h2 := two_ne_zero_448
  have he_eq : feVal e = Z * (x1 * y2 + y1 * x2) := by
    rw [he_v, hel_v, hb_v, ha_v, hf1_v, hf_v, hyp_v, hym_v, hxZ, hyZ]; field_simp; ring
  have hd_eq : feVal d = Z * (y1 * y2 + x1 * x2) := by
    rw [hd_v, hdl_v, hb_v, ha_v, hf1_v, hf_v, hyp_v, hym_v, hxZ, hyZ]; field_simp; ring
  have hf2_eq : feVal f2 = Z * (1 - dTw448F * x1 * x2 * y1 * y2) := by
    rw [hf2_v, hc_v, htd_v, htZ]; ring
  have hg_eq : feVal g = Z * (1 + dTw448F * x1 * x2 * y1 * y2) := by
    rw [hg_v, hc_v, htd_v, htZ]; ring
  have hf20 : feVal f2 ≠ 0 := by rw [hf2_eq]; exact mul_ne_zero hz0 hd2
  have hg0 : feVal g ≠ 0 := by rw [hg_eq]; exact mul_ne_zero hz0 hd1
  have hf50 : feVal f5 ≠ 0 := by rw [hf5_v]; exact mul_ne_zero hf20 hg0
  refine ⟨hf3_t, hf4_t, hf5_t, he_t, hd_t, hf50, ?_, ?_, ?_⟩
  · rw [psi448_add, twAdd, hf3_v, hf5_v, he_eq, hf2_eq, hg_eq]
    change _ = (x1 * y2 + y1 * x2) / (1 + dTw448F * x1 * x2 * y1 * y2)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hz0 hd2) (mul_ne_zero hz0 hd1)) hd1]
    ring
  · rw [psi448_add, twAdd, hf4_v, hf5_v, hd_eq, hf2_eq, hg_eq]
    change _ = (y1 * y2 + x1 * x2) / (1 - dTw448F * x1 * x2 * y1 * y2)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hz0 hd2) (mul_ne_zero hz0 hd1)) hd2]
    ring
  · rw [hf3_v, hf4_v, hf5_v]; field_simp [hf20, hg0]

@[step]
theorem ExtensiblePoint.sub_affine_niels_assign_spec (ep : ExtensiblePoint) (np : AffineNielsPoint)
    (P Q : UntwPoint d448F) (hP : ExtRepr ep P) (hQ : AffNielsRepr np Q) :
    ExtensiblePoint.sub_affine_niels_assign ep np ⦃ ep' => ExtRepr ep' (P - Q) ⦄ := by
  obtain ⟨hx, hy, hz, ht1, ht2, hz0, hxv, hyv, htv⟩ := hP
  obtain ⟨hyp, hym, htd, hyp_v, hym_v, htd_v⟩ := hQ
  unfold ExtensiblePoint.sub_affine_niels_assign
  step with Field.mul_spec ep.t1 ep.t2 ht1 ht2 as ⟨t, ht_t, ht_v⟩
  step with Field.sub_spec ep.y ep.x hy hx as ⟨f, hf_l, hf_v⟩
  step with Field.loose_spec np.y_plus_x hyp as ⟨lyp, hlyp_eq, hlyp_l⟩
  step with Loose.mul_spec f lyp hf_l hlyp_l as ⟨a, ha_t, ha_v⟩
  step with Field.add_spec ep.x ep.y hx hy as ⟨f1, hf1_l, hf1_v⟩
  step with Field.loose_spec np.y_minus_x hym as ⟨lym, hlym_eq, hlym_l⟩
  step with Loose.mul_spec f1 lym hf1_l hlym_l as ⟨b, hb_t, hb_v⟩
  step with Field.mul_spec np.td t htd ht_t as ⟨c, hc_t, hc_v⟩
  step with Field.add_spec b a hb_t ha_t as ⟨dl, hdl_l, hdl_v⟩
  step with Loose.carry_spec dl hdl_l as ⟨d, hd_t, hd_v⟩
  step with Field.sub_spec b a hb_t ha_t as ⟨el, hel_l, hel_v⟩
  step with Loose.carry_spec el hel_l as ⟨e, he_t, he_v⟩
  step with Field.add_spec ep.z c hz hc_t as ⟨f2, hf2_l, hf2_v⟩
  step with Field.sub_spec ep.z c hz hc_t as ⟨g, hg_l, hg_v⟩
  step with Field.loose_spec e he_t as ⟨le_, hle_eq, hle_l⟩
  step with Loose.mul_spec le_ f2 hle_l hf2_l as ⟨f3, hf3_t, hf3_v⟩
  step with Field.loose_spec d hd_t as ⟨ld, hld_eq, hld_l⟩
  step with Loose.mul_spec g ld hg_l hld_l as ⟨f4, hf4_t, hf4_v⟩
  step with Loose.mul_spec f2 g hf2_l hg_l as ⟨f5, hf5_t, hf5_v⟩
  subst lyp lym le_ ld
  set x1 := (psi448 P).1; set y1 := (psi448 P).2
  set x2 := (psi448 Q).1; set y2 := (psi448 Q).2
  set Z := feVal ep.z
  have hxZ : feVal ep.x = x1 * Z := (div_eq_iff hz0).mp hxv
  have hyZ : feVal ep.y = y1 * Z := (div_eq_iff hz0).mp hyv
  have htZ : feVal t = x1 * y1 * Z := by rw [ht_v, htv, hxZ, hyZ]; field_simp [hz0]
  have hd1 : 1 + dTw448F * x1 * (-x2) * y1 * y2 ≠ 0 := by
    simpa [psi448_neg, x1, y1, x2, y2] using psi448_twAdd_one_add_ne_zero P (-Q)
  have hd2 : 1 - dTw448F * x1 * (-x2) * y1 * y2 ≠ 0 := by
    simpa [psi448_neg, x1, y1, x2, y2] using psi448_twAdd_one_sub_ne_zero P (-Q)
  have h2 := two_ne_zero_448
  have he_eq : feVal e = Z * (x1 * y2 + y1 * (-x2)) := by
    rw [he_v, hel_v, hb_v, ha_v, hf1_v, hf_v, hyp_v, hym_v, hxZ, hyZ]; field_simp; ring
  have hd_eq : feVal d = Z * (y1 * y2 + x1 * (-x2)) := by
    rw [hd_v, hdl_v, hb_v, ha_v, hf1_v, hf_v, hyp_v, hym_v, hxZ, hyZ]; field_simp; ring
  have hf2_eq : feVal f2 = Z * (1 - dTw448F * x1 * (-x2) * y1 * y2) := by
    rw [hf2_v, hc_v, htd_v, htZ]; ring
  have hg_eq : feVal g = Z * (1 + dTw448F * x1 * (-x2) * y1 * y2) := by
    rw [hg_v, hc_v, htd_v, htZ]; ring
  have hf20 : feVal f2 ≠ 0 := by rw [hf2_eq]; exact mul_ne_zero hz0 hd2
  have hg0 : feVal g ≠ 0 := by rw [hg_eq]; exact mul_ne_zero hz0 hd1
  have hf50 : feVal f5 ≠ 0 := by rw [hf5_v]; exact mul_ne_zero hf20 hg0
  refine ⟨hf3_t, hf4_t, hf5_t, he_t, hd_t, hf50, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg, psi448_add, psi448_neg, twAdd, hf3_v, hf5_v, he_eq, hf2_eq, hg_eq]
    change _ = (x1 * y2 + y1 * (-x2)) / (1 + dTw448F * x1 * (-x2) * y1 * y2)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hz0 hd2) (mul_ne_zero hz0 hd1)) hd1]
    ring
  · rw [sub_eq_add_neg, psi448_add, psi448_neg, twAdd, hf4_v, hf5_v, hd_eq, hf2_eq, hg_eq]
    change _ = (y1 * y2 + x1 * (-x2)) / (1 - dTw448F * x1 * (-x2) * y1 * y2)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hz0 hd2) (mul_ne_zero hz0 hd1)) hd2]
    ring
  · rw [hf3_v, hf4_v, hf5_v]; field_simp [hf20, hg0]

@[step]
theorem ExtensiblePoint.add_projective_niels_assign_spec (ep : ExtensiblePoint) (np : ProjectiveNielsPoint)
    (P Q : UntwPoint d448F) (hP : ExtRepr ep P) (hQ : ProjNielsRepr np Q) :
    ExtensiblePoint.add_projective_niels_assign ep np ⦃ ep' => ExtRepr ep' (P + Q) ⦄ := by
  obtain ⟨hx, hy, hz, ht1, ht2, hz0, hxv, hyv, htv⟩ := hP
  obtain ⟨hyp, hym, hnz, htd, hnz0, hny, hnx, htd_v⟩ := hQ
  unfold ExtensiblePoint.add_projective_niels_assign
  step with Field.mul_spec ep.t1 ep.t2 ht1 ht2 as ⟨t, ht_t, ht_v⟩
  step with Field.mul_spec ep.z np.z hz hnz as ⟨z, hzz_t, hzz_v⟩
  step with Field.sub_spec ep.y ep.x hy hx as ⟨f, hf_l, hf_v⟩
  step with Field.loose_spec np.y_minus_x hym as ⟨lym, hlym_eq, hlym_l⟩
  step with Loose.mul_spec f lym hf_l hlym_l as ⟨a, ha_t, ha_v⟩
  step with Field.add_spec ep.y ep.x hy hx as ⟨f1, hf1_l, hf1_v⟩
  step with Field.loose_spec np.y_plus_x hyp as ⟨lyp, hlyp_eq, hlyp_l⟩
  step with Loose.mul_spec f1 lyp hf1_l hlyp_l as ⟨b, hb_t, hb_v⟩
  step with Field.mul_spec np.td t htd ht_t as ⟨c, hc_t, hc_v⟩
  step with Field.add_spec b a hb_t ha_t as ⟨dl, hdl_l, hdl_v⟩
  step with Loose.carry_spec dl hdl_l as ⟨d, hd_t, hd_v⟩
  step with Field.sub_spec b a hb_t ha_t as ⟨el, hel_l, hel_v⟩
  step with Loose.carry_spec el hel_l as ⟨e, he_t, he_v⟩
  step with Field.sub_spec z c hzz_t hc_t as ⟨f2, hf2_l, hf2_v⟩
  step with Field.add_spec z c hzz_t hc_t as ⟨g, hg_l, hg_v⟩
  step with Field.loose_spec e he_t as ⟨le_, hle_eq, hle_l⟩
  step with Loose.mul_spec le_ f2 hle_l hf2_l as ⟨f3, hf3_t, hf3_v⟩
  step with Field.loose_spec d hd_t as ⟨ld, hld_eq, hld_l⟩
  step with Loose.mul_spec g ld hg_l hld_l as ⟨f4, hf4_t, hf4_v⟩
  step with Loose.mul_spec f2 g hf2_l hg_l as ⟨f5, hf5_t, hf5_v⟩
  subst lym lyp le_ ld
  set x1 := (psi448 P).1; set y1 := (psi448 P).2
  set x2 := (psi448 Q).1; set y2 := (psi448 Q).2
  set Z1 := feVal ep.z; set Z2 := feVal np.z
  have h2 := two_ne_zero_448
  have hxZ : feVal ep.x = x1 * Z1 := (div_eq_iff hz0).mp hxv
  have hyZ : feVal ep.y = y1 * Z1 := (div_eq_iff hz0).mp hyv
  have htZ : feVal t = x1 * y1 * Z1 := by rw [ht_v, htv, hxZ, hyZ]; field_simp [hz0]
  have hyp_eq : feVal np.y_plus_x = (y2 + x2) * Z2 / 2 := by
    have h1 := (div_eq_iff hnz0).mp hny
    have h3 := (div_eq_iff hnz0).mp hnx
    rw [eq_div_iff h2]; linear_combination h1 + h3
  have hym_eq : feVal np.y_minus_x = (y2 - x2) * Z2 / 2 := by
    have h1 := (div_eq_iff hnz0).mp hny
    have h3 := (div_eq_iff hnz0).mp hnx
    rw [eq_div_iff h2]; linear_combination h1 - h3
  have hd1 : 1 + dTw448F * x1 * x2 * y1 * y2 ≠ 0 := psi448_twAdd_one_add_ne_zero P Q
  have hd2 : 1 - dTw448F * x1 * x2 * y1 * y2 ≠ 0 := psi448_twAdd_one_sub_ne_zero P Q
  have hZ12 : Z1 * Z2 ≠ 0 := mul_ne_zero hz0 hnz0
  have he_eq : feVal e = (Z1 * Z2) * (x1 * y2 + y1 * x2) := by
    rw [he_v, hel_v, hb_v, ha_v, hf1_v, hf_v, hyp_eq, hym_eq, hxZ, hyZ]; field_simp; ring
  have hd_eq : feVal d = (Z1 * Z2) * (y1 * y2 + x1 * x2) := by
    rw [hd_v, hdl_v, hb_v, ha_v, hf1_v, hf_v, hyp_eq, hym_eq, hxZ, hyZ]; field_simp; ring
  have hf2_eq : feVal f2 = (Z1 * Z2) * (1 - dTw448F * x1 * x2 * y1 * y2) := by
    rw [hf2_v, hzz_v, hc_v, htd_v, htZ]; ring
  have hg_eq : feVal g = (Z1 * Z2) * (1 + dTw448F * x1 * x2 * y1 * y2) := by
    rw [hg_v, hzz_v, hc_v, htd_v, htZ]; ring
  have hf20 : feVal f2 ≠ 0 := by rw [hf2_eq]; exact mul_ne_zero hZ12 hd2
  have hg0 : feVal g ≠ 0 := by rw [hg_eq]; exact mul_ne_zero hZ12 hd1
  have hf50 : feVal f5 ≠ 0 := by rw [hf5_v]; exact mul_ne_zero hf20 hg0
  refine ⟨hf3_t, hf4_t, hf5_t, he_t, hd_t, hf50, ?_, ?_, ?_⟩
  · rw [psi448_add, twAdd, hf3_v, hf5_v, he_eq, hf2_eq, hg_eq]
    change _ = (x1 * y2 + y1 * x2) / (1 + dTw448F * x1 * x2 * y1 * y2)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hZ12 hd2) (mul_ne_zero hZ12 hd1)) hd1]
    ring
  · rw [psi448_add, twAdd, hf4_v, hf5_v, hd_eq, hf2_eq, hg_eq]
    change _ = (y1 * y2 + x1 * x2) / (1 - dTw448F * x1 * x2 * y1 * y2)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hZ12 hd2) (mul_ne_zero hZ12 hd1)) hd2]
    ring
  · rw [hf3_v, hf4_v, hf5_v]; field_simp [hf20, hg0]

@[step]
theorem ExtensiblePoint.sub_projective_niels_assign_spec (ep : ExtensiblePoint) (np : ProjectiveNielsPoint)
    (P Q : UntwPoint d448F) (hP : ExtRepr ep P) (hQ : ProjNielsRepr np Q) :
    ExtensiblePoint.sub_projective_niels_assign ep np ⦃ ep' => ExtRepr ep' (P - Q) ⦄ := by
  obtain ⟨hx, hy, hz, ht1, ht2, hz0, hxv, hyv, htv⟩ := hP
  obtain ⟨hyp, hym, hnz, htd, hnz0, hny, hnx, htd_v⟩ := hQ
  unfold ExtensiblePoint.sub_projective_niels_assign
  step with Field.mul_spec ep.t1 ep.t2 ht1 ht2 as ⟨t, ht_t, ht_v⟩
  step with Field.mul_spec ep.z np.z hz hnz as ⟨z, hzz_t, hzz_v⟩
  step with Field.sub_spec ep.y ep.x hy hx as ⟨f, hf_l, hf_v⟩
  step with Field.loose_spec np.y_plus_x hyp as ⟨lyp, hlyp_eq, hlyp_l⟩
  step with Loose.mul_spec f lyp hf_l hlyp_l as ⟨a, ha_t, ha_v⟩
  step with Field.add_spec ep.y ep.x hy hx as ⟨f1, hf1_l, hf1_v⟩
  step with Field.loose_spec np.y_minus_x hym as ⟨lym, hlym_eq, hlym_l⟩
  step with Loose.mul_spec f1 lym hf1_l hlym_l as ⟨b, hb_t, hb_v⟩
  step with Field.mul_spec np.td t htd ht_t as ⟨c, hc_t, hc_v⟩
  step with Field.add_spec b a hb_t ha_t as ⟨dl, hdl_l, hdl_v⟩
  step with Loose.carry_spec dl hdl_l as ⟨d, hd_t, hd_v⟩
  step with Field.sub_spec b a hb_t ha_t as ⟨el, hel_l, hel_v⟩
  step with Loose.carry_spec el hel_l as ⟨e, he_t, he_v⟩
  step with Field.add_spec z c hzz_t hc_t as ⟨f2, hf2_l, hf2_v⟩
  step with Field.sub_spec z c hzz_t hc_t as ⟨g, hg_l, hg_v⟩
  step with Field.loose_spec e he_t as ⟨le_, hle_eq, hle_l⟩
  step with Loose.mul_spec le_ f2 hle_l hf2_l as ⟨f3, hf3_t, hf3_v⟩
  step with Field.loose_spec d hd_t as ⟨ld, hld_eq, hld_l⟩
  step with Loose.mul_spec g ld hg_l hld_l as ⟨f4, hf4_t, hf4_v⟩
  step with Loose.mul_spec f2 g hf2_l hg_l as ⟨f5, hf5_t, hf5_v⟩
  subst lyp lym le_ ld
  set x1 := (psi448 P).1; set y1 := (psi448 P).2
  set x2 := (psi448 Q).1; set y2 := (psi448 Q).2
  set Z1 := feVal ep.z; set Z2 := feVal np.z
  have h2 := two_ne_zero_448
  have hxZ : feVal ep.x = x1 * Z1 := (div_eq_iff hz0).mp hxv
  have hyZ : feVal ep.y = y1 * Z1 := (div_eq_iff hz0).mp hyv
  have htZ : feVal t = x1 * y1 * Z1 := by rw [ht_v, htv, hxZ, hyZ]; field_simp [hz0]
  have hyp_eq : feVal np.y_plus_x = (y2 + x2) * Z2 / 2 := by
    have h1 := (div_eq_iff hnz0).mp hny
    have h3 := (div_eq_iff hnz0).mp hnx
    rw [eq_div_iff h2]; linear_combination h1 + h3
  have hym_eq : feVal np.y_minus_x = (y2 - x2) * Z2 / 2 := by
    have h1 := (div_eq_iff hnz0).mp hny
    have h3 := (div_eq_iff hnz0).mp hnx
    rw [eq_div_iff h2]; linear_combination h1 - h3
  have hd1 : 1 + dTw448F * x1 * (-x2) * y1 * y2 ≠ 0 := by
    simpa [psi448_neg, x1, y1, x2, y2] using psi448_twAdd_one_add_ne_zero P (-Q)
  have hd2 : 1 - dTw448F * x1 * (-x2) * y1 * y2 ≠ 0 := by
    simpa [psi448_neg, x1, y1, x2, y2] using psi448_twAdd_one_sub_ne_zero P (-Q)
  have hZ12 : Z1 * Z2 ≠ 0 := mul_ne_zero hz0 hnz0
  have he_eq : feVal e = (Z1 * Z2) * (x1 * y2 + y1 * (-x2)) := by
    rw [he_v, hel_v, hb_v, ha_v, hf1_v, hf_v, hyp_eq, hym_eq, hxZ, hyZ]; field_simp; ring
  have hd_eq : feVal d = (Z1 * Z2) * (y1 * y2 + x1 * (-x2)) := by
    rw [hd_v, hdl_v, hb_v, ha_v, hf1_v, hf_v, hyp_eq, hym_eq, hxZ, hyZ]; field_simp; ring
  have hf2_eq : feVal f2 = (Z1 * Z2) * (1 - dTw448F * x1 * (-x2) * y1 * y2) := by
    rw [hf2_v, hzz_v, hc_v, htd_v, htZ]; ring
  have hg_eq : feVal g = (Z1 * Z2) * (1 + dTw448F * x1 * (-x2) * y1 * y2) := by
    rw [hg_v, hzz_v, hc_v, htd_v, htZ]; ring
  have hf20 : feVal f2 ≠ 0 := by rw [hf2_eq]; exact mul_ne_zero hZ12 hd2
  have hg0 : feVal g ≠ 0 := by rw [hg_eq]; exact mul_ne_zero hZ12 hd1
  have hf50 : feVal f5 ≠ 0 := by rw [hf5_v]; exact mul_ne_zero hf20 hg0
  refine ⟨hf3_t, hf4_t, hf5_t, he_t, hd_t, hf50, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg, psi448_add, psi448_neg, twAdd, hf3_v, hf5_v, he_eq, hf2_eq, hg_eq]
    change _ = (x1 * y2 + y1 * (-x2)) / (1 + dTw448F * x1 * (-x2) * y1 * y2)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hZ12 hd2) (mul_ne_zero hZ12 hd1)) hd1]
    ring
  · rw [sub_eq_add_neg, psi448_add, psi448_neg, twAdd, hf4_v, hf5_v, hd_eq, hf2_eq, hg_eq]
    change _ = (y1 * y2 + x1 * (-x2)) / (1 - dTw448F * x1 * (-x2) * y1 * y2)
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hZ12 hd2) (mul_ne_zero hZ12 hd1)) hd2]
    ring
  · rw [hf3_v, hf4_v, hf5_v]; field_simp [hf20, hg0]

/-! ## Section 3: 4-isogenies, compression, decompression, and Montgomery map -/

@[step]
theorem twisted_to_untwisted_spec (x y z : Fe) (P : UntwPoint d448F)
    (hx : FeTight x) (hy : FeTight y) (hz : FeTight z) (hz0 : feVal z ≠ 0)
    (hxv : feVal x / feVal z = (psi448 P).1) (hyv : feVal y / feVal z = (psi448 P).2) :
    twisted_to_untwisted x y z ⦃ out => UntwProjRepr out.1 out.2.1 out.2.2 (4 • P) ⦄ := by
  unfold twisted_to_untwisted
  step with Field.loose_spec x hx as ⟨lx, hlx_eq, hlx_l⟩
  step with Loose.square_spec lx hlx_l as ⟨a, ha_t, ha_v⟩
  step with Field.loose_spec y hy as ⟨ly, hly_eq, hly_l⟩
  step with Loose.square_spec ly hly_l as ⟨b, hb_t, hb_v⟩
  step with Field.loose_spec z hz as ⟨lz, hlz_eq, hlz_l⟩
  step with Loose.square_spec lz hlz_l as ⟨c, hc_t, hc_v⟩
  step with Field.add_spec c c hc_t hc_t as ⟨dl, hdl_l, hdl_v⟩
  step with Loose.carry_spec dl hdl_l as ⟨d, hd_t, hd_v⟩
  step with Field.sub_spec b a hb_t ha_t as ⟨ypl, hypl_l, hypl_v⟩
  step with Loose.carry_spec ypl hypl_l as ⟨yp, hyp_t, hyp_v⟩
  step with Field.add_spec b a hb_t ha_t as ⟨yml, hyml_l, hyml_v⟩
  step with Loose.carry_spec yml hyml_l as ⟨ym, hym_t, hym_v⟩
  step with Field.sub_spec d yp hd_t hyp_t as ⟨yden, hyden_l, hyden_v⟩
  step with Field.add_spec x y hx hy as ⟨f, hf_l, hf_v⟩
  step with Loose.square_spec f hf_l as ⟨f1, hf1_t, hf1_v⟩
  step with Field.sub_spec f1 ym hf1_t hym_t as ⟨xy2, hxy2_l, hxy2_v⟩
  step with Loose.mul_spec xy2 yden hxy2_l hyden_l as ⟨ox, hox_t, hox_v⟩
  step with Field.mul_spec yp ym hyp_t hym_t as ⟨oy, hoy_t, hoy_v⟩
  step with Field.loose_spec ym hym_t as ⟨lym, hlym_eq, hlym_l⟩
  step with Loose.mul_spec lym yden hlym_l hyden_l as ⟨oz, hoz_t, hoz_v⟩
  subst lx ly lz lym
  set tx := (psi448 P).1; set ty := (psi448 P).2; set Z := feVal z
  have hxZ : feVal x = tx * Z := (div_eq_iff hz0).mp hxv
  have hyZ : feVal y = ty * Z := (div_eq_iff hz0).mp hyv
  have htw : TwOnCurve (tx, ty) := psi448_on_twisted P
  have hym_ne : ty ^ 2 + tx ^ 2 ≠ 0 := tw_ysq_add_xsq_ne_zero htw
  have hyden_ne : 2 - (ty ^ 2 - tx ^ 2) ≠ 0 := tw_two_sub_diff_sq_ne_zero htw
  have hyp_eq : feVal yp = Z ^ 2 * (ty ^ 2 - tx ^ 2) := by
    rw [hyp_v, hypl_v, hb_v, ha_v, hxZ, hyZ]; ring
  have hym_eq : feVal ym = Z ^ 2 * (ty ^ 2 + tx ^ 2) := by
    rw [hym_v, hyml_v, hb_v, ha_v, hxZ, hyZ]; ring
  have hyden_eq : feVal yden = Z ^ 2 * (2 - (ty ^ 2 - tx ^ 2)) := by
    rw [hyden_v, hd_v, hdl_v, hc_v, hyp_eq]; ring
  have hxy2_eq : feVal xy2 = Z ^ 2 * (2 * tx * ty) := by
    rw [hxy2_v, hf1_v, hf_v, hym_v, hyml_v, ha_v, hb_v, hxZ, hyZ]; ring
  have hym0 : feVal ym ≠ 0 := by rw [hym_eq]; exact mul_ne_zero (pow_ne_zero 2 hz0) hym_ne
  have hyden0 : feVal yden ≠ 0 := by rw [hyden_eq]; exact mul_ne_zero (pow_ne_zero 2 hz0) hyden_ne
  have hoz0 : feVal oz ≠ 0 := by rw [hoz_v]; exact mul_ne_zero hym0 hyden0
  have hphi := phi448_psi448 P
  have hphi1 : (4 • P).1.1 = 2 * tx * ty / (ty ^ 2 + tx ^ 2) := by
    have := congrArg Prod.fst hphi; simpa [phi448, tx, ty] using this.symm
  have hphi2 : (4 • P).1.2 = (ty ^ 2 - tx ^ 2) / (2 - (ty ^ 2 - tx ^ 2)) := by
    have := congrArg Prod.snd hphi; simpa [phi448, tx, ty] using this.symm
  refine ⟨hox_t, hoy_t, hoz_t, hoz0, ?_, ?_⟩
  · rw [hox_v, hoz_v, mul_div_mul_right _ _ hyden0, hxy2_eq, hym_eq, hphi1]
    field_simp [pow_ne_zero 2 hz0, hym_ne]
  · rw [hoy_v, hoz_v, mul_comm (feVal yp) (feVal ym), mul_div_mul_left _ _ hym0, hyp_eq, hyden_eq, hphi2]
    field_simp [pow_ne_zero 2 hz0, hyden_ne]

@[step]
theorem affine_untwisted_to_twisted_spec (x y : Fe) (P : UntwPoint d448F)
    (hx : FeTight x) (hy : FeTight y) (hxv : feVal x = P.1.1) (hyv : feVal y = P.1.2) :
    affine_untwisted_to_twisted x y ⦃ tw => TwRepr tw P ⦄ := by
  unfold affine_untwisted_to_twisted
  step with Field.loose_spec x hx as ⟨lx, hlx_eq, hlx_l⟩
  step with Loose.square_spec lx hlx_l as ⟨xx, hxx_t, hxx_v⟩
  step with Field.loose_spec y hy as ⟨ly, hly_eq, hly_l⟩
  step with Loose.square_spec ly hly_l as ⟨yy, hyy_t, hyy_v⟩
  step with Field.add_spec yy xx hyy_t hxx_t as ⟨el, hel_l, hel_v⟩
  step with Loose.carry_spec el hel_l as ⟨e, he_t, he_v⟩
  step with Field.sub_spec yy xx hyy_t hxx_t as ⟨fl, hfl_l, hfl_v⟩
  step with Loose.carry_spec fl hfl_l as ⟨f, hf_t, hf_v⟩
  step with Field.small_spec 2#u16 as ⟨two, htwo_t, htwo_v⟩
  step with Field.sub_spec two e htwo_t he_t as ⟨g, hg_l, hg_v⟩
  step with Field.add_spec x y hx hy as ⟨f1, hf1_l, hf1_v⟩
  step with Loose.square_spec f1 hf1_l as ⟨f2, hf2_t, hf2_v⟩
  step with Field.sub_spec f2 e hf2_t he_t as ⟨xy2, hxy2_l, hxy2_v⟩
  step with Loose.mul_spec xy2 g hxy2_l hg_l as ⟨tx, htx_t, htx_v⟩
  step with Field.mul_spec e f he_t hf_t as ⟨ty, hty_t, hty_v⟩
  step with Field.loose_spec f hf_t as ⟨lf, hlf_eq, hlf_l⟩
  step with Loose.mul_spec lf g hlf_l hg_l as ⟨tz, htz_t, htz_v⟩
  step with Field.loose_spec e he_t as ⟨le_, hle_eq, hle_l⟩
  step with Loose.mul_spec xy2 le_ hxy2_l hle_l as ⟨tt, htt_t, htt_v⟩
  subst lx ly lf le_
  have he_eq : feVal e = P.1.2 ^ 2 + P.1.1 ^ 2 := by rw [he_v, hel_v, hyy_v, hxx_v, hxv, hyv]; ring
  have hf_eq : feVal f = P.1.2 ^ 2 - P.1.1 ^ 2 := by rw [hf_v, hfl_v, hyy_v, hxx_v, hxv, hyv]; ring
  have hg_eq : feVal g = 2 - (P.1.1 ^ 2 + P.1.2 ^ 2) := by rw [hg_v, htwo_v, he_eq]; norm_num; ring
  have hxy2_eq : feVal xy2 = 2 * P.1.1 * P.1.2 := by
    rw [hxy2_v, hf2_v, hf1_v, he_v, hel_v, hyy_v, hxx_v, hxv, hyv]; ring
  have hf0 : feVal f ≠ 0 := by rw [hf_eq]; exact untw_ysq_sub_xsq_ne_zero P
  have hg0 : feVal g ≠ 0 := by rw [hg_eq]; exact untw_two_sub_sum_sq_ne_zero P
  have htz0 : feVal tz ≠ 0 := by rw [htz_v]; exact mul_ne_zero hf0 hg0
  refine ⟨htx_t, hty_t, htz_t, htt_t, htz0, ?_, ?_, ?_⟩
  · rw [htx_v, htz_v, mul_div_mul_right _ _ hg0, hxy2_eq, hf_eq, psi448]
  · rw [hty_v, htz_v, mul_comm (feVal e) (feVal f), mul_div_mul_left _ _ hf0, he_eq, hg_eq, psi448]
    congr 1; ring
  · rw [htt_v, htx_v, hty_v, htz_v]; field_simp [hf0, hg0]

/-! ### Encoding helpers -/

theorem leBytesOf448_eq_of_leNat (bs : List U8) (k n : Nat) (hlen : bs.length = k) (hn : leNat bs = n) :
    bs = leBytesOf448 k n := by
  subst hn
  induction bs generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ _ => simp at hlen
  | cons b tl ih =>
    cases k with
    | zero => simp at hlen
    | succ m =>
      have hml : tl.length = m := by simpa using hlen
      unfold leBytesOf448
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · apply UScalar.eq_of_val_eq
        simp only [pow_zero, Nat.div_one, leNat_cons]
        have hb : b.val < 256 := b.hBounds
        change b.val = (b.val + 256 * leNat tl) % 256
        omega
      · conv_lhs => rw [ih m hml]
        unfold leBytesOf448
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, leNat_cons]
        have hb : b.val < 256 := b.hBounds
        have hdiv : (b.val + 256 * leNat tl) / 256 ^ (i + 1) = leNat tl / 256 ^ i := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul,
              show b.val + 256 * leNat tl = b.val + leNat tl * 256 by ring,
              Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hb, zero_add]
        rw [hdiv]

theorem ed448Encode_ofUntwPoint (P : UntwPoint d448F) :
    ed448Encode (ofUntwPoint P) = 2 ^ 455 * (P.1.1.val % 2) + P.1.2.val := by
  unfold ed448Encode ed448ModEncode ofUntwPoint
  have hx : P.1.1.val < p448 := P.1.1.val_lt
  have hy : P.1.2.val < p448 := P.1.2.val_lt
  have hmx : ((P.1.1.val : Int) % (p448 : Int)).toNat = P.1.1.val := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx)]; exact Int.toNat_natCast _
  have hmy : ((P.1.2.val : Int) % (p448 : Int)).toNat = P.1.2.val := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy)]; exact Int.toNat_natCast _
  rw [hmx, hmy]

theorem array_index_mut_range_to_spec {α : Type} {N : Usize} (a : Std.Array α N) (hi : Usize)
    (hhi : hi.val ≤ N.val) :
    core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice α))
      a { «end» := hi }
      ⦃ s back => s.length = hi.val ∧
          ∀ t : Slice α, t.length = hi.val →
            (back t).val = t.val ++ a.val.drop hi.val ⦄ := by
  have hl : a.val.length = N.val := a.property
  unfold core.array.Array.index_mut
  simp only [core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  rw [ite_eq_left (by simp [Slice.length, hl]; omega)]
  simp only [Std.bind_tc_ok, WP.spec_ok]
  refine ⟨by simp [Slice.length, List.slice, Array.val_to_slice, hl]; omega, fun t ht => ?_⟩
  have ht' : t.val.length = hi.val := ht
  rw [Array.from_slice_val _ _ (by simp [List.length_setSlice!, hl])]
  simp only [Array.val_to_slice, Slice.from_val, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero]
  have hmin : min t.val.length a.val.length = hi.val := by omega
  rw [hmin, Nat.zero_add, List.take_of_length_le (show t.val.length ≤ hi.val by omega)]

private theorem compress_bytes_leNat (y_bytes : Array U8 56#usize) (b : Bool) (i1v : U8)
    (hi1 : i1v.val = ((core.convert.num.FromU8Bool.from b).val <<< 7) % U8.size) :
    leNat ((y_bytes.val ++ [0#u8]).set 56 i1v) = 2 ^ 455 * (if b then 1 else 0) + leNat y_bytes.val := by
  have hlen : y_bytes.val.length = 56 := y_bytes.property
  have hset : (y_bytes.val ++ [0#u8]).set 56 i1v = y_bytes.val ++ [i1v] := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2
    by_cases h56 : k < 56
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    · have hk56 : k = 56 := by simp [hlen] at hk1; omega
      subst hk56
      rw [List.getElem_set_self, List.getElem_append_right (by omega)]
      simp [hlen]
  rw [hset, leNat_append, leNat_cons, leNat_nil, mul_zero, add_zero, hlen]
  have hi_v : (core.convert.num.FromU8Bool.from b).val = if b then 1 else 0 := by cases b <;> rfl
  have hi1_v : i1v.val = 128 * (if b then 1 else 0) := by
    have hsz : U8.size = 256 := by scalar_tac
    rw [hi1, Nat.shiftLeft_eq, hsz, hi_v]
    cases b <;> norm_num
  rw [hi1_v]
  have hpow : (2 ^ (8 * 56) : Nat) * 128 = 2 ^ 455 := by norm_num
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero] <;> linarith [hpow]

@[step]
theorem compress_untwisted_spec (x y z : Fe) (P : UntwPoint d448F) (hP : UntwProjRepr x y z P) :
    compress_untwisted x y z ⦃ out =>
      leNat out.val = ed448Encode (ofUntwPoint P) ∧
      out.val = leBytesOf448 57 (ed448Encode (ofUntwPoint P)) ⦄ := by
  obtain ⟨hx, hy, hz, hz0, hxv, hyv⟩ := hP
  unfold compress_untwisted
  step with Field.invert_spec z hz as ⟨inv_z, hinv_t, hinv_v⟩
  step with Field.mul_spec x inv_z hx hinv_t as ⟨ax, hax_t, hax_v⟩
  step with Field.mul_spec y inv_z hy hinv_t as ⟨ay, hay_t, hay_v⟩
  step with array_index_mut_range_to_spec (Array.repeat 57#usize 0#u8) 56#usize (by scalar_tac) as ⟨s, back, hslen, hback⟩
  step with Field.encode_spec ay hay_t as ⟨a, ha_nat, ha_z, ha_lt⟩
  simp only [lift, bind_ok]
  have ha_slen : a.to_slice.length = 56 := by
    simp only [Slice.length, Array.val_to_slice, a.property]; scalar_tac
  step with copy_from_slice_spec core.marker.CopyU8 s a.to_slice (by omega) as ⟨s2, hs2⟩
  step with Field.is_odd_spec ax hax_t as ⟨b, hb⟩
  step as ⟨i1, hi1⟩
  step as ⟨out2, hout2⟩
  have hax_eq : feVal ax = P.1.1 := by rw [hax_v, hinv_v, ← div_eq_mul_inv, hxv]
  have hay_eq : feVal ay = P.1.2 := by rw [hay_v, hinv_v, ← div_eq_mul_inv, hyv]
  have ha_v : leNat a.val = (feVal ay).val := by
    rw [ha_nat]; unfold feVal; rw [ZMod.val_natCast]
  have hback_val : (back s2).val = a.val ++ [0#u8] := by
    have h1 := hback s2 (by rw [hs2]; exact ha_slen)
    rw [h1, hs2, Array.val_to_slice]
    have hdrop : (Array.repeat 57#usize 0#u8).val.drop 56 = [0#u8] := by
      rw [show (Array.repeat 57#usize 0#u8).val = List.replicate 57 0#u8 by rfl, List.drop_replicate]
      rfl
    rw [hdrop]
  have hle : leNat out2.val = ed448Encode (ofUntwPoint P) := by
    rw [hout2, Std.Array.set_val_eq, hback_val, show (56#usize).val = 56 by rfl]
    have h1 := compress_bytes_leNat a b i1 (by simpa [U8.size] using hi1)
    rw [h1, ha_v, hay_eq, ed448Encode_ofUntwPoint, hb, hax_eq]
    have hmod : P.1.1.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases hp : P.1.1.val % 2 = 1
    · simp [hp]
    · have : P.1.1.val % 2 = 0 := by omega
      simp [this]
  exact ⟨hle, leBytesOf448_eq_of_leNat out2.val 57 _ out2.property hle⟩

@[step]
theorem compress_untwisted_with_twisted_spec (x y z : Fe) (P : UntwPoint d448F) (hP : UntwProjRepr x y z P) :
    compress_untwisted_with_twisted x y z ⦃ res =>
      leNat res.1.val = ed448Encode (ofUntwPoint P) ∧
      res.1.val = leBytesOf448 57 (ed448Encode (ofUntwPoint P)) ∧
      TwRepr res.2 P ⦄ := by
  obtain ⟨hx, hy, hz, hz0, hxv, hyv⟩ := hP
  unfold compress_untwisted_with_twisted
  step with Field.invert_spec z hz as ⟨inv_z, hinv_t, hinv_v⟩
  step with Field.mul_spec x inv_z hx hinv_t as ⟨ax, hax_t, hax_v⟩
  step with Field.mul_spec y inv_z hy hinv_t as ⟨ay, hay_t, hay_v⟩
  step with array_index_mut_range_to_spec (Array.repeat 57#usize 0#u8) 56#usize (by scalar_tac) as ⟨s, back, hslen, hback⟩
  step with Field.encode_spec ay hay_t as ⟨a, ha_nat, ha_z, ha_lt⟩
  simp only [lift, bind_ok]
  have ha_slen : a.to_slice.length = 56 := by
    simp only [Slice.length, Array.val_to_slice, a.property]; scalar_tac
  step with copy_from_slice_spec core.marker.CopyU8 s a.to_slice (by omega) as ⟨s2, hs2⟩
  step with Field.is_odd_spec ax hax_t as ⟨b, hb⟩
  step as ⟨i1, hi1⟩
  step as ⟨out2, hout2⟩
  have hax_eq : feVal ax = P.1.1 := by rw [hax_v, hinv_v, ← div_eq_mul_inv, hxv]
  have hay_eq : feVal ay = P.1.2 := by rw [hay_v, hinv_v, ← div_eq_mul_inv, hyv]
  have ha_v : leNat a.val = (feVal ay).val := by
    rw [ha_nat]; unfold feVal; rw [ZMod.val_natCast]
  step with affine_untwisted_to_twisted_spec ax ay P hax_t hay_t hax_eq hay_eq as ⟨tw, htw⟩
  have hback_val : (back s2).val = a.val ++ [0#u8] := by
    have h1 := hback s2 (by rw [hs2]; exact ha_slen)
    rw [h1, hs2, Array.val_to_slice]
    have hdrop : (Array.repeat 57#usize 0#u8).val.drop 56 = [0#u8] := by
      rw [show (Array.repeat 57#usize 0#u8).val = List.replicate 57 0#u8 by rfl, List.drop_replicate]
      rfl
    rw [hdrop]
  have hle : leNat out2.val = ed448Encode (ofUntwPoint P) := by
    rw [hout2, Std.Array.set_val_eq, hback_val, show (56#usize).val = 56 by rfl]
    have h1 := compress_bytes_leNat a b i1 (by simpa [U8.size] using hi1)
    rw [h1, ha_v, hay_eq, ed448Encode_ofUntwPoint, hb, hax_eq]
    have hmod : P.1.1.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases hp : P.1.1.val % 2 = 1
    · simp [hp]
    · have : P.1.1.val % 2 = 0 := by omega
      simp [this]
  exact ⟨hle, leBytesOf448_eq_of_leNat out2.val 57 _ out2.property hle, htw⟩

/-! ### Decoding canonical Ed448 points and public keys -/

private theorem one_sub_d448F_mul_sq_ne_zero (y : ZMod p448) :
    1 - d448F * y ^ 2 ≠ 0 := by
  intro h
  have hy0 : y ≠ 0 := by intro hy; rw [hy] at h; norm_num at h
  apply d448F_not_square
  refine ⟨y⁻¹, ?_⟩
  have h1 : d448F * y ^ 2 = 1 := sub_eq_zero.mp h |>.symm
  field_simp [hy0]
  linear_combination h1

private theorem neg_val_mod2_flip (x : ZMod p448) (hx : x ≠ 0) :
    (-x).val % 2 = 1 - x.val % 2 := by
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h => hx ((ZMod.val_eq_zero x).mp h)
  have hxlt : x.val < p448 := x.val_lt
  have hneg : (-x).val = p448 - x.val := by
    simp [ZMod.neg_val, hx]
  have hp_odd : p448 % 2 = 1 := by unfold p448; decide
  rw [hneg]; omega

private theorem leNat_split_57 (bs : List U8) (hlen : bs.length = 57) :
    leNat bs = leNat (bs.take 56) + 2 ^ 448 * bs[56]!.val := by
  have hsp : bs = bs.take 56 ++ [bs[56]!] := by
    have htk : bs.take 57 = bs.take 56 ++ [bs[56]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [getElem!_pos bs 56 (by omega), ← htk, List.take_of_length_le (by omega)]
  conv_lhs => rw [hsp]
  rw [leNat_append, leNat_cons, leNat_nil, mul_zero, add_zero,
      show (bs.take 56).length = 56 by simp [hlen]]

private theorem decode_canonical_affine_body_spec (bytes : Array U8 57#usize) (sign_byte : U8)
    (hsb : sign_byte = bytes.val[56]!)
    (hsb_valid : sign_byte = 0#u8 ∨ sign_byte = 128#u8) :
    (do
      let i ← sign_byte >>> 7#i32
      let y_bytes := Array.repeat 56#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut y_bytes)
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
          { «end» := 56#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let y_bytes1 := to_slice_mut_back s2
      let o ← low.p448.fiat_p448_tight_field_element.canonical y_bytes1
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let fplfe ← low.p448.fiat_p448_tight_field_element.loose val
        let yy ← low.p448.fiat_p448_loose_field_element.square fplfe
        let fptfe ←
          low.p448.fiat_p448_tight_field_element.small
            low.generic.curve448.NEG_EDWARDS_D
        let neg_dyy ← low.p448.fiat_p448_tight_field_element.mul yy fptfe
        let fptfe1 ← low.p448.fiat_p448_tight_field_element.ONE
        let fplfe1 ← low.p448.fiat_p448_tight_field_element.sub fptfe1 yy
        let num ← low.p448.fiat_p448_loose_field_element.carry fplfe1
        let fplfe2 ←
          low.p448.fiat_p448_tight_field_element.add fptfe1 neg_dyy
        let den ← low.p448.fiat_p448_loose_field_element.carry fplfe2
        let (x, is_res) ←
          low.p448.fiat_p448_tight_field_element.sqrt_ratio num den
        if is_res
        then
          let i1 ← low.p448.fiat_p448_tight_field_element.is_zero x
          if i1 = 1#u64
          then
            if i = 1#u8
            then ok none
            else
              let b ← low.p448.fiat_p448_tight_field_element.is_odd x
              if b != (i = 1#u8)
              then
                let x1 ← low.p448.fiat_p448_tight_field_element.neg x
                ok (some (x1, val))
              else ok (some (x, val))
          else
            let b ← low.p448.fiat_p448_tight_field_element.is_odd x
            if b != (i = 1#u8)
            then
              let x1 ← low.p448.fiat_p448_tight_field_element.neg x
              ok (some (x1, val))
            else ok (some (x, val))
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
          (low.p448.fiat.fiat_p448_tight_field_element ×
          low.p448.fiat.fiat_p448_tight_field_element) residual)
    ⦃ res =>
      (∀ x y, res = some (x, y) →
        FeTight x ∧ FeTight y ∧
        ∃ P : UntwPoint d448F, feVal x = P.1.1 ∧ feVal y = P.1.2 ∧
          ed448Encode (ofUntwPoint P) = leNat bytes.val) ∧
      (res = none → ¬ ed448ValidEncode (leNat bytes.val)) ⦄ := by
  step as ⟨i, hi⟩
  have hi_v : i.val = if sign_byte = 128#u8 then 1 else 0 := by
    rw [hi, Nat.shiftRight_eq_div_pow]
    rcases hsb_valid with rfl | rfl <;> decide
  have hsb_v : sign_byte.val = 128 * i.val := by
    rw [hi_v]; rcases hsb_valid with rfl | rfl <;> decide
  have hle_bytes : leNat bytes.val = 2 ^ 455 * i.val + leNat (bytes.val.take 56) := by
    rw [leNat_split_57 bytes.val bytes.property, ← hsb, hsb_v]
    have : (2 ^ 448 : Nat) * 128 = 2 ^ 455 := by norm_num
    linarith [show 2 ^ 448 * (128 * i.val) = 2 ^ 455 * i.val by rw [← this]; ring]
  rcases hts : Array.to_slice_mut (Array.repeat 56#usize 0#u8) with ⟨s, back⟩
  simp only [lift, bind_ok, uncurry]
  have hslen : s.length = 56 := by
    have : s = (Array.to_slice_mut (Array.repeat 56#usize 0#u8)).1 := by rw [hts]
    rw [this]; simp [Slice.length, Array.to_slice_mut, Array.repeat]
  have hback : ∀ t : Slice U8, t.length = 56 → (back t).val = t.val := by
    intro t ht
    have : back = (Array.to_slice_mut (Array.repeat 56#usize 0#u8)).2 := by rw [hts]
    rw [this]; simp [Array.to_slice_mut, Array.from_slice_val, ht]
  step with slice_index_range_to_spec bytes 56#usize (by scalar_tac) as ⟨s1, hs1_val, hs1_len⟩
  step with copy_from_slice_spec core.marker.CopyU8 s s1 (by omega) as ⟨s2, hs2⟩
  have hyb_val : (back s2).val = bytes.val.take 56 := by
    rw [hback s2 (by rw [hs2]; exact hs1_len), hs2, hs1_val]
  step with Field.canonical_spec (back s2) as ⟨o, ho⟩
  rw [hyb_val] at ho
  by_cases hy_lt : leNat (bytes.val.take 56) < p448
  · simp only [hy_lt, ↓reduceIte] at ho
    obtain ⟨val, rfl, hval_t, hval_fe⟩ := ho
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    step with Field.loose_spec val hval_t as ⟨lval, hlval_eq, hlval_l⟩
    step with Loose.square_spec lval hlval_l as ⟨yy, hyy_t, hyy_v⟩
    step with Field.small_spec NEG_EDWARDS_D as ⟨nd, hnd_t, hnd_v⟩
    step with Field.mul_spec yy nd hyy_t hnd_t as ⟨neg_dyy, hndyy_t, hndyy_v⟩
    step with Field.ONE_spec as ⟨one, hone_t, hone_v⟩
    step with Field.sub_spec one yy hone_t hyy_t as ⟨numl, hnuml_l, hnuml_v⟩
    step with Loose.carry_spec numl hnuml_l as ⟨num, hnum_t, hnum_v⟩
    step with Field.add_spec one neg_dyy hone_t hndyy_t as ⟨denl, hdenl_l, hdenl_v⟩
    step with Loose.carry_spec denl hdenl_l as ⟨den, hden_t, hden_v⟩
    subst lval
    have hnd_eq : (NEG_EDWARDS_D.val : ZMod p448) = -d448F := by
      rw [d448F_eq]; unfold NEG_EDWARDS_D; norm_num
    have hnum_eq : feVal num = 1 - (feVal val) ^ 2 := by rw [hnum_v, hnuml_v, hone_v, hyy_v]; ring
    have hden_eq : feVal den = 1 - d448F * (feVal val) ^ 2 := by
      rw [hden_v, hdenl_v, hone_v, hndyy_v, hyy_v, hnd_v, hnd_eq]; ring
    have hden0 : feVal den ≠ 0 := by rw [hden_eq]; exact one_sub_d448F_mul_sq_ne_zero (feVal val)
    step with Field.sqrt_ratio_spec num den hnum_t hden_t hden0 as ⟨x, is_res, hx_t, his_iff, his_sq⟩
    cases his : is_res
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨fun _ _ h => by simp at h, fun _ hvalid => ?_⟩
      obtain ⟨Q, hQ_curve, hQ_enc⟩ := hvalid
      let P : UntwPoint d448F := toUntwPoint Q hQ_curve
      have hP_enc : 2 ^ 455 * (P.1.1.val % 2) + P.1.2.val = 2 ^ 455 * i.val + leNat (bytes.val.take 56) := by
        rw [← ed448Encode_ofUntwPoint, ofUntwPoint_toUntwPoint, hQ_enc, hle_bytes]
      have hlt1 : P.1.2.val < 2 ^ 455 := lt_trans P.1.2.val_lt (by unfold p448; decide)
      have hlt2 : leNat (bytes.val.take 56) < 2 ^ 455 := lt_trans hy_lt (by unfold p448; decide)
      have hPy : P.1.2.val = leNat (bytes.val.take 56) := by omega
      have hval_P : feVal val = P.1.2 := by
        rw [hval_fe, ← hPy, ZMod.natCast_zmod_val]
      have hsq : IsSquare (feVal num / feVal den) := by
        refine ⟨P.1.1, ?_⟩
        rw [hnum_eq, hden_eq, hval_P, div_eq_iff (one_sub_d448F_mul_sq_ne_zero P.1.2)]
        have hP := P.2; simp only [UntwOnCurve] at hP
        linear_combination -hP
      have := his_iff.mpr hsq
      rw [his] at this; simp at this
    · simp only [↓reduceIte]
      have hx_sq : (feVal x) ^ 2 * feVal den = feVal num := his_sq his
      have hcurve_x : UntwOnCurve d448F (feVal x, feVal val) := by
        simp only [UntwOnCurve]
        rw [hnum_eq, hden_eq] at hx_sq
        linear_combination hx_sq
      have hval_zval : (feVal val).val = leNat (bytes.val.take 56) := by
        rw [hval_fe, ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt]
      step with Field.is_zero_spec x hx_t as ⟨bx, hbx⟩
      have hfinish : ∀ (hx_not_bad : feVal x = 0 → i.val = 0),
          (do
            let b1 ← low.p448.fiat_p448_tight_field_element.is_odd x
            if b1 != (i = 1#u8) then
              let x1 ← low.p448.fiat_p448_tight_field_element.neg x
              ok (some (x1, val))
            else ok (some (x, val)))
          ⦃ res =>
            (∀ rx ry, res = some (rx, ry) →
              FeTight rx ∧ FeTight ry ∧
              ∃ P : UntwPoint d448F, feVal rx = P.1.1 ∧ feVal ry = P.1.2 ∧
                ed448Encode (ofUntwPoint P) = leNat bytes.val) ∧
            (res = none → ¬ ed448ValidEncode (leNat bytes.val)) ⦄ := by
        intro hx_not_bad
        step with Field.is_odd_spec x hx_t as ⟨b1, hb1⟩
        have hi_eq1 : decide (i = 1#u8) = decide (i.val = 1) := by
          by_cases h : i = 1#u8
          · simp [h]
          · have hne : i.val ≠ 1 := fun hv => h (UScalar.eq_of_val_eq hv)
            simp [h, hne]
        cases hflip : (b1 != decide (i = 1#u8))
        · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          refine ⟨fun rx ry h => ?_, fun h => by simp at h⟩
          obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
          refine ⟨hx_t, hval_t, ⟨(feVal x, feVal val), hcurve_x⟩, rfl, rfl, ?_⟩
          rw [ed448Encode_ofUntwPoint, hle_bytes, hval_zval]
          have hpar : (feVal x).val % 2 = i.val := by
            rw [hb1, hi_eq1] at hflip
            have hxm : (feVal x).val % 2 < 2 := Nat.mod_lt _ (by norm_num)
            have him : i.val = 0 ∨ i.val = 1 := by rw [hi_v]; split_ifs <;> omega
            rcases him with h | h <;> simp [h] at hflip <;> omega
          rw [hpar]
        · simp only [↓reduceIte]
          step with Field.neg_spec x hx_t as ⟨x1, hx1_t, hx1_v⟩
          refine ⟨fun rx ry h => ?_, fun h => by simp at h⟩
          obtain ⟨rfl, rfl⟩ := Option.some.inj h |> Prod.mk.inj
          have hcurve_x1 : UntwOnCurve d448F (feVal x1, feVal val) := by
            simp only [UntwOnCurve, hx1_v, neg_sq]; exact hcurve_x
          refine ⟨hx1_t, hval_t, ⟨(feVal x1, feVal val), hcurve_x1⟩, rfl, rfl, ?_⟩
          rw [ed448Encode_ofUntwPoint, hle_bytes, hval_zval]
          have hx_ne0 : feVal x ≠ 0 := by
            intro hx0
            have hi0 := hx_not_bad hx0
            rw [hb1, hi_eq1, hx0, hi0] at hflip
            simp at hflip
          have hpar : (feVal x1).val % 2 = i.val := by
            rw [hx1_v, neg_val_mod2_flip (feVal x) hx_ne0]
            rw [hb1, hi_eq1] at hflip
            have hxm : (feVal x).val % 2 < 2 := Nat.mod_lt _ (by norm_num)
            have him : i.val = 0 ∨ i.val = 1 := by rw [hi_v]; split_ifs <;> omega
            rcases him with h | h <;> simp [h] at hflip <;> omega
          rw [hpar]
      by_cases hbx1 : bx = 1#u64
      · simp only [hbx1, ↓reduceIte]
        have hx0 : feVal x = 0 := by
          by_contra hne
          rw [ite_eq_right hne, hbx1] at hbx; norm_num at hbx
        by_cases hi1 : i = 1#u8
        · simp only [hi1, ↓reduceIte, WP.spec_ok]
          refine ⟨fun _ _ h => by simp at h, fun _ hvalid => ?_⟩
          obtain ⟨Q, hQ_curve, hQ_enc⟩ := hvalid
          let P : UntwPoint d448F := toUntwPoint Q hQ_curve
          have hP_enc : 2 ^ 455 * (P.1.1.val % 2) + P.1.2.val = 2 ^ 455 * i.val + leNat (bytes.val.take 56) := by
            rw [← ed448Encode_ofUntwPoint, ofUntwPoint_toUntwPoint, hQ_enc, hle_bytes]
          have hlt1 : P.1.2.val < 2 ^ 455 := lt_trans P.1.2.val_lt (by unfold p448; decide)
          have hlt2 : leNat (bytes.val.take 56) < 2 ^ 455 := lt_trans hy_lt (by unfold p448; decide)
          have hi1_v : i.val = 1 := by rw [hi1]; rfl
          have hPy : P.1.2.val = leNat (bytes.val.take 56) := by omega
          have hPpar : P.1.1.val % 2 = 1 := by omega
          have hval_P : feVal val = P.1.2 := by rw [hval_fe, ← hPy, ZMod.natCast_zmod_val]
          rw [hx0, zero_pow (by norm_num), zero_mul, hnum_eq, hval_P] at hx_sq
          have hP := P.2; simp only [UntwOnCurve] at hP
          have hPxsq : P.1.1 ^ 2 * (1 - d448F * P.1.2 ^ 2) = 0 := by linear_combination hP - hx_sq
          have hPx0 : P.1.1 = 0 := by
            rcases mul_eq_zero.mp hPxsq with h0 | h0
            · exact pow_eq_zero_iff (by norm_num) |>.mp h0
            · exact absurd h0 (one_sub_d448F_mul_sq_ne_zero P.1.2)
          rw [hPx0] at hPpar; simp at hPpar
        · rw [ite_eq_right hi1]
          have hi0 : i.val = 0 := by
            have : i.val = 0 ∨ i.val = 1 := by rw [hi_v]; split_ifs <;> omega
            rcases this with h | h
            · exact h
            · exact absurd (UScalar.eq_of_val_eq h) hi1
          exact hfinish (fun _ => hi0)
      · simp only [hbx1, ↓reduceIte]
        have hx_ne : feVal x ≠ 0 := by
          intro h0
          rw [ite_eq_left h0] at hbx
          exact hbx1 (UScalar.eq_of_val_eq hbx)
        exact hfinish (fun h0 => absurd h0 hx_ne)
  · simp only [hy_lt, ↓reduceIte] at ho
    subst ho
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, bind_ok, WP.spec_ok]
    refine ⟨fun _ _ h => by simp at h, fun _ hvalid => ?_⟩
    obtain ⟨Q, hQ_curve, hQ_enc⟩ := hvalid
    let P : UntwPoint d448F := toUntwPoint Q hQ_curve
    have hP_enc : 2 ^ 455 * (P.1.1.val % 2) + P.1.2.val = 2 ^ 455 * i.val + leNat (bytes.val.take 56) := by
      rw [← ed448Encode_ofUntwPoint, ofUntwPoint_toUntwPoint, hQ_enc, hle_bytes]
    have hlt1 : P.1.2.val < 2 ^ 455 := lt_trans P.1.2.val_lt (by unfold p448; decide)
    have hlt2 : leNat (bytes.val.take 56) < 2 ^ 455 := by
      have := leNat_lt (bytes.val.take 56)
      rw [show (bytes.val.take 56).length = 56 by simp [bytes.property]] at this
      exact lt_trans this (by norm_num)
    have hPy : P.1.2.val = leNat (bytes.val.take 56) := by omega
    exact hy_lt (hPy ▸ P.1.2.val_lt)

@[step]
theorem decode_canonical_affine_spec (bytes : Array U8 57#usize) :
    decode_canonical_affine bytes ⦃ res =>
      (∀ x y, res = some (x, y) →
        FeTight x ∧ FeTight y ∧
        ∃ P : UntwPoint d448F, feVal x = P.1.1 ∧ feVal y = P.1.2 ∧
          ed448Encode (ofUntwPoint P) = leNat bytes.val) ∧
      (res = none → ¬ ed448ValidEncode (leNat bytes.val)) ⦄ := by
  unfold decode_canonical_affine
  step as ⟨sb, hsb⟩
  have hsb_eq : sb = bytes.val[56]! := by
    rw [hsb, ← getElem!_pos bytes.val 56 (by rw [bytes.property]; scalar_tac)]
  cases h0 : (sb != 0#u8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsb0 : sb = 0#u8 := by
      by_contra hne
      have : (sb != 0#u8) = true := bne_iff_ne.mpr hne
      rw [h0] at this; simp at this
    exact decode_canonical_affine_body_spec bytes sb hsb_eq (Or.inl hsb0)
  · simp only [↓reduceIte]
    cases h128 : (sb != 128#u8)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsb128 : sb = 128#u8 := by
        by_contra hne
        have : (sb != 128#u8) = true := bne_iff_ne.mpr hne
        rw [h128] at this; simp at this
      exact decode_canonical_affine_body_spec bytes sb hsb_eq (Or.inr hsb128)
    · simp only [↓reduceIte, WP.spec_ok]
      refine ⟨fun _ _ h => by simp at h, fun _ hvalid => ?_⟩
      obtain ⟨Q, hQ_curve, hQ_enc⟩ := hvalid
      let P : UntwPoint d448F := toUntwPoint Q hQ_curve
      have hP_enc : 2 ^ 455 * (P.1.1.val % 2) + P.1.2.val =
          leNat (bytes.val.take 56) + 2 ^ 448 * sb.val := by
        rw [← ed448Encode_ofUntwPoint, ofUntwPoint_toUntwPoint, hQ_enc,
            leNat_split_57 bytes.val bytes.property, ← hsb_eq]
      have hlt1 : P.1.2.val < 2 ^ 448 := lt_trans P.1.2.val_lt (by unfold p448; decide)
      have hlt2 : leNat (bytes.val.take 56) < 2 ^ 448 := by
        simpa [show (bytes.val.take 56).length = 56 by simp [bytes.property]] using
          leNat_lt (bytes.val.take 56)
      have hpow : (2 ^ 455 : Nat) = 2 ^ 448 * 128 := by norm_num
      rw [hpow] at hP_enc
      have hsb_m : sb.val = 128 * (P.1.1.val % 2) := by omega
      have hpar : P.1.1.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h0v : (0#u8).val = 0 := rfl
      have h128v : (128#u8).val = 128 := rfl
      interval_cases (P.1.1.val % 2)
      · have : sb = 0#u8 := UScalar.eq_of_val_eq (by omega)
        simp [this] at h0
      · have : sb = 128#u8 := UScalar.eq_of_val_eq (by omega)
        simp [this] at h128

@[step]
theorem ed448_decode_public_key_spec (bytes : Array U8 57#usize) :
    ed448_decode_public_key bytes ⦃ res =>
      (∀ tw, res = some tw →
        ∃ P : UntwPoint d448F, TwRepr tw P ∧ ed448Encode (ofUntwPoint P) = leNat bytes.val ∧ 4 • P ≠ 0) ∧
      (res = none →
        ¬ ed448ValidEncode (leNat bytes.val) ∨
        ∃ P : UntwPoint d448F, ed448Encode (ofUntwPoint P) = leNat bytes.val ∧ 4 • P = 0) ⦄ := by
  unfold ed448_decode_public_key
  step with decode_canonical_affine_spec bytes as ⟨o, hsome, hnone⟩
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, bind_ok, WP.spec_ok]
    exact ⟨fun _ h => by simp at h, fun _ => Or.inl (hnone rfl)⟩
  | some p =>
    rcases p with ⟨x, y⟩
    obtain ⟨hx_t, hy_t, P, hxv, hyv, hP_enc⟩ := hsome x y rfl
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    step with affine_untwisted_to_twisted_spec x y P hx_t hy_t hxv hyv as ⟨tw, htw⟩
    step with Field.is_zero_spec tw.x htw.1 as ⟨bz, hbz⟩
    have htx0_iff : feVal tw.x = 0 ↔ 4 • P = 0 := by
      have hdiv := htw.2.2.2.2.2.1
      have hz0 := htw.2.2.2.2.1
      have hpsi1 : feVal tw.x = 0 ↔ (psi448 P).1 = 0 := by
        rw [← hdiv, div_eq_zero_iff]; simp [hz0]
      rw [hpsi1, four_smul_eq_zero_iff]
      simp only [psi448, div_eq_zero_iff, untw_ysq_sub_xsq_ne_zero P, or_false]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h1 | h2
        · rcases mul_eq_zero.mp h1 with h20 | hx0
          · exact absurd h20 two_ne_zero_448
          · exact Or.inl hx0
        · exact Or.inr h2
      · rintro (h | h) <;> simp [h]
    by_cases hbz1 : bz = 1#u64
    · simp only [hbz1, ↓reduceIte, WP.spec_ok]
      have hx0 : feVal tw.x = 0 := by
        by_contra hne
        rw [ite_eq_right hne, hbz1] at hbz; norm_num at hbz
      exact ⟨fun _ h => by simp at h, fun _ => Or.inr ⟨P, hP_enc, htx0_iff.mp hx0⟩⟩
    · simp only [hbz1, ↓reduceIte, WP.spec_ok]
      have h4ne : 4 • P ≠ 0 := by
        intro h4
        have hx0 := htx0_iff.mpr h4
        rw [ite_eq_left hx0] at hbz
        exact hbz1 (UScalar.eq_of_val_eq hbz)
      exact ⟨fun tw' h => by obtain rfl := Option.some.inj h; exact ⟨P, htw, hP_enc, h4ne⟩,
             fun h => by simp at h⟩

/-! ## Section 4: Base-point comb multiplication and half-GCD verification -/

@[step]
theorem select_affine_niels_spec (table : Array AffineNielsPoint 16#usize)
    (idx : Usize) (negate : U8)
    (hidx : idx.val < 16) (hneg : negate.val ≤ 1)
    (P : UntwPoint d448F) (hP : AffNielsRepr table.val[idx.val]! P) :
    select_affine_niels table idx negate ⦃ np =>
      AffNielsRepr np (if negate.val = 1 then -P else P) ⦄ := by
  unfold select_affine_niels low.ct.opaque U64.Insts.RindLowCtOpaque U8.Insts.RindLowCtOpaque
    U64.Insts.RindLowCtOpaque.opaque U8.Insts.RindLowCtOpaque.opaque
  simp only [lift, bind_ok]
  set tgt := table.val[idx.val]!
  set idx64 : U64 := UScalar.cast .U64 idx
  have hidx64 : idx64.val = idx.val := by
    simp only [idx64, UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by change idx.val < 2 ^ 64; omega)
  have hloop :
      select_affine_niels_loop table
        low.p448.fiat_p448_tight_field_element.ZERO
        low.p448.fiat_p448_tight_field_element.ZERO
        low.p448.fiat_p448_tight_field_element.ZERO idx64 0#usize ⦃ res =>
        res.1 = tgt.y_plus_x ∧ res.2.1 = tgt.y_minus_x ∧ res.2.2 = tgt.td ⦄ := by
    unfold select_affine_niels_loop
    apply loop.spec_decr_nat
      (measure := fun (_, _, _, i) => 16 - i.val)
      (inv := fun (ypx, ymx, td, i) =>
        i.val ≤ 16 ∧
        (idx.val < i.val → ypx = tgt.y_plus_x ∧ ymx = tgt.y_minus_x ∧ td = tgt.td))
    rotate_left 1
    · exact ⟨by scalar_tac, fun h => by scalar_tac⟩
    · rintro ⟨ypx, ymx, td, i⟩ ⟨hi_le, hacc⟩
      dsimp only at hi_le hacc ⊢
      unfold select_affine_niels_loop.body
      by_cases hlt : i < 16#usize
      · simp only [hlt, ↓reduceIte, lift, bind_ok]
        have hiv : i.val < 16 := by scalar_tac
        have hi64 : (UScalar.cast .U64 i).val = i.val := by
          simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
          exact Nat.mod_eq_of_lt (by change i.val < 2 ^ 64; omega)
        have hxor_zero : (idx64 ^^^ UScalar.cast .U64 i).val = 0 ↔ i.val = idx.val := by
          have hb : (idx64 ^^^ UScalar.cast .U64 i).bv = 0#64 ↔ idx64.bv = (UScalar.cast .U64 i).bv :=
            BitVec.xor_eq_zero_iff
          rw [show (idx64 ^^^ UScalar.cast .U64 i).val = 0 ↔ (idx64 ^^^ UScalar.cast .U64 i).bv = 0#64 from by
                constructor
                · intro h; exact BitVec.eq_of_toNat_eq h
                · intro h; exact congrArg BitVec.toNat h,
              hb, show idx64.bv = (UScalar.cast .U64 i).bv ↔ idx64.val = (UScalar.cast .U64 i).val from by
                constructor
                · intro h; exact congrArg BitVec.toNat h
                · intro h; exact BitVec.eq_of_toNat_eq h,
              hidx64, hi64, eq_comm]
        step with ct_is_zero_spec (idx64 ^^^ UScalar.cast .U64 i) as ⟨iz, hiz⟩
        have heq8_v : (UScalar.cast .U8 iz).val = if i.val = idx.val then 1 else 0 := by
          have : (UScalar.cast .U8 iz).val = iz.val % 256 := by
            simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
          rw [this, hiz]
          by_cases h : i.val = idx.val
          · rw [ite_eq_left (hxor_zero.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun h0 => h (hxor_zero.mp h0)), ite_eq_right h]
        have heq8_le : (UScalar.cast .U8 iz).val ≤ 1 := by rw [heq8_v]; split_ifs <;> omega
        step as ⟨anp, hanp⟩
        step with Field.select_spec ypx anp.y_plus_x (UScalar.cast .U8 iz) heq8_le as ⟨ypx1, hypx1⟩
        step with Field.select_spec ymx anp.y_minus_x (UScalar.cast .U8 iz) heq8_le as ⟨ymx1, hymx1⟩
        step with Field.select_spec td anp.td (UScalar.cast .U8 iz) heq8_le as ⟨td1, htd1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro hidx_lt
        by_cases hmatch : i.val = idx.val
        · have heq1 : (UScalar.cast .U8 iz).val = 1 := by rw [heq8_v, ite_eq_left hmatch]
          have hanp_tgt : anp = tgt := by
            rw [hanp, ← getElem!_pos table.val i.val (by rw [table.property]; scalar_tac), hmatch]
          simp only [heq1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hanp_tgt] at hypx1 hymx1 htd1
          exact ⟨hypx1, hymx1, htd1⟩
        · have heq0 : (UScalar.cast .U8 iz).val = 0 := by rw [heq8_v, ite_eq_right hmatch]
          simp only [heq0, ↓reduceIte] at hypx1 hymx1 htd1
          obtain ⟨h1, h2, h3⟩ := hacc (by omega)
          exact ⟨hypx1.trans h1, hymx1.trans h2, htd1.trans h3⟩
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hi16 : i.val = 16 := by scalar_tac
        obtain ⟨h1, h2, h3⟩ := hacc (by omega)
        simp [h1, h2, h3]
  step with hloop as ⟨ypx, ymx, td, hypx_e, hymx_e, htd_e⟩
  subst hypx_e hymx_e htd_e
  obtain ⟨ht_yp, ht_ym, ht_td, hv_yp, hv_ym, hv_td⟩ := hP
  step with Field.select_spec tgt.y_plus_x tgt.y_minus_x negate hneg as ⟨s_yp, hs_yp⟩
  step with Field.select_spec tgt.y_minus_x tgt.y_plus_x negate hneg as ⟨s_ym, hs_ym⟩
  step with Field.neg_spec tgt.td ht_td as ⟨neg_td, hntd_t, hntd_v⟩
  step with Field.select_spec tgt.td neg_td negate hneg as ⟨s_td, hs_td⟩
  by_cases h1 : negate.val = 1
  · have hne0 : negate.val ≠ 0 := by omega
    simp only [hne0, ↓reduceIte] at hs_yp hs_ym hs_td
    simp only [h1, ↓reduceIte]
    subst hs_yp hs_ym hs_td
    refine ⟨ht_ym, ht_yp, hntd_t, ?_, ?_, ?_⟩
    · rw [hv_ym, psi448_neg]; ring
    · rw [hv_yp, psi448_neg]; ring
    · rw [hntd_v, hv_td, psi448_neg]; ring
  · have h0 : negate.val = 0 := by omega
    simp only [h0, ↓reduceIte] at hs_yp hs_ym hs_td
    simp only [h1, ↓reduceIte]
    subst hs_yp hs_ym hs_td
    exact ⟨ht_yp, ht_ym, ht_td, hv_yp, hv_ym, hv_td⟩

/-! ### Base-point comb multiplication (`basepoint_mul_twisted`, `ed448_base_mul_*`) -/

/-- Column sum of signed comb terms for column `col < 10`, first `k ≤ 9` combs. -/
private def combColPrefix (idxs negs : Array U8 90#usize) (col k : Nat) : Int :=
  (List.range k).foldl (fun acc c =>
    let slot := col * 9 + c
    let mag := combEntryCoeff c (idxs.val[slot]!.val)
    acc + if negs.val[slot]!.val = 1 then -mag else mag) 0

private theorem combColPrefix_succ (idxs negs : Array U8 90#usize) (col k : Nat) :
    combColPrefix idxs negs col (k + 1) =
      combColPrefix idxs negs col k +
        let slot := col * 9 + k
        let mag := combEntryCoeff k (idxs.val[slot]!.val)
        if negs.val[slot]!.val = 1 then -mag else mag := by
  unfold combColPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Horner evaluation of columns `9` down to `rem` of the signed comb. -/
private def combHorner (idxs negs : Array U8 90#usize) : Nat → Int
  | col =>
    if h : 10 ≤ col then 0
    else 2 * combHorner idxs negs (col + 1) + combColPrefix idxs negs col 9
termination_by col => 10 - col

private theorem combHorner_ge (idxs negs : Array U8 90#usize) (col : Nat) (h : 10 ≤ col) :
    combHorner idxs negs col = 0 := by
  rw [combHorner]; simp [h]

private theorem combHorner_lt (idxs negs : Array U8 90#usize) (col : Nat) (h : col < 10) :
    combHorner idxs negs col = 2 * combHorner idxs negs (col + 1) + combColPrefix idxs negs col 9 := by
  conv_lhs => rw [combHorner]
  simp [show ¬(10 ≤ col) by omega]

private theorem combHorner_eq_combSum (idxs negs : Array U8 90#usize) :
    combHorner idxs negs 0 = combSum idxs negs := by
  have hgen : ∀ k ≤ 10,
      (2 : Int) ^ k * combHorner idxs negs k +
        (List.range k).foldl (fun acc col => acc + (2 : Int) ^ col * combColPrefix idxs negs col 9) 0 =
        (List.range 10).foldl (fun acc col => acc + (2 : Int) ^ col * combColPrefix idxs negs col 9) 0 := by
    intro k hk
    have hd : ∀ d ≤ 10,
        (2 : Int) ^ (10 - d) * combHorner idxs negs (10 - d) +
          (List.range (10 - d)).foldl (fun acc col => acc + (2 : Int) ^ col * combColPrefix idxs negs col 9) 0 =
          (List.range 10).foldl (fun acc col => acc + (2 : Int) ^ col * combColPrefix idxs negs col 9) 0 := by
      intro d hd
      induction d with
      | zero => simp [combHorner_ge idxs negs 10 (le_refl _)]
      | succ m ih =>
        have hstep := ih (by omega)
        set c := 10 - (m + 1)
        have hc1 : c + 1 = 10 - m := by omega
        have hc_lt : c < 10 := by omega
        rw [← hc1, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hstep
        rw [combHorner_lt idxs negs c hc_lt, mul_add, ← mul_assoc, ← pow_succ]
        linarith
    simpa [Nat.sub_sub_self hk] using hd (10 - k) (by omega)
  have h0 := hgen 0 (by omega)
  simp only [pow_zero, one_mul, List.range_zero, List.foldl_nil, add_zero] at h0
  rw [h0]; rfl

private theorem zsmul_mod_n448_B448 (a b : Int) (h : a ≡ b [ZMOD (n448 : Int)]) :
    a • B448 = b • B448 := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h.symm
  have hab : a = b + q * (n448 : Int) := by linarith
  rw [hab, add_zsmul, mul_zsmul, natCast_zsmul, n448_smul_B448, zsmul_zero, add_zero]

@[step]
theorem basepoint_mul_twisted_spec
    (s_div_4 : Array U8 56#usize) (hs : leNat s_div_4.val < n448) :
    basepoint_mul_twisted s_div_4 ⦃ out =>
      UntwProjRepr out.1 out.2.1 out.2.2 ((4 * leNat s_div_4.val) • B448) ⦄ := by
  unfold basepoint_mul_twisted
  step with recode_signed_comb_spec s_div_4 hs as ⟨idxs, negs, hgood, hcomb_mod⟩
  have hinner : ∀ (col : Usize) (acc0 : ExtensiblePoint) (Q0 : UntwPoint d448F),
      col.val < 10 → ExtRepr acc0 Q0 →
      basepoint_mul_twisted_loop0_loop0 idxs negs acc0 col 0#usize ⦃ acc =>
        ExtRepr acc (Q0 + combColPrefix idxs negs col.val 9 • B448) ⦄ := by
    intro col acc0 Q0 hcol hacc0
    unfold basepoint_mul_twisted_loop0_loop0
    apply loop.spec_decr_nat
      (measure := fun (_, c) => 9 - c.val)
      (inv := fun (acc, c) =>
        c.val ≤ 9 ∧ ExtRepr acc (Q0 + combColPrefix idxs negs col.val c.val • B448))
    rotate_left 1
    · exact ⟨by scalar_tac, by simpa [combColPrefix] using hacc0⟩
    · rintro ⟨acc, c⟩ ⟨hc, hacc⟩
      dsimp only at hc hacc ⊢
      unfold basepoint_mul_twisted_loop0_loop0.body
      by_cases hlt : c < 9#usize
      · simp only [hlt, ↓reduceIte]
        have hcv : c.val < 9 := by scalar_tac
        step as ⟨i, hi⟩
        step as ⟨slot, hslot⟩
        have hslot_lt : slot.val < 90 := by omega
        have hslot_eq : slot.val = col.val * 9 + c.val := by omega
        step with BASEPOINT_COMB_TABLE_spec as ⟨ctbl, hctbl⟩
        step as ⟨a1, ha1⟩
        step as ⟨i1, hi1⟩
        simp only [lift, bind_ok]
        step as ⟨i3, hi3⟩
        have ha1_eq : a1 = ctbl.val[c.val]! := by
          rw [ha1, ← getElem!_pos ctbl.val c.val (by rw [ctbl.property]; scalar_tac)]
        have hi1_eq : i1 = idxs.val[slot.val]! := by
          rw [hi1, ← getElem!_pos idxs.val slot.val (by rw [idxs.property]; scalar_tac)]
        have hi3_eq : i3 = negs.val[slot.val]! := by
          rw [hi3, ← getElem!_pos negs.val slot.val (by rw [negs.property]; scalar_tac)]
        have hg := hgood slot.val hslot_lt
        have hi2_v : (core.convert.num.FromUsizeU8.from i1).val = idxs.val[slot.val]!.val := by
          simp only [core.convert.num.FromUsizeU8.from, UScalar.val, BitVec.toNat_setWidth, hi1_eq]
          have hb := idxs.val[slot.val]!.bv.isLt
          have hsz : 256 ≤ 2 ^ UScalarTy.Usize.numBits := by
            rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
          exact Nat.mod_eq_of_lt (by omega)
        have hpt_repr : AffNielsRepr a1.val[(core.convert.num.FromUsizeU8.from i1).val]!
            (combEntryCoeff c.val (idxs.val[slot.val]!.val) • B448) := by
          rw [ha1_eq, hi2_v]; exact hctbl c.val hcv _ hg.1
        step with select_affine_niels_spec a1 (core.convert.num.FromUsizeU8.from i1)
          i3 (by rw [hi2_v]; exact hg.1) (by rw [hi3_eq]; exact hg.2)
          (combEntryCoeff c.val (idxs.val[slot.val]!.val) • B448) hpt_repr as ⟨pt, hpt⟩
        step with ExtensiblePoint.add_affine_niels_assign_spec acc pt _ _ hacc hpt as ⟨acc1, hacc1⟩
        step as ⟨c1, hc1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hc1, combColPrefix_succ]
        dsimp only
        have hterm : (if i3.val = 1 then
            -(combEntryCoeff c.val (idxs.val[slot.val]!.val) • B448)
            else combEntryCoeff c.val (idxs.val[slot.val]!.val) • B448) =
            (if negs.val[col.val * 9 + c.val]!.val = 1 then
              -combEntryCoeff c.val (idxs.val[col.val * 9 + c.val]!.val)
             else combEntryCoeff c.val (idxs.val[col.val * 9 + c.val]!.val)) • B448 := by
          rw [hi3_eq, hslot_eq]; split_ifs <;> simp
        rw [hterm] at hacc1
        simpa [add_zsmul, add_assoc] using hacc1
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hc9 : c.val = 9 := by scalar_tac
        rwa [hc9] at hacc
  step with extRepr_IDENTITY as ⟨acc0, hacc0⟩
  have houter :
      basepoint_mul_twisted_loop0 idxs negs acc0 10#usize ⦃ acc =>
        ExtRepr acc (combSum idxs negs • B448) ⦄ := by
    unfold basepoint_mul_twisted_loop0
    apply loop.spec_decr_nat
      (measure := fun (_, col) => col.val)
      (inv := fun (acc, col) =>
        col.val ≤ 10 ∧ ExtRepr acc (combHorner idxs negs col.val • B448))
    rotate_left 1
    · exact ⟨by scalar_tac, by simpa [combHorner_ge idxs negs 10 (le_refl _)] using hacc0⟩
    · rintro ⟨acc, col⟩ ⟨hcol, hacc⟩
      dsimp only at hcol hacc ⊢
      unfold basepoint_mul_twisted_loop0.body
      by_cases hgt : col > 0#usize
      · simp only [hgt, ↓reduceIte]
        have hpos : 0 < col.val := by scalar_tac
        step as ⟨col1, hcol1⟩
        have hcol1_lt : col1.val < 10 := by omega
        have hdbl :
            (if col1 < 9#usize then ExtensiblePoint.double_assign acc else ok acc)
            ⦃ acc1 => ExtRepr acc1 ((2 * combHorner idxs negs col.val) • B448) ⦄ := by
          by_cases h9 : col1 < 9#usize
          · simp only [h9, ↓reduceIte]
            step with ExtensiblePoint.double_assign_spec acc _ hacc as ⟨acc1, hacc1⟩
            simpa [two_mul, add_zsmul] using hacc1
          · simp only [h9, ↓reduceIte, WP.spec_ok]
            have hcol10 : col.val = 10 := by scalar_tac
            rw [hcol10] at hacc ⊢
            simpa [combHorner_ge idxs negs 10 (le_refl _)] using hacc
        step with hdbl as ⟨acc1, hacc1⟩
        step with hinner col1 acc1 _ hcol1_lt hacc1 as ⟨acc2, hacc2⟩
        refine ⟨by omega, ?_, by omega⟩
        have hhor : combHorner idxs negs col1.val =
            2 * combHorner idxs negs col.val + combColPrefix idxs negs col1.val 9 := by
          have hstep_c : col.val = col1.val + 1 := by omega
          rw [hstep_c]
          exact combHorner_lt idxs negs col1.val hcol1_lt
        rw [hhor, add_zsmul]
        exact hacc2
      · simp only [hgt, ↓reduceIte, WP.spec_ok]
        have h0 : col.val = 0 := by scalar_tac
        rw [h0, combHorner_eq_combSum] at hacc
        exact hacc
  step with houter as ⟨acc, hacc⟩
  have hacc_s : ExtRepr acc ((leNat s_div_4.val : Int) • B448) := by
    rwa [zsmul_mod_n448_B448 _ _ hcomb_mod] at hacc
  rw [natCast_zsmul] at hacc_s
  step with twisted_to_untwisted_spec acc.x acc.y acc.z (leNat s_div_4.val • B448)
    hacc_s.1 hacc_s.2.1 hacc_s.2.2.1 hacc_s.2.2.2.2.2.1 hacc_s.2.2.2.2.2.2.1 hacc_s.2.2.2.2.2.2.2.1
    as ⟨out, hout⟩
  rwa [← mul_nsmul, mul_comm] at hout

private theorem smul_mod_n448_B448 (a b : Nat) (h : a % n448 = b % n448) :
    a • B448 = b • B448 := by
  have ha : (a : Int) ≡ (b : Int) [ZMOD (n448 : Int)] := by
    rw [Int.ModEq]; exact_mod_cast h
  have := zsmul_mod_n448_B448 a b ha
  simpa only [natCast_zsmul] using this

@[step]
theorem ed448_base_mul_compress_spec
    (out : Array U8 57#usize) (scalar : Array U8 56#usize) (hs : leNat scalar.val < n448) :
    ed448_base_mul_compress out scalar ⦃ res =>
      leNat res.val = ed448Encode (ed448Pow ed448B (leNat scalar.val)) ∧
      res.val = leBytesOf448 57 (ed448Encode (ed448Pow ed448B (leNat scalar.val))) ⦄ := by
  unfold ed448_base_mul_compress
  step with scalar_div_by_4_spec scalar hs as ⟨s_div_4, hdiv_mod, hdiv_lt⟩
  step with basepoint_mul_twisted_spec s_div_4 hdiv_lt as ⟨x, y, z, hxyz⟩
  have hpt : (4 * leNat s_div_4.val) • B448 = leNat scalar.val • B448 :=
    smul_mod_n448_B448 _ _ (hdiv_mod.trans (Nat.mod_eq_of_lt hs).symm)
  rw [hpt] at hxyz
  step with compress_untwisted_spec x y z (leNat scalar.val • B448) hxyz as ⟨res, hres_le, hres_bytes⟩
  have hpow : ofUntwPoint (leNat scalar.val • B448) = ed448Pow ed448B (leNat scalar.val) := by
    rw [← ofUntwPoint_B448, ed448Pow_ofUntwPoint]
  rw [hpow] at hres_le hres_bytes
  exact ⟨hres_le, hres_bytes⟩

@[step]
theorem ed448_base_mul_keypair_spec
    (scalar : Array U8 56#usize) (hs : leNat scalar.val < n448) :
    ed448_base_mul_keypair scalar ⦃ res =>
      leNat res.1.val = ed448Encode (ed448Pow ed448B (leNat scalar.val)) ∧
      res.1.val = leBytesOf448 57 (ed448Encode (ed448Pow ed448B (leNat scalar.val))) ∧
      TwRepr res.2 (leNat scalar.val • B448) ⦄ := by
  unfold ed448_base_mul_keypair
  step with scalar_div_by_4_spec scalar hs as ⟨s_div_4, hdiv_mod, hdiv_lt⟩
  step with basepoint_mul_twisted_spec s_div_4 hdiv_lt as ⟨x, y, z, hxyz⟩
  have hpt : (4 * leNat s_div_4.val) • B448 = leNat scalar.val • B448 :=
    smul_mod_n448_B448 _ _ (hdiv_mod.trans (Nat.mod_eq_of_lt hs).symm)
  rw [hpt] at hxyz
  step with compress_untwisted_with_twisted_spec x y z (leNat scalar.val • B448) hxyz
    as ⟨res, hpub_le, hpub_bytes, htw⟩
  have hpow : ofUntwPoint (leNat scalar.val • B448) = ed448Pow ed448B (leNat scalar.val) := by
    rw [← ofUntwPoint_B448, ed448Pow_ofUntwPoint]
  rw [hpow] at hpub_le hpub_bytes
  exact ⟨hpub_le, hpub_bytes, htw⟩

/-! ### Half-GCD 4-base Straus Ed448 verification (`ed448_verify_vartime`) -/

private theorem i8_odd_pos_index (d : I8) (hpos : d.val > 0) (hodd : d.val % 2 ≠ 0) (hlt : d.val < 2 ^ k)
    (hk : k ≤ 7) :
    (d >>> 1#i32) ⦃ r =>
      let idx := IScalar.hcast .Usize r
      idx.val < 2 ^ (k - 1) ∧ (2 * idx.val + 1 : Int) = d.val ⦄ := by
  have hd_lt : d.val < 128 := lt_of_lt_of_le hlt (by have : (2 : Int) ^ k ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) hk; linarith)
  step as ⟨r, hr⟩
  have hr_v : r.val = d.val / 2 := by
    rw [hr, Int.shiftRight_eq_div_pow]; norm_num
  have hr_nonneg : 0 ≤ r.val := by omega
  have hidx : (IScalar.hcast .Usize r).val = r.val.toNat := by
    rw [IScalar.hcast_val_eq]
    have hsz : 2 ^ 32 ≤ (2 : Int) ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    have hmod : r.val % (2 : Int) ^ UScalarTy.Usize.numBits = r.val :=
      Int.emod_eq_of_lt hr_nonneg (by omega)
    rw [hmod]
  have h2k : (2 : Int) ^ k = 2 * (2 : Int) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => rw [pow_succ', Nat.add_sub_cancel]
  have hcast : ((2 ^ (k - 1) : Nat) : Int) = (2 : Int) ^ (k - 1) := by push_cast; rfl
  rw [hidx]; constructor <;> omega

private theorem i8_odd_neg_index (d : I8) (hneg : d.val < 0) (hodd : d.val % 2 ≠ 0) (hgt : -(2 ^ k : Int) < d.val)
    (hk : k ≤ 7) :
    (do
      let i ← -. d
      i >>> 1#i32) ⦃ r =>
      let idx := IScalar.hcast .Usize r
      idx.val < 2 ^ (k - 1) ∧ -((2 * idx.val + 1 : Int)) = d.val ⦄ := by
  have hd_gt : -128 < d.val := lt_of_le_of_lt (by have : (2 : Int) ^ k ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) hk; linarith) hgt
  step as ⟨nd, hnd⟩
  step as ⟨r, hr⟩
  have hr_v : r.val = (-d.val) / 2 := by
    rw [hr, hnd, Int.shiftRight_eq_div_pow]; norm_num
  have hr_nonneg : 0 ≤ r.val := by omega
  have hidx : (IScalar.hcast .Usize r).val = r.val.toNat := by
    rw [IScalar.hcast_val_eq]
    have hsz : 2 ^ 32 ≤ (2 : Int) ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
    have hmod : r.val % (2 : Int) ^ UScalarTy.Usize.numBits = r.val :=
      Int.emod_eq_of_lt hr_nonneg (by omega)
    rw [hmod]
  have h2k : (2 : Int) ^ k = 2 * (2 : Int) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => rw [pow_succ', Nat.add_sub_cancel]
  have hcast : ((2 ^ (k - 1) : Nat) : Int) = (2 : Int) ^ (k - 1) := by push_cast; rfl
  rw [hidx]; constructor <;> omega

private theorem nafPrefix_succ (naf : Array I8 224#usize) (k : Nat) :
    nafPrefix naf (k + 1) = nafPrefix naf k + (2 : Int) ^ k * (naf.val[k]!.val : Int) := by
  unfold nafPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; ring

/-- Horner evaluation of NAF digits from `top` down to `rem` (inclusive of `rem..top`). -/
private def nafHorner (naf : Array I8 224#usize) (top : Nat) : Nat → Int
  | k =>
    if h : top < k then 0
    else 2 * nafHorner naf top (k + 1) + (naf.val[k]!.val : Int)
termination_by k => top + 1 - k

private theorem nafHorner_gt (naf : Array I8 224#usize) (top k : Nat) (h : top < k) :
    nafHorner naf top k = 0 := by
  rw [nafHorner]; simp [h]

private theorem nafHorner_le (naf : Array I8 224#usize) (top k : Nat) (h : k ≤ top) :
    nafHorner naf top k = 2 * nafHorner naf top (k + 1) + (naf.val[k]!.val : Int) := by
  conv_lhs => rw [nafHorner]
  simp [show ¬(top < k) by omega]

private theorem nafHorner_zero_eq_nafPrefix (naf : Array I8 224#usize) (top : Nat) :
    nafHorner naf top 0 = nafPrefix naf (top + 1) := by
  have hgen : ∀ k ≤ top + 1,
      (2 : Int) ^ k * nafHorner naf top k + nafPrefix naf k = nafPrefix naf (top + 1) := by
    intro k hk
    have hd : ∀ d ≤ top + 1,
        (2 : Int) ^ (top + 1 - d) * nafHorner naf top (top + 1 - d) +
          nafPrefix naf (top + 1 - d) = nafPrefix naf (top + 1) := by
      intro d hd
      induction d with
      | zero =>
        simp [nafHorner_gt naf top (top + 1) (by omega)]
      | succ m ih =>
        have hstep := ih (by omega)
        set c := top + 1 - (m + 1)
        have hc1 : c + 1 = top + 1 - m := by omega
        have hcle : c ≤ top := by omega
        rw [← hc1, nafPrefix_succ] at hstep
        rw [nafHorner_le naf top c hcle, mul_add, ← mul_assoc, ← pow_succ]
        linarith
    simpa [Nat.sub_sub_self hk] using hd (top + 1 - k) (by omega)
  have h0 := hgen 0 (by omega)
  simpa [nafPrefix] using h0

private theorem nafPrefix_eq_nafSum_of_zero_above (naf : Array I8 224#usize) (top : Nat) (htop : top < 224)
    (hz : ∀ j, top < j → j < 224 → naf.val[j]!.val = 0) :
    nafPrefix naf (top + 1) = nafSum naf := by
  have hgen : ∀ k ≤ 224, top + 1 ≤ k → nafPrefix naf k = nafPrefix naf (top + 1) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : top + 1 ≤ m
      · rw [nafPrefix_succ, ih (by omega) hm, hz m (by omega) (by omega)]; ring
      · have : m = top := by omega
        subst this; rfl
  exact (hgen 224 (le_refl _) (by omega)).symm

private theorem ed448_verify_table_loop0_spec
    (a2 : TwistedPoint) (P : UntwPoint d448F) (ha2 : TwRepr a2 (2 • P))
    (table_a : Array ProjectiveNielsPoint 8#usize) (h0 : ProjNielsRepr table_a.val[0]! P) :
    ed448_verify_vartime_loop0_loop0 { start := 1#usize, «end» := 8#usize } a2 table_a ⦃ tbl =>
      ∀ i < 8, ProjNielsRepr tbl.val[i]! ((2 * i + 1) • P) ⦄ := by
  unfold ed448_verify_vartime_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (it, _) => 8 - it.start.val)
    (inv := fun (it, tbl) =>
      1 ≤ it.start.val ∧ it.start.val ≤ 8 ∧ it.end = 8#usize ∧
      ∀ k < it.start.val, ProjNielsRepr tbl.val[k]! ((2 * k + 1) • P))
  rotate_left 1
  · refine ⟨by scalar_tac, by scalar_tac, rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by scalar_tac
    subst hk0; simpa using h0
  · rintro ⟨it, tbl⟩ ⟨hge1, hst, hit_end, hinv⟩
    dsimp only at hge1 hst hit_end hinv ⊢
    unfold ed448_verify_vartime_loop0_loop0.body
    step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
    rw [hit_end] at hit1_end hstep
    by_cases hlt : it.start.val < (8#usize).val
    · simp only [hlt, ↓reduceIte] at hstep
      obtain ⟨rfl, hst1⟩ := hstep
      set i := it.start
      have hiv : i.val < 8 := by scalar_tac
      step with TwistedPoint.to_extensible_spec a2 (2 • P) ha2 as ⟨cur, hcur⟩
      step as ⟨i1, hi1⟩
      step as ⟨pnp, hpnp⟩
      have hpnp_r : ProjNielsRepr pnp ((2 * (i.val - 1) + 1) • P) := by
        rw [hpnp, ← getElem!_pos tbl.val i1.val (by rw [tbl.property]; omega), hi1]
        exact hinv (i.val - 1) (by omega)
      step with ExtensiblePoint.add_projective_niels_assign_spec cur pnp _ _ hcur hpnp_r as ⟨cur1, hcur1⟩
      step with ExtensiblePoint.to_twisted_spec cur1 _ hcur1 as ⟨tp, htp⟩
      step with TwistedPoint.to_projective_niels_spec tp _ htp as ⟨pnp1, hpnp1⟩
      step as ⟨tbl1, htbl1⟩
      refine ⟨by omega, by omega, hit1_end, ?_, by omega⟩
      intro k hk
      rw [htbl1, Std.Array.set_val_eq, getElem!_pos _ k (by simp [tbl.property]; omega)]
      by_cases hki : k = i.val
      · subst hki; rw [List.getElem_set_self]
        have hsum : 2 • P + (2 * (i.val - 1) + 1) • P = (2 * i.val + 1) • P := by
          rw [← add_nsmul]; congr 1; omega
        rwa [hsum] at hpnp1
      · rw [List.getElem_set_ne (Ne.symm hki), ← getElem!_pos tbl.val k (by rw [tbl.property]; scalar_tac)]
        exact hinv k (by omega)
    · simp only [hlt, ↓reduceIte] at hstep
      subst hstep; simp only [WP.spec_ok]
      have h8 : it.start.val = 8 := by scalar_tac
      rwa [h8] at hinv

private theorem ed448_verify_table_loop1_spec
    (r2 : TwistedPoint) (P : UntwPoint d448F) (hr2 : TwRepr r2 (2 • P))
    (table_r : Array ProjectiveNielsPoint 8#usize) (h0 : ProjNielsRepr table_r.val[0]! P) :
    ed448_verify_vartime_loop0_loop1 { start := 1#usize, «end» := 8#usize } r2 table_r ⦃ tbl =>
      ∀ i < 8, ProjNielsRepr tbl.val[i]! ((2 * i + 1) • P) ⦄ := by
  unfold ed448_verify_vartime_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun (it, _) => 8 - it.start.val)
    (inv := fun (it, tbl) =>
      1 ≤ it.start.val ∧ it.start.val ≤ 8 ∧ it.end = 8#usize ∧
      ∀ k < it.start.val, ProjNielsRepr tbl.val[k]! ((2 * k + 1) • P))
  rotate_left 1
  · refine ⟨by scalar_tac, by scalar_tac, rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by scalar_tac
    subst hk0; simpa using h0
  · rintro ⟨it, tbl⟩ ⟨hge1, hst, hit_end, hinv⟩
    dsimp only at hge1 hst hit_end hinv ⊢
    unfold ed448_verify_vartime_loop0_loop1.body
    step with range_usize_next_spec it as ⟨o, it1, hit1_end, hstep⟩
    rw [hit_end] at hit1_end hstep
    by_cases hlt : it.start.val < (8#usize).val
    · simp only [hlt, ↓reduceIte] at hstep
      obtain ⟨rfl, hst1⟩ := hstep
      set i := it.start
      have hiv : i.val < 8 := by scalar_tac
      step with TwistedPoint.to_extensible_spec r2 (2 • P) hr2 as ⟨cur, hcur⟩
      step as ⟨i1, hi1⟩
      step as ⟨pnp, hpnp⟩
      have hpnp_r : ProjNielsRepr pnp ((2 * (i.val - 1) + 1) • P) := by
        rw [hpnp, ← getElem!_pos tbl.val i1.val (by rw [tbl.property]; omega), hi1]
        exact hinv (i.val - 1) (by omega)
      step with ExtensiblePoint.add_projective_niels_assign_spec cur pnp _ _ hcur hpnp_r as ⟨cur1, hcur1⟩
      step with ExtensiblePoint.to_twisted_spec cur1 _ hcur1 as ⟨tp, htp⟩
      step with TwistedPoint.to_projective_niels_spec tp _ htp as ⟨pnp1, hpnp1⟩
      step as ⟨tbl1, htbl1⟩
      refine ⟨by omega, by omega, hit1_end, ?_, by omega⟩
      intro k hk
      rw [htbl1, Std.Array.set_val_eq, getElem!_pos _ k (by simp [tbl.property]; omega)]
      by_cases hki : k = i.val
      · subst hki; rw [List.getElem_set_self]
        have hsum : 2 • P + (2 * (i.val - 1) + 1) • P = (2 * i.val + 1) • P := by
          rw [← add_nsmul]; congr 1; omega
        rwa [hsum] at hpnp1
      · rw [List.getElem_set_ne (Ne.symm hki), ← getElem!_pos tbl.val k (by rw [tbl.property]; scalar_tac)]
        exact hinv k (by omega)
    · simp only [hlt, ↓reduceIte] at hstep
      subst hstep; simp only [WP.spec_ok]
      have h8 : it.start.val = 8 := by scalar_tac
      rwa [h8] at hinv

private theorem words7_split_223 (w0 w1 w2 w3 w4 w5 w6 : U64)
    (hw : w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val +
          2 ^ 256 * w4.val + 2 ^ 320 * w5.val + 2 ^ 384 * w6.val < 2 ^ 446)
    (m31 lo3 hi0_a hi0_b hi1_a hi1_b hi2_a hi2_b hi3 : U64)
    (hm31 : m31.val = 2 ^ 31 - 1)
    (hlo3 : lo3 = w3 &&& m31)
    (hhi0a : hi0_a.val = w3.val / 2 ^ 31)
    (hhi0b : hi0_b.val = (w4.val * 2 ^ 33) % 2 ^ 64)
    (hhi1a : hi1_a.val = w4.val / 2 ^ 31)
    (hhi1b : hi1_b.val = (w5.val * 2 ^ 33) % 2 ^ 64)
    (hhi2a : hi2_a.val = w5.val / 2 ^ 31)
    (hhi2b : hi2_b.val = (w6.val * 2 ^ 33) % 2 ^ 64)
    (hhi3 : hi3.val = w6.val / 2 ^ 31) :
    let lo : Array U64 4#usize := Array.make 4#usize [w0, w1, w2, lo3]
    let hi : Array U64 4#usize := Array.make 4#usize [hi0_a ||| hi0_b, hi1_a ||| hi1_b, hi2_a ||| hi2_b, hi3]
    wordsNat lo.val < 2 ^ 223 ∧ wordsNat hi.val < 2 ^ 223 ∧
      wordsNat lo.val + 2 ^ 223 * wordsNat hi.val =
        w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val +
        2 ^ 256 * w4.val + 2 ^ 320 * w5.val + 2 ^ 384 * w6.val := by
  intro lo hi
  have hb0 := w0.hBounds; have hb1 := w1.hBounds; have hb2 := w2.hBounds; have hb3 := w3.hBounds
  have hb4 := w4.hBounds; have hb5 := w5.hBounds; have hb6 := w6.hBounds
  simp only [UScalarTy.numBits] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  have hlo3_v : lo3.val = w3.val % 2 ^ 31 := by
    rw [hlo3, UScalar.val_and, hm31, Nat.and_two_pow_sub_one_eq_mod]
  have hor_disj : ∀ a b : U64, a.val < 2 ^ 33 → 2 ^ 33 ∣ b.val → (a ||| b).val = a.val + b.val := by
    intro a b ha ⟨q, hq⟩
    have h1 : (a ||| b).val = a.val ||| b.val := by simp
    rw [h1, hq, Nat.or_comm, mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
    ring
  have hmul33 : ∀ x : Nat, (x * 2 ^ 33) % 2 ^ 64 = (x % 2 ^ 31) * 2 ^ 33 := by
    intro x
    have h64 : (2 ^ 64 : Nat) = 2 ^ 31 * 2 ^ 33 := by norm_num
    rw [h64, Nat.mul_mod_mul_right]
  have hhi0_v : (hi0_a ||| hi0_b).val = w3.val / 2 ^ 31 + (w4.val % 2 ^ 31) * 2 ^ 33 := by
    rw [hor_disj hi0_a hi0_b (by omega) ⟨w4.val % 2 ^ 31, by rw [hhi0b, hmul33]; ring⟩, hhi0a, hhi0b, hmul33]
  have hhi1_v : (hi1_a ||| hi1_b).val = w4.val / 2 ^ 31 + (w5.val % 2 ^ 31) * 2 ^ 33 := by
    rw [hor_disj hi1_a hi1_b (by omega) ⟨w5.val % 2 ^ 31, by rw [hhi1b, hmul33]; ring⟩, hhi1a, hhi1b, hmul33]
  have hhi2_v : (hi2_a ||| hi2_b).val = w5.val / 2 ^ 31 + (w6.val % 2 ^ 31) * 2 ^ 33 := by
    rw [hor_disj hi2_a hi2_b (by omega) ⟨w6.val % 2 ^ 31, by rw [hhi2b, hmul33]; ring⟩, hhi2a, hhi2b, hmul33]
  have hlo_eq : wordsNat lo.val = w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * lo3.val := by
    simp [lo, wordsNat, Nat.ofDigits]; ring
  have hhi_eq : wordsNat hi.val = (hi0_a ||| hi0_b).val + 2 ^ 64 * (hi1_a ||| hi1_b).val +
      2 ^ 128 * (hi2_a ||| hi2_b).val + 2 ^ 192 * hi3.val := by
    simp [hi, wordsNat, Nat.ofDigits]; ring
  rw [hlo_eq, hhi_eq, hlo3_v, hhi0_v, hhi1_v, hhi2_v, hhi3]
  have hsum : (w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * (w3.val % 2 ^ 31)) +
      2 ^ 223 * (w3.val / 2 ^ 31 + (w4.val % 2 ^ 31) * 2 ^ 33 +
        2 ^ 64 * (w4.val / 2 ^ 31 + (w5.val % 2 ^ 31) * 2 ^ 33) +
        2 ^ 128 * (w5.val / 2 ^ 31 + (w6.val % 2 ^ 31) * 2 ^ 33) +
        2 ^ 192 * (w6.val / 2 ^ 31)) =
      w0.val + 2 ^ 64 * w1.val + 2 ^ 128 * w2.val + 2 ^ 192 * w3.val +
      2 ^ 256 * w4.val + 2 ^ 320 * w5.val + 2 ^ 384 * w6.val := by
    have hd3 := Nat.div_add_mod w3.val (2 ^ 31)
    have hd4 := Nat.div_add_mod w4.val (2 ^ 31)
    have hd5 := Nat.div_add_mod w5.val (2 ^ 31)
    have hd6 := Nat.div_add_mod w6.val (2 ^ 31)
    omega
  refine ⟨by omega, by omega, hsum⟩

private theorem ed448_verify_straus_loop_spec
    (naf_a naf_r naf_s0 naf_s1 : Array I8 224#usize) (top : Usize)
    (table_a table_r : Array ProjectiveNielsPoint 8#usize)
    (PA PR : UntwPoint d448F)
    (htop : top.val < 224)
    (hTa : ∀ i < 8, ProjNielsRepr table_a.val[i]! ((2 * i + 1) • PA))
    (hTr : ∀ i < 8, ProjNielsRepr table_r.val[i]! ((2 * i + 1) • PR))
    (hna : ∀ i < 224, naf_a.val[i]!.val = 0 ∨ (naf_a.val[i]!.val % 2 ≠ 0 ∧ -(2 ^ 4 : Int) < naf_a.val[i]!.val ∧ naf_a.val[i]!.val < 2 ^ 4))
    (hnr : ∀ i < 224, naf_r.val[i]!.val = 0 ∨ (naf_r.val[i]!.val % 2 ≠ 0 ∧ -(2 ^ 4 : Int) < naf_r.val[i]!.val ∧ naf_r.val[i]!.val < 2 ^ 4))
    (hns0 : ∀ i < 224, naf_s0.val[i]!.val = 0 ∨ (naf_s0.val[i]!.val % 2 ≠ 0 ∧ -(2 ^ 7 : Int) < naf_s0.val[i]!.val ∧ naf_s0.val[i]!.val < 2 ^ 7))
    (hns1 : ∀ i < 224, naf_s1.val[i]!.val = 0 ∨ (naf_s1.val[i]!.val % 2 ≠ 0 ∧ -(2 ^ 7 : Int) < naf_s1.val[i]!.val ∧ naf_s1.val[i]!.val < 2 ^ 7))
    (acc0 : ExtensiblePoint) (hacc0 : ExtRepr acc0 0)
    (rem : Usize) (hrem : rem.val = top.val + 1) :
    ed448_verify_vartime_loop0_loop2 naf_a naf_r naf_s0 naf_s1 top table_a table_r
      acc0 rem ⦃ acc =>
      ExtRepr acc (nafPrefix naf_a (top.val + 1) • PA + nafPrefix naf_r (top.val + 1) • PR +
        nafPrefix naf_s0 (top.val + 1) • B448 + nafPrefix naf_s1 (top.val + 1) • (2 ^ 223 • B448)) ⦄ := by
  unfold ed448_verify_vartime_loop0_loop2
  apply loop.spec_decr_nat
    (measure := fun (_, r) => r.val)
    (inv := fun (acc, r) =>
      r.val ≤ top.val + 1 ∧
      ExtRepr acc (nafHorner naf_a top.val r.val • PA + nafHorner naf_r top.val r.val • PR +
        nafHorner naf_s0 top.val r.val • B448 + nafHorner naf_s1 top.val r.val • (2 ^ 223 • B448)))
  rotate_left 1
  · refine ⟨by omega, ?_⟩
    rw [hrem, nafHorner_gt _ _ _ (by omega), nafHorner_gt _ _ _ (by omega),
        nafHorner_gt _ _ _ (by omega), nafHorner_gt _ _ _ (by omega)]
    simpa using hacc0
  · rintro ⟨acc, r⟩ ⟨hr_le, hacc⟩
    dsimp only at hr_le hacc ⊢
    unfold ed448_verify_vartime_loop0_loop2.body
    by_cases hgt : r > 0#usize
    · simp only [hgt, ↓reduceIte]
      have hr_pos : 0 < r.val := by scalar_tac
      step as ⟨r1, hr1⟩
      have hr1_le : r1.val ≤ top.val := by omega
      have hr1_lt : r1.val < 224 := by omega
      set Q_cur : UntwPoint d448F :=
        nafHorner naf_a top.val r.val • PA + nafHorner naf_r top.val r.val • PR +
        nafHorner naf_s0 top.val r.val • B448 + nafHorner naf_s1 top.val r.val • (2 ^ 223 • B448)
      have hdbl :
          (if r1 < top then ExtensiblePoint.double_assign acc else ok acc)
          ⦃ acc1 => ExtRepr acc1 (2 • Q_cur) ⦄ := by
        by_cases hlt : r1 < top
        · simp only [hlt, ↓reduceIte]
          step with ExtensiblePoint.double_assign_spec acc Q_cur hacc as ⟨acc1, hacc1⟩
          rw [two_nsmul]; exact hacc1
        · simp only [hlt, ↓reduceIte, WP.spec_ok]
          have hr_top1 : r.val = top.val + 1 := by scalar_tac
          have hQ0 : Q_cur = 0 := by
            simp only [Q_cur, hr_top1]
            rw [nafHorner_gt naf_a _ _ (by omega), nafHorner_gt naf_r _ _ (by omega),
                nafHorner_gt naf_s0 _ _ (by omega), nafHorner_gt naf_s1 _ _ (by omega)]
            simp
          rw [hQ0, smul_zero]; rwa [hQ0] at hacc
      step with hdbl as ⟨acc1, hacc1⟩
      -- Helper for projective Niels table step (width 5, table size 8)
      have hstep_proj : ∀ (acc0 : ExtensiblePoint) (Q0 P0 : UntwPoint d448F)
          (tbl : Array ProjectiveNielsPoint 8#usize) (d : I8),
          ExtRepr acc0 Q0 →
          (∀ i < 8, ProjNielsRepr tbl.val[i]! ((2 * i + 1) • P0)) →
          (d.val = 0 ∨ (d.val % 2 ≠ 0 ∧ -(2 ^ 4 : Int) < d.val ∧ d.val < 2 ^ 4)) →
          (if d > 0#i8 then do
            let i ← d >>> 1#i32
            let i1 ← lift (IScalar.hcast .Usize i)
            let pnp ← Array.index_usize tbl i1
            ExtensiblePoint.add_projective_niels_assign acc0 pnp
           else if d < 0#i8 then do
            let i ← -. d
            let i1 ← i >>> 1#i32
            let i2 ← lift (IScalar.hcast .Usize i1)
            let pnp ← Array.index_usize tbl i2
            ExtensiblePoint.sub_projective_niels_assign acc0 pnp
           else ok acc0)
          ⦃ acc' => ExtRepr acc' (Q0 + d.val • P0) ⦄ := by
        intro acc0 Q0 P0 tbl d hacc0 hTbl hd
        by_cases hpos : d > 0#i8
        · simp only [hpos, ↓reduceIte]
          have hd_pos : d.val > 0 := by scalar_tac
          rcases hd with hd0 | ⟨hodd, _, hd_lt⟩
          · omega
          · step with i8_odd_pos_index d hd_pos hodd hd_lt (by omega) as ⟨sh, hidx_lt, hidx_eq⟩
            simp only [lift, bind_ok]
            step as ⟨pnp, hpnp⟩
            have hpnp_r : ProjNielsRepr pnp ((2 * (IScalar.hcast .Usize sh).val + 1) • P0) := by
              rw [hpnp, ← getElem!_pos tbl.val _ (by rw [tbl.property]; scalar_tac)]
              exact hTbl _ (by omega)
            step with ExtensiblePoint.add_projective_niels_assign_spec acc0 pnp _ _ hacc0 hpnp_r as ⟨acc', hacc'⟩
            have hsmul : ((2 * (IScalar.hcast .Usize sh).val + 1 : Nat) • P0) = d.val • P0 := by
              rw [← natCast_zsmul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hidx_eq]
            rwa [hsmul] at hacc'
        · simp only [hpos, ↓reduceIte]
          by_cases hneg : d < 0#i8
          · simp only [hneg, ↓reduceIte]
            have hd_neg : d.val < 0 := by scalar_tac
            rcases hd with hd0 | ⟨hodd, hd_gt, _⟩
            · omega
            · step as ⟨nd, hnd⟩
              step with i8_odd_pos_index nd (by omega) (by omega) (by omega : nd.val < 2 ^ 4) (by omega)
                as ⟨sh, hidx_lt, hidx_eq⟩
              simp only [lift, bind_ok]
              step as ⟨pnp, hpnp⟩
              have hpnp_r : ProjNielsRepr pnp ((2 * (IScalar.hcast .Usize sh).val + 1) • P0) := by
                rw [hpnp, ← getElem!_pos tbl.val _ (by rw [tbl.property]; scalar_tac)]
                exact hTbl _ (by omega)
              step with ExtensiblePoint.sub_projective_niels_assign_spec acc0 pnp _ _ hacc0 hpnp_r as ⟨acc', hacc'⟩
              have hsmul : Q0 - ((2 * (IScalar.hcast .Usize sh).val + 1 : Nat) • P0) = Q0 + d.val • P0 := by
                have hdeq : -((2 * (IScalar.hcast .Usize sh).val + 1 : Int)) = d.val := by omega
                rw [sub_eq_add_neg, ← natCast_zsmul, ← neg_zsmul, Nat.cast_add, Nat.cast_mul,
                    Nat.cast_ofNat, Nat.cast_one, hdeq]
              rwa [hsmul] at hacc'
          · simp only [hneg, ↓reduceIte, WP.spec_ok]
            have hd0 : d.val = 0 := by scalar_tac
            rw [hd0, zero_zsmul, add_zero]; exact hacc0
      -- Helper for affine Niels table step (width 8, table size 64, table as Result)
      have hstep_aff : ∀ (acc0 : ExtensiblePoint) (Q0 P0 : UntwPoint d448F)
          (tbl_r : Result (Array AffineNielsPoint 64#usize)) (d : I8),
          ExtRepr acc0 Q0 →
          (tbl_r ⦃ tbl => ∀ i < 64, AffNielsRepr tbl.val[i]! ((2 * i + 1) • P0) ⦄) →
          (d.val = 0 ∨ (d.val % 2 ≠ 0 ∧ -(2 ^ 7 : Int) < d.val ∧ d.val < 2 ^ 7)) →
          (if d > 0#i8 then do
            let a ← tbl_r
            let i ← d >>> 1#i32
            let i1 ← lift (IScalar.hcast .Usize i)
            let anp ← Array.index_usize a i1
            ExtensiblePoint.add_affine_niels_assign acc0 anp
           else if d < 0#i8 then do
            let a ← tbl_r
            let i ← -. d
            let i1 ← i >>> 1#i32
            let i2 ← lift (IScalar.hcast .Usize i1)
            let anp ← Array.index_usize a i2
            ExtensiblePoint.sub_affine_niels_assign acc0 anp
           else ok acc0)
          ⦃ acc' => ExtRepr acc' (Q0 + d.val • P0) ⦄ := by
        intro acc0 Q0 P0 tbl_r d hacc0 hTbl_r hd
        by_cases hpos : d > 0#i8
        · simp only [hpos, ↓reduceIte]
          have hd_pos : d.val > 0 := by scalar_tac
          rcases hd with hd0 | ⟨hodd, _, hd_lt⟩
          · omega
          · step with hTbl_r as ⟨tbl, hTbl⟩
            step with i8_odd_pos_index d hd_pos hodd hd_lt (by omega) as ⟨sh, hidx_lt, hidx_eq⟩
            simp only [lift, bind_ok]
            step as ⟨anp, hanp⟩
            have hanp_r : AffNielsRepr anp ((2 * (IScalar.hcast .Usize sh).val + 1) • P0) := by
              rw [hanp, ← getElem!_pos tbl.val _ (by rw [tbl.property]; scalar_tac)]
              exact hTbl _ (by omega)
            step with ExtensiblePoint.add_affine_niels_assign_spec acc0 anp _ _ hacc0 hanp_r as ⟨acc', hacc'⟩
            have hsmul : ((2 * (IScalar.hcast .Usize sh).val + 1 : Nat) • P0) = d.val • P0 := by
              rw [← natCast_zsmul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hidx_eq]
            rwa [hsmul] at hacc'
        · simp only [hpos, ↓reduceIte]
          by_cases hneg : d < 0#i8
          · simp only [hneg, ↓reduceIte]
            have hd_neg : d.val < 0 := by scalar_tac
            rcases hd with hd0 | ⟨hodd, hd_gt, _⟩
            · omega
            · step with hTbl_r as ⟨tbl, hTbl⟩
              step as ⟨nd, hnd⟩
              step with i8_odd_pos_index nd (by omega) (by omega) (by omega : nd.val < 2 ^ 7) (by omega)
                as ⟨sh, hidx_lt, hidx_eq⟩
              simp only [lift, bind_ok]
              step as ⟨anp, hanp⟩
              have hanp_r : AffNielsRepr anp ((2 * (IScalar.hcast .Usize sh).val + 1) • P0) := by
                rw [hanp, ← getElem!_pos tbl.val _ (by rw [tbl.property]; scalar_tac)]
                exact hTbl _ (by omega)
              step with ExtensiblePoint.sub_affine_niels_assign_spec acc0 anp _ _ hacc0 hanp_r as ⟨acc', hacc'⟩
              have hsmul : Q0 - ((2 * (IScalar.hcast .Usize sh).val + 1 : Nat) • P0) = Q0 + d.val • P0 := by
                have hdeq : -((2 * (IScalar.hcast .Usize sh).val + 1 : Int)) = d.val := by omega
                rw [sub_eq_add_neg, ← natCast_zsmul, ← neg_zsmul, Nat.cast_add, Nat.cast_mul,
                    Nat.cast_ofNat, Nat.cast_one, hdeq]
              rwa [hsmul] at hacc'
          · simp only [hneg, ↓reduceIte, WP.spec_ok]
            have hd0 : d.val = 0 := by scalar_tac
            rw [hd0, zero_zsmul, add_zero]; exact hacc0
      step as ⟨da, hda⟩
      have hda_eq : da = naf_a.val[r1.val]! := by rw [hda, ← getElem!_pos naf_a.val r1.val (by rw [naf_a.property]; scalar_tac)]
      step with hstep_proj acc1 (2 • Q_cur) PA table_a da hacc1 hTa (hda_eq ▸ hna r1.val hr1_lt) as ⟨acc2, hacc2⟩
      step as ⟨dr, hdr⟩
      have hdr_eq : dr = naf_r.val[r1.val]! := by rw [hdr, ← getElem!_pos naf_r.val r1.val (by rw [naf_r.property]; scalar_tac)]
      step with hstep_proj acc2 _ PR table_r dr hacc2 hTr (hdr_eq ▸ hnr r1.val hr1_lt) as ⟨acc3, hacc3⟩
      step as ⟨ds0, hds0⟩
      have hds0_eq : ds0 = naf_s0.val[r1.val]! := by rw [hds0, ← getElem!_pos naf_s0.val r1.val (by rw [naf_s0.property]; scalar_tac)]
      step with hstep_aff acc3 _ B448 low.generic.curve448_tables.BASEPOINT_ODD_MULTIPLES ds0 hacc3
        BASEPOINT_ODD_MULTIPLES_spec (hds0_eq ▸ hns0 r1.val hr1_lt) as ⟨acc4, hacc4⟩
      step as ⟨ds1, hds1⟩
      have hds1_eq : ds1 = naf_s1.val[r1.val]! := by rw [hds1, ← getElem!_pos naf_s1.val r1.val (by rw [naf_s1.property]; scalar_tac)]
      have hlast :
          (if ds1 > 0#i8 then do
            let a ← low.generic.curve448_tables.BASEPOINT_223_ODD_MULTIPLES
            let i ← ds1 >>> 1#i32
            let i1 ← lift (IScalar.hcast .Usize i)
            let anp ← Array.index_usize a i1
            let acc5 ← ExtensiblePoint.add_affine_niels_assign acc4 anp
            ok (ControlFlow.cont (acc5, r1) : ControlFlow (ExtensiblePoint × Usize) ExtensiblePoint)
           else if ds1 < 0#i8 then do
            let a ← low.generic.curve448_tables.BASEPOINT_223_ODD_MULTIPLES
            let i ← -. ds1
            let i1 ← i >>> 1#i32
            let i2 ← lift (IScalar.hcast .Usize i1)
            let anp ← Array.index_usize a i2
            let acc5 ← ExtensiblePoint.sub_affine_niels_assign acc4 anp
            ok (ControlFlow.cont (acc5, r1) : ControlFlow (ExtensiblePoint × Usize) ExtensiblePoint)
           else ok (ControlFlow.cont (acc4, r1) : ControlFlow (ExtensiblePoint × Usize) ExtensiblePoint))
          ⦃ res => ∃ acc5, res = ControlFlow.cont (acc5, r1) ∧
            ExtRepr acc5 (2 • Q_cur + da.val • PA + dr.val • PR + ds0.val • B448 + ds1.val • (2 ^ 223 • B448)) ⦄ := by
        by_cases hpos : ds1 > 0#i8
        · simp only [hpos, ↓reduceIte]
          have hd_pos : ds1.val > 0 := by scalar_tac
          rcases (hds1_eq ▸ hns1 r1.val hr1_lt) with hd0 | ⟨hodd, _, hd_lt⟩
          · omega
          · step with BASEPOINT_223_ODD_MULTIPLES_spec as ⟨tbl1, htbl1⟩
            step with i8_odd_pos_index ds1 hd_pos hodd hd_lt (by omega) as ⟨sh, hidx_lt, hidx_eq⟩
            simp only [lift, bind_ok]
            step as ⟨anp, hanp⟩
            have hanp_r : AffNielsRepr anp ((2 * (IScalar.hcast .Usize sh).val + 1) • (2 ^ 223 • B448)) := by
              rw [hanp, ← getElem!_pos tbl1.val _ (by rw [tbl1.property]; scalar_tac)]
              have h := htbl1 _ (by omega)
              rwa [Nat.mul_comm (2 * (IScalar.hcast .Usize sh).val + 1), mul_nsmul] at h
            step with ExtensiblePoint.add_affine_niels_assign_spec acc4 anp _ _ hacc4 hanp_r as ⟨acc5, hacc5⟩
            have hsmul : ((2 * (IScalar.hcast .Usize sh).val + 1 : Nat) • (2 ^ 223 • B448)) = ds1.val • (2 ^ 223 • B448) := by
              rw [← natCast_zsmul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hidx_eq]
            refine ⟨acc5, rfl, ?_⟩
            rw [← hsmul]; exact hacc5
        · simp only [hpos, ↓reduceIte]
          by_cases hneg : ds1 < 0#i8
          · simp only [hneg, ↓reduceIte]
            have hd_neg : ds1.val < 0 := by scalar_tac
            rcases (hds1_eq ▸ hns1 r1.val hr1_lt) with hd0 | ⟨hodd, hd_gt, _⟩
            · omega
            · step with BASEPOINT_223_ODD_MULTIPLES_spec as ⟨tbl1, htbl1⟩
              step as ⟨nd, hnd⟩
              step with i8_odd_pos_index nd (by omega) (by omega) (by omega : nd.val < 2 ^ 7) (by omega)
                as ⟨sh, hidx_lt, hidx_eq⟩
              simp only [lift, bind_ok]
              step as ⟨anp, hanp⟩
              have hanp_r : AffNielsRepr anp ((2 * (IScalar.hcast .Usize sh).val + 1) • (2 ^ 223 • B448)) := by
                rw [hanp, ← getElem!_pos tbl1.val _ (by rw [tbl1.property]; scalar_tac)]
                have h := htbl1 _ (by omega)
                rwa [Nat.mul_comm (2 * (IScalar.hcast .Usize sh).val + 1), mul_nsmul] at h
              step with ExtensiblePoint.sub_affine_niels_assign_spec acc4 anp _ _ hacc4 hanp_r as ⟨acc5, hacc5⟩
              have hsmul : (2 • Q_cur + da.val • PA + dr.val • PR + ds0.val • B448) -
                  ((2 * (IScalar.hcast .Usize sh).val + 1 : Nat) • (2 ^ 223 • B448)) =
                  2 • Q_cur + da.val • PA + dr.val • PR + ds0.val • B448 + ds1.val • (2 ^ 223 • B448) := by
                have hdeq : -((2 * (IScalar.hcast .Usize sh).val + 1 : Int)) = ds1.val := by omega
                set B223 : UntwPoint d448F := (2 ^ 223 : Nat) • B448
                have hterm : -((2 * (IScalar.hcast .Usize sh).val + 1 : Nat) • B223) = ds1.val • B223 := by
                  rw [← natCast_zsmul, ← neg_zsmul, Nat.cast_add, Nat.cast_mul,
                      Nat.cast_ofNat, Nat.cast_one, hdeq]
                rw [sub_eq_add_neg, hterm]
              refine ⟨acc5, rfl, ?_⟩
              rw [← hsmul]; exact hacc5
          · simp only [hneg, ↓reduceIte, WP.spec_ok]
            have hd0 : ds1.val = 0 := by scalar_tac
            refine ⟨acc4, rfl, ?_⟩
            rw [hd0, zero_zsmul, add_zero]; exact hacc4
      step with hlast as ⟨res, acc5, hres_eq, hacc5⟩
      subst hres_eq
      dsimp only
      refine ⟨by omega, ?_, by omega⟩
      have hr_eq : r.val = r1.val + 1 := by omega
      have hpt_eq :
          nafHorner naf_a top.val r1.val • PA + nafHorner naf_r top.val r1.val • PR +
            nafHorner naf_s0 top.val r1.val • B448 + nafHorner naf_s1 top.val r1.val • (2 ^ 223 • B448) =
          2 • Q_cur + da.val • PA + dr.val • PR + ds0.val • B448 + ds1.val • (2 ^ 223 • B448) := by
        rw [nafHorner_le _ _ _ hr1_le, nafHorner_le _ _ _ hr1_le,
            nafHorner_le _ _ _ hr1_le, nafHorner_le _ _ _ hr1_le,
            ← hr_eq, ← hda_eq, ← hdr_eq, ← hds0_eq, ← hds1_eq]
        simp only [Q_cur, add_zsmul, mul_zsmul, two_nsmul, two_zsmul, smul_add]
        abel
      rwa [hpt_eq]
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have hr0 : r.val = 0 := by scalar_tac
      rw [hr0, nafHorner_zero_eq_nafPrefix, nafHorner_zero_eq_nafPrefix,
          nafHorner_zero_eq_nafPrefix, nafHorner_zero_eq_nafPrefix] at hacc
      exact hacc

@[step]
theorem ed448_verify_vartime_spec
    (a_tw : TwistedPoint) (A : UntwPoint d448F) (hA : TwRepr a_tw A)
    (r_bytes : Array U8 57#usize) (s k : Array U8 56#usize)
    (hs : leNat s.val < n448) (hk : leNat k.val < n448) :
    ed448_verify_vartime a_tw r_bytes s k ⦃ b =>
      b = true ↔ ∃ R : UntwPoint d448F,
        ed448Encode (ofUntwPoint R) = leNat r_bytes.val ∧
        4 • (leNat s.val • B448) = 4 • (R + leNat k.val • A) ⦄ := by
  unfold ed448_verify_vartime
  step with decode_canonical_affine_spec r_bytes as ⟨o, hsome, hnone⟩
  cases o with
  | none =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨R, hR_enc, _⟩
    exact hnone rfl ⟨ofUntwPoint R, ed448OnCurve_ofUntwPoint R, hR_enc⟩
  | some p =>
    rcases p with ⟨rx, ry⟩
    obtain ⟨hrx_t, hry_t, R, hrx_v, hry_v, hR_enc⟩ := hsome rx ry rfl
    have hR_uniq : ∀ R' : UntwPoint d448F, ed448Encode (ofUntwPoint R') = leNat r_bytes.val → R' = R := by
      intro R' hR'_enc
      have h1 : 2 ^ 455 * (R'.1.1.val % 2) + R'.1.2.val = 2 ^ 455 * (R.1.1.val % 2) + R.1.2.val := by
        rw [← ed448Encode_ofUntwPoint, ← ed448Encode_ofUntwPoint, hR'_enc, hR_enc]
      have hlt1 : R'.1.2.val < 2 ^ 455 := lt_trans R'.1.2.val_lt (by unfold p448; decide)
      have hlt2 : R.1.2.val < 2 ^ 455 := lt_trans R.1.2.val_lt (by unfold p448; decide)
      have hy_val : R'.1.2.val = R.1.2.val := by omega
      have hpar : R'.1.1.val % 2 = R.1.1.val % 2 := by omega
      have hy_eq : R'.1.2 = R.1.2 := ZMod.val_injective p448 hy_val
      have hsq : R'.1.1 ^ 2 = R.1.1 ^ 2 := by
        have hP1 := R'.2; have hP2 := R.2; simp only [UntwOnCurve] at hP1 hP2
        rw [hy_eq] at hP1
        have hdiff : (R'.1.1 ^ 2 - R.1.1 ^ 2) * (1 - d448F * R.1.2 ^ 2) = 0 := by linear_combination hP1 - hP2
        rcases mul_eq_zero.mp hdiff with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd h0 (one_sub_d448F_mul_sq_ne_zero R.1.2)
      have hx_eq : R'.1.1 = R.1.1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · by_cases hx0 : R.1.1 = 0
          · rw [h, hx0, neg_zero]
          · have hflip := neg_val_mod2_flip R.1.1 hx0
            rw [← h, hpar] at hflip
            have : R.1.1.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
            omega
      exact Subtype.ext (Prod.ext hx_eq hy_eq)
    step with affine_untwisted_to_twisted_spec rx ry R hrx_t hry_t hrx_v hry_v as ⟨r_tw, hr_tw⟩
    step with half_gcd_split_448_spec k hk as ⟨c0, c1_abs, c1_neg, hc0_lt, hc1_pos, hc1_lt, hrel⟩
    step as ⟨c1_0, hc1_0⟩; step as ⟨c1_1, hc1_1⟩; step as ⟨c1_2, hc1_2⟩; step as ⟨c1_3, hc1_3⟩
    set c1_7 : Array U64 7#usize := Array.make 7#usize [c1_0, c1_1, c1_2, c1_3, 0#u64, 0#u64, 0#u64]
    have hc1_7_val : wordsNat c1_7.val = wordsNat c1_abs.val := by
      have hc1_g : ∀ idx (hidx : idx < 4), c1_abs.val[idx]'(by rw [c1_abs.property]; exact hidx) = c1_abs.val[idx]! :=
        fun idx hidx => (getElem!_pos c1_abs.val idx (by rw [c1_abs.property]; exact hidx)).symm
      rw [hc1_g 0 (by omega)] at hc1_0; rw [hc1_g 1 (by omega)] at hc1_1
      rw [hc1_g 2 (by omega)] at hc1_2; rw [hc1_g 3 (by omega)] at hc1_3
      match hlist : c1_abs.val, c1_abs.property with
      | [a0, a1, a2, a3], _ =>
        simp [c1_7, hc1_0, hc1_1, hc1_2, hc1_3, hlist, wordsNat, Nat.ofDigits]
    step with words7_to_bytes56_spec c1_7 as ⟨c1_bytes, hc1_bytes⟩
    rw [hc1_7_val] at hc1_bytes
    step with scalar_mul_mod_l_spec s c1_bytes as ⟨ss, hss_mod, hss_lt⟩
    rw [hc1_bytes] at hss_mod
    have hss1_spec :
        (if c1_neg then scalar_neg_mod_l ss else ok ss)
        ⦃ ss1 =>
          leNat ss1.val = (if c1_neg then (n448 - (wordsNat c1_abs.val * leNat s.val) % n448) % n448
                           else (wordsNat c1_abs.val * leNat s.val) % n448) ∧
          leNat ss1.val < n448 ⦄ := by
      cases c1_neg
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨by rw [hss_mod, mul_comm], hss_lt⟩
      · simp only [↓reduceIte]
        step with scalar_neg_mod_l_spec ss hss_lt as ⟨ss1, hss1_eq, hss1_lt⟩
        exact ⟨by rw [hss1_eq, hss_mod, mul_comm], hss1_lt⟩
    step with hss1_spec as ⟨ss1, hss1_eq, hss1_lt⟩
    step with bytes56_to_words7_spec ss1 as ⟨ss_w, hss_w⟩
    step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; step as ⟨i7, hi7⟩
    have hm31_spec : ed448_verify_vartime.MASK31 ⦃ r => r.val = 2 ^ 31 - 1 ⦄ := by
      unfold ed448_verify_vartime.MASK31
      step as ⟨i, hi⟩; step as ⟨r, hr⟩
      have hsz : U64.size = 2 ^ 64 := by scalar_tac
      rw [hr, hi, Nat.shiftLeft_eq, hsz]; decide
    step with hm31_spec as ⟨m31, hm31⟩
    simp only [lift, bind_ok]
    step as ⟨i10, hi10⟩; step as ⟨i11, hi11⟩; step as ⟨i12, hi12⟩
    step as ⟨i14, hi14⟩; step as ⟨i15, hi15⟩; step as ⟨i16, hi16⟩
    step as ⟨i18, hi18⟩; step as ⟨i19, hi19⟩; step as ⟨i20, hi20⟩
    step as ⟨i22, hi22⟩
    have hsz64 : U64.size = 2 ^ 64 := by scalar_tac
    have hssw_exp : i4.val + 2 ^ 64 * i5.val + 2 ^ 128 * i6.val + 2 ^ 192 * i7.val +
        2 ^ 256 * i11.val + 2 ^ 320 * i15.val + 2 ^ 384 * i19.val = leNat ss1.val := by
      rw [← hss_w]
      have hg : ∀ idx (hidx : idx < 7), ss_w.val[idx]'(by rw [ss_w.property]; exact hidx) = ss_w.val[idx]! :=
        fun idx hidx => (getElem!_pos ss_w.val idx (by rw [ss_w.property]; exact hidx)).symm
      rw [hg 0 (by omega)] at hi4; rw [hg 1 (by omega)] at hi5; rw [hg 2 (by omega)] at hi6
      rw [hg 3 (by omega)] at hi7; rw [hg 4 (by omega)] at hi11; rw [hg 5 (by omega)] at hi15
      rw [hg 6 (by omega)] at hi19
      match hlist : ss_w.val, ss_w.property with
      | [a0, a1, a2, a3, a4, a5, a6], _ =>
        simp [hi4, hi5, hi6, hi7, hi11, hi15, hi19, hlist, wordsNat, Nat.ofDigits]; ring
    have hsplit := words7_split_223 i4 i5 i6 i7 i11 i15 i19
      (by rw [hssw_exp]; exact lt_trans hss1_lt n448_lt_pow446)
      m31 (i7 &&& m31) i10 i12 i14 i16 i18 i20 i22 hm31 rfl
      (by rw [hi10, Nat.shiftRight_eq_div_pow])
      (by rw [hi12, Nat.shiftLeft_eq, hsz64])
      (by rw [hi14, Nat.shiftRight_eq_div_pow])
      (by rw [hi16, Nat.shiftLeft_eq, hsz64])
      (by rw [hi18, Nat.shiftRight_eq_div_pow])
      (by rw [hi20, Nat.shiftLeft_eq, hsz64])
      (by rw [hi22, Nat.shiftRight_eq_div_pow])
    obtain ⟨hs0_lt, hs1_lt, hs01_sum⟩ := hsplit
    rw [hssw_exp] at hs01_sum
    step with TwistedPoint.negate_spec a_tw A hA as ⟨p_a, hp_a⟩
    have hp_r_spec :
        (if c1_neg then ok r_tw else TwistedPoint.negate r_tw)
        ⦃ p_r => TwRepr p_r (if c1_neg then R else -R) ⦄ := by
      cases c1_neg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact TwistedPoint.negate_spec r_tw R hr_tw
      · simp only [↓reduceIte, WP.spec_ok]; exact hr_tw
    step with hp_r_spec as ⟨p_r, hp_r⟩
    step with non_adjacent_form_224_spec c0 5#usize (by scalar_tac) (by scalar_tac) hc0_lt
      as ⟨naf_a, hna_sum, hna_dig⟩
    step with non_adjacent_form_224_spec c1_abs 5#usize (by scalar_tac) (by scalar_tac) hc1_lt
      as ⟨naf_r, hnr_sum, hnr_dig⟩
    step with non_adjacent_form_224_spec _ 8#usize (by scalar_tac) (by scalar_tac) hs0_lt
      as ⟨naf_s0, hns0_sum, hns0_dig⟩
    step with non_adjacent_form_224_spec _ 8#usize (by scalar_tac) (by scalar_tac) hs1_lt
      as ⟨naf_s1, hns1_sum, hns1_dig⟩
    set PA : UntwPoint d448F := -A
    set PR : UntwPoint d448F := if c1_neg then R else -R
    set Q_total : UntwPoint d448F :=
      nafSum naf_a • PA + nafSum naf_r • PR + nafSum naf_s0 • B448 + nafSum naf_s1 • (2 ^ 223 • B448)
    have hQ_total_eq : Q_total =
        leNat ss1.val • B448 - wordsNat c0.val • A -
          (if c1_neg then -(wordsNat c1_abs.val : Int) else (wordsNat c1_abs.val : Int)) • R := by
      simp only [Q_total, PA, PR, hna_sum, hnr_sum, hns0_sum, hns1_sum, natCast_zsmul]
      rw [← mul_nsmul, add_assoc (wordsNat c0.val • -A + _), ← add_nsmul, hs01_sum]
      cases c1_neg <;> simp [smul_neg, natCast_zsmul] <;> abel
    have hloop0 :
        ed448_verify_vartime_loop0 p_a p_r naf_a naf_r naf_s0 naf_s1 223#usize ⦃ b =>
          b = true ↔ psi448 Q_total = (0, 1) ⦄ := by
      unfold ed448_verify_vartime_loop0
      apply loop.spec_decr_nat
        (measure := fun top => top.val)
        (inv := fun top =>
          top.val < 224 ∧
          ∀ j, top.val < j → j < 224 →
            naf_a.val[j]!.val = 0 ∧ naf_r.val[j]!.val = 0 ∧ naf_s0.val[j]!.val = 0 ∧ naf_s1.val[j]!.val = 0)
      rotate_left 1
      · exact ⟨by scalar_tac, fun _ h1 h2 => by scalar_tac⟩
      · rintro top ⟨htop, hzero_above⟩
        unfold ed448_verify_vartime_loop0.body
        step as ⟨d0, hd0⟩; step as ⟨d1, hd1⟩; simp only [lift, bind_ok]
        step as ⟨d2, hd2⟩
        step as ⟨d3, hd3⟩
        have hd0_e : d0 = naf_a.val[top.val]! := by rw [hd0, ← getElem!_pos naf_a.val top.val (by rw [naf_a.property]; scalar_tac)]
        have hd1_e : d1 = naf_r.val[top.val]! := by rw [hd1, ← getElem!_pos naf_r.val top.val (by rw [naf_r.property]; scalar_tac)]
        have hd2_e : d2 = naf_s0.val[top.val]! := by rw [hd2, ← getElem!_pos naf_s0.val top.val (by rw [naf_s0.property]; scalar_tac)]
        have hd3_e : d3 = naf_s1.val[top.val]! := by rw [hd3, ← getElem!_pos naf_s1.val top.val (by rw [naf_s1.property]; scalar_tac)]
        set o3 : I8 := ((d0 ||| d1) ||| d2) ||| d3
        have ho3_zero : o3 = 0#i8 →
            naf_a.val[top.val]!.val = 0 ∧ naf_r.val[top.val]!.val = 0 ∧
            naf_s0.val[top.val]!.val = 0 ∧ naf_s1.val[top.val]!.val = 0 := by
          intro h0
          have hor : ((d0.bv ||| d1.bv) ||| d2.bv) ||| d3.bv = 0#8 := by
            have hbv : o3.bv = 0#8 := by rw [h0]; rfl
            exact hbv
          have hbv0 : ∀ x y : BitVec 8, x ||| y = 0#8 → x = 0#8 ∧ y = 0#8 := by decide
          obtain ⟨h12, h3z⟩ := hbv0 _ _ hor
          obtain ⟨h01, h2z⟩ := hbv0 _ _ h12
          obtain ⟨h0z, h1z⟩ := hbv0 _ _ h01
          have hto0 : ∀ x : I8, x.bv = 0#8 → x.val = 0 := fun x hx => by
            change x.bv.toInt = 0; rw [hx]; rfl
          rw [← hd0_e, ← hd1_e, ← hd2_e, ← hd3_e]
          exact ⟨hto0 d0 h0z, hto0 d1 h1z, hto0 d2 h2z, hto0 d3 h3z⟩
        cases hne : (o3 != 0#i8)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ho3_0 : o3 = 0#i8 := by
            by_contra h
            have : (o3 != 0#i8) = true := bne_iff_ne.mpr h
            rw [hne] at this; simp at this
          have htop_z := ho3_zero ho3_0
          by_cases ht0 : top = 0#usize
          · simp only [ht0, ↓reduceIte, WP.spec_ok, true_iff]
            have htop0 : top.val = 0 := by rw [ht0]; rfl
            have hall_z : ∀ j < 224,
                naf_a.val[j]!.val = 0 ∧ naf_r.val[j]!.val = 0 ∧
                naf_s0.val[j]!.val = 0 ∧ naf_s1.val[j]!.val = 0 := fun j hj => by
              by_cases hj0 : j = 0
              · subst hj0; simpa [htop0] using htop_z
              · exact hzero_above j (by omega) hj
            have hsum0 : ∀ (naf : Array I8 224#usize), (∀ j < 224, naf.val[j]!.val = 0) → nafSum naf = 0 := by
              intro naf hz
              have hgen : ∀ k ≤ 224, nafPrefix naf k = 0 := by
                intro k hk; induction k with
                | zero => rfl
                | succ m ih => rw [nafPrefix_succ, ih (by omega), hz m (by omega)]; ring
              exact hgen 224 (le_refl _)
            have hQ0 : Q_total = 0 := by
              simp only [Q_total, hsum0 naf_a fun j hj => (hall_z j hj).1,
                hsum0 naf_r fun j hj => (hall_z j hj).2.1,
                hsum0 naf_s0 fun j hj => (hall_z j hj).2.2.1,
                hsum0 naf_s1 fun j hj => (hall_z j hj).2.2.2, zero_zsmul, add_zero]
            rw [hQ0, psi448_zero]
          · simp only [ht0, ↓reduceIte]
            have hpos : 0 < top.val := by
              by_contra hle; exact ht0 (UScalar.eq_of_val_eq (by scalar_tac))
            step as ⟨top1, htop1⟩
            refine ⟨by omega, ?_, by omega⟩
            intro j hj1 hj2
            by_cases hjt : j = top.val
            · subst hjt; exact htop_z
            · exact hzero_above j (by omega) hj2
        · simp only [↓reduceIte]
          step with TwistedPoint.to_extensible_spec p_a PA hp_a as ⟨a2_e, ha2_e⟩
          step with ExtensiblePoint.double_assign_spec a2_e PA ha2_e as ⟨a2_e1, ha2_e1⟩
          step with ExtensiblePoint.to_twisted_spec a2_e1 (PA + PA) ha2_e1 as ⟨a2, ha2⟩
          step with ProjectiveNielsPoint.IDENTITY_spec as ⟨pnp_id⟩
          step with TwistedPoint.to_projective_niels_spec p_a PA hp_a as ⟨pa_n, hpa_n⟩
          step as ⟨ta0, hta0⟩
          have hta0_0 : ProjNielsRepr ta0.val[0]! PA := by
            rw [hta0, Std.Array.set_val_eq, show (0#usize).val = 0 by rfl,
                getElem!_pos _ 0 (by simp), List.getElem_set_self]; exact hpa_n
          step with ed448_verify_table_loop0_spec a2 PA (by simpa [two_nsmul] using ha2) ta0 hta0_0 as ⟨ta, hta⟩
          step with TwistedPoint.to_extensible_spec p_r PR hp_r as ⟨r2_e, hr2_e⟩
          step with ExtensiblePoint.double_assign_spec r2_e PR hr2_e as ⟨r2_e1, hr2_e1⟩
          step with ExtensiblePoint.to_twisted_spec r2_e1 (PR + PR) hr2_e1 as ⟨r2, hr2⟩
          step with TwistedPoint.to_projective_niels_spec p_r PR hp_r as ⟨pr_n, hpr_n⟩
          step as ⟨tr0, htr0⟩
          have htr0_0 : ProjNielsRepr tr0.val[0]! PR := by
            rw [htr0, Std.Array.set_val_eq, show (0#usize).val = 0 by rfl,
                getElem!_pos _ 0 (by simp), List.getElem_set_self]; exact hpr_n
          step with ed448_verify_table_loop1_spec r2 PR (by simpa [two_nsmul] using hr2) tr0 htr0_0 as ⟨tr, htr⟩
          step with extRepr_IDENTITY as ⟨acc0, hacc0⟩
          have htop_u : top.val + (1#usize).val ≤ Usize.max := by
            rcases System.Platform.numBits_eq with h | h <;>
              simp [Usize.max, Usize.numBits, UScalarTy.numBits, h] <;> omega
          step as ⟨rem, hrem⟩
          step with ed448_verify_straus_loop_spec naf_a naf_r naf_s0 naf_s1 top ta tr PA PR htop hta htr
            (by simpa using hna_dig) (by simpa using hnr_dig) (by simpa using hns0_dig) (by simpa using hns1_dig)
            acc0 hacc0 rem hrem as ⟨acc, hacc⟩
          have hacc_tot : ExtRepr acc Q_total := by
            rw [nafPrefix_eq_nafSum_of_zero_above naf_a top.val htop (fun j h1 h2 => (hzero_above j h1 h2).1),
                nafPrefix_eq_nafSum_of_zero_above naf_r top.val htop (fun j h1 h2 => (hzero_above j h1 h2).2.1),
                nafPrefix_eq_nafSum_of_zero_above naf_s0 top.val htop (fun j h1 h2 => (hzero_above j h1 h2).2.2.1),
                nafPrefix_eq_nafSum_of_zero_above naf_s1 top.val htop (fun j h1 h2 => (hzero_above j h1 h2).2.2.2)] at hacc
            exact hacc
          obtain ⟨hax, hay, haz, _, _, haz0, hax_v, hay_v, _⟩ := hacc_tot
          step with Field.is_zero_spec acc.x hax as ⟨bx, hbx⟩
          by_cases hbx1 : bx = 1#u64
          · simp only [hbx1, ↓reduceIte]
            have hx0 : feVal acc.x = 0 := by
              by_contra hne
              rw [ite_eq_right hne, hbx1] at hbx; norm_num at hbx
            step with Field.ct_eq_spec acc.y acc.z hay haz as ⟨byz, hbyz⟩
            rw [decide_eq_true_eq, Prod.ext_iff, ← hax_v, ← hay_v, hx0, zero_div]
            simp only [true_and, div_eq_one_iff_eq haz0]
            constructor
            · intro h1
              by_contra hne
              rw [ite_eq_right hne, h1] at hbyz; norm_num at hbyz
            · intro heq
              rw [ite_eq_left heq] at hbyz
              exact UScalar.eq_of_val_eq hbyz
          · simp only [hbx1, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
            intro hpsi
            have hx0 : feVal acc.x = 0 := by
              have h1 := congrArg Prod.fst hpsi
              rw [← hax_v, div_eq_zero_iff] at h1
              exact h1.resolve_right haz0
            rw [ite_eq_left hx0] at hbx
            exact hbx1 (UScalar.eq_of_val_eq hbx)
    step with hloop0 as ⟨b, hb⟩
    rw [hb]
    change psi448 Q_total = (0, 1) ↔ _
    rw [hQ_total_eq, hss1_eq]
    have hc1_lt_n : wordsNat c1_abs.val < n448 := lt_trans hc1_lt (by unfold n448; decide)
    have hiff := half_gcd_verify_iff A R (leNat s.val) (leNat k.val) (wordsNat c0.val) (wordsNat c1_abs.val)
      c1_neg hc1_pos hc1_lt_n hrel
    rw [← hiff]
    constructor
    · intro h; exact ⟨R, hR_enc, h⟩
    · rintro ⟨R', hR'_enc, h⟩; rwa [hR_uniq R' hR'_enc] at h

/-! ## Section 5: Mid-level Ed448 API proofs (`mid::ed448`) -/

/-- Contract linking the runtime-dispatched `low::x86_64::curve448_ifma::*` wrappers
    (which dispatch to the verified portable `low::generic::curve448::*` or AVX-512 IFMA
    implementations) to the mathematical specifications proven above. -/
structure IfmaDispatchValid : Prop where
  ed448_base_mul_compress_spec : ∀ out scalar, leNat scalar.val < n448 →
    low.x86_64.curve448_ifma.ed448_base_mul_compress out scalar ⦃ res =>
      leNat res.val = ed448Encode (ed448Pow ed448B (leNat scalar.val)) ∧
      res.val = leBytesOf448 57 (ed448Encode (ed448Pow ed448B (leNat scalar.val))) ⦄
  ed448_base_mul_keypair_spec : ∀ scalar, leNat scalar.val < n448 →
    low.x86_64.curve448_ifma.ed448_base_mul_keypair scalar ⦃ res =>
      leNat res.1.val = ed448Encode (ed448Pow ed448B (leNat scalar.val)) ∧
      res.1.val = leBytesOf448 57 (ed448Encode (ed448Pow ed448B (leNat scalar.val))) ∧
      TwRepr res.2 (leNat scalar.val • B448) ⦄
  ed448_verify_vartime_spec : ∀ a_tw A, TwRepr a_tw A →
    ∀ r_bytes s k, leNat s.val < n448 → leNat k.val < n448 →
    low.x86_64.curve448_ifma.ed448_verify_vartime a_tw r_bytes s k ⦃ b =>
      b = true ↔ ∃ R : UntwPoint d448F,
        ed448Encode (ofUntwPoint R) = leNat r_bytes.val ∧
        4 • (leNat s.val • B448) = 4 • (R + leNat k.val • A) ⦄

/-- When runtime CPU dispatch takes the portable path (non-IFMA CPUs or `cfg(rind_portable)`),
    `IfmaDispatchValid` is discharged unconditionally by the Aeneas-verified portable proofs. -/
theorem IfmaDispatchValid_of_portable
    (h1 : low.x86_64.curve448_ifma.ed448_base_mul_compress = low.generic.curve448.ed448_base_mul_compress)
    (h2 : low.x86_64.curve448_ifma.ed448_base_mul_keypair = low.generic.curve448.ed448_base_mul_keypair)
    (h3 : low.x86_64.curve448_ifma.ed448_verify_vartime = low.generic.curve448.ed448_verify_vartime) :
    IfmaDispatchValid where
  ed448_base_mul_compress_spec := fun out scalar hs => h1 ▸ ed448_base_mul_compress_spec out scalar hs
  ed448_base_mul_keypair_spec := fun scalar hs => h2 ▸ ed448_base_mul_keypair_spec scalar hs
  ed448_verify_vartime_spec := fun a_tw A hA r_bytes s k hs hk =>
    h3 ▸ ed448_verify_vartime_spec a_tw A hA r_bytes s k hs hk

private theorem dom4_u8ToBytes : u8ToBytes mid.ed448.DOM4_PURE_EMPTY.val = ed448Dom4Pure := by
  unfold mid.ed448.DOM4_PURE_EMPTY; decide

private theorem squeeze_114_spec (M : List Byte) :
    mid.sha3.SqueezingSponge.squeeze (R := 136#usize) ⟨(31#u8).bv, M, 0⟩
      (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).1 ⦃ res =>
      res.2.val = bytesToU8 (shake256 M 114) ⦄ := by
  unfold mid.sha3.SqueezingSponge.squeeze
  have hlen : (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).1.length = 114 := rfl
  have hpad : (31#u8).bv = shakePad := rfl
  have h136 : (136#usize).val = 136 := rfl
  have hsponge_len : (sponge 136 shakePad M 114).length = 114 := by
    unfold sponge squeeze; simp
  have hch_len : ((sponge 136 shakePad M 114).map fun b => @UScalar.mk UScalarTy.U8 b).length = 114 := by
    simp [hsponge_len]
  have hle : ((sponge 136 shakePad M 114).map fun b => @UScalar.mk UScalarTy.U8 b).length ≤ Usize.max := by
    rw [hch_len]
    scalar_tac
  simp only [hlen, hpad, h136, Nat.zero_add, List.drop_zero]
  rw [dite_eq_left hle]
  simp only [WP.spec_ok]
  rfl

theorem shake256_114_1_spec (a : Slice U8) :
    mid.ed448.shake256_114_1 a ⦃ out =>
      out.val = bytesToU8 (shake256 (u8ToBytes a.val) 114) ⦄ := by
  unfold mid.ed448.shake256_114_1
  rcases hts : Array.to_slice_mut (Array.repeat 114#usize 0#u8) with ⟨s, back⟩
  simp only [mid.sha3.Sponge.new, mid.sha3.Sponge.absorb, mid.sha3.Sponge.finish,
    List.nil_append, hts, lift, bind_ok, uncurry]
  have hs_eq : s = (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).1 := by rw [hts]
  have hback : ∀ t : Slice U8, t.length = 114 → (back t).val = t.val := by
    intro t ht
    have : back = (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).2 := by rw [hts]
    rw [this]; simp [Array.to_slice_mut, Array.from_slice_val, ht]
  rw [hs_eq]
  change (do
    let (_, s1) ← mid.sha3.SqueezingSponge.squeeze (R := 136#usize) ⟨(31#u8).bv, u8ToBytes a.val, 0⟩
      (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).1
    ok (back s1)) ⦃ _ ⦄
  step with squeeze_114_spec (u8ToBytes a.val) as ⟨_, s1, hs1⟩
  have hsl : s1.length = 114 := by change s1.val.length = 114; rw [hs1]; unfold bytesToU8 shake256 sponge squeeze; simp
  rw [hback s1 hsl, hs1]

theorem shake256_114_dom2_spec (a b : Slice U8) :
    mid.ed448.shake256_114_dom2 a b ⦃ out =>
      out.val = bytesToU8 (shake256 (ed448Dom4Pure ++ u8ToBytes a.val ++ u8ToBytes b.val) 114) ⦄ := by
  unfold mid.ed448.shake256_114_dom2
  rcases hts : Array.to_slice_mut (Array.repeat 114#usize 0#u8) with ⟨s, back⟩
  simp only [mid.sha3.Sponge.new, mid.sha3.Sponge.absorb, mid.sha3.Sponge.finish,
    List.nil_append, hts, lift, bind_ok, uncurry, Array.val_to_slice]
  have hs_eq : s = (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).1 := by rw [hts]
  have hback : ∀ t : Slice U8, t.length = 114 → (back t).val = t.val := by
    intro t ht
    have : back = (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).2 := by rw [hts]
    rw [this]; simp [Array.to_slice_mut, Array.from_slice_val, ht]
  rw [hs_eq]
  change (do
    let (_, s2) ← mid.sha3.SqueezingSponge.squeeze (R := 136#usize)
      ⟨(31#u8).bv, u8ToBytes mid.ed448.DOM4_PURE_EMPTY.val ++ u8ToBytes a.val ++ u8ToBytes b.val, 0⟩
      (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).1
    ok (back s2)) ⦃ _ ⦄
  rw [dom4_u8ToBytes]
  step with squeeze_114_spec (ed448Dom4Pure ++ u8ToBytes a.val ++ u8ToBytes b.val) as ⟨_, s2, hs2⟩
  have hsl : s2.length = 114 := by change s2.val.length = 114; rw [hs2]; unfold bytesToU8 shake256 sponge squeeze; simp
  rw [hback s2 hsl, hs2]

theorem shake256_114_dom3_spec (a b c : Slice U8) :
    mid.ed448.shake256_114_dom3 a b c ⦃ out =>
      out.val = bytesToU8 (shake256 (ed448Dom4Pure ++ u8ToBytes a.val ++ u8ToBytes b.val ++ u8ToBytes c.val) 114) ⦄ := by
  unfold mid.ed448.shake256_114_dom3
  rcases hts : Array.to_slice_mut (Array.repeat 114#usize 0#u8) with ⟨s, back⟩
  simp only [mid.sha3.Sponge.new, mid.sha3.Sponge.absorb, mid.sha3.Sponge.finish,
    List.nil_append, hts, lift, bind_ok, uncurry, Array.val_to_slice]
  have hs_eq : s = (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).1 := by rw [hts]
  have hback : ∀ t : Slice U8, t.length = 114 → (back t).val = t.val := by
    intro t ht
    have : back = (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).2 := by rw [hts]
    rw [this]; simp [Array.to_slice_mut, Array.from_slice_val, ht]
  rw [hs_eq]
  change (do
    let (_, s2) ← mid.sha3.SqueezingSponge.squeeze (R := 136#usize)
      ⟨(31#u8).bv, u8ToBytes mid.ed448.DOM4_PURE_EMPTY.val ++ u8ToBytes a.val ++ u8ToBytes b.val ++ u8ToBytes c.val, 0⟩
      (Array.to_slice_mut (Array.repeat 114#usize 0#u8)).1
    ok (back s2)) ⦃ _ ⦄
  rw [dom4_u8ToBytes]
  step with squeeze_114_spec (ed448Dom4Pure ++ u8ToBytes a.val ++ u8ToBytes b.val ++ u8ToBytes c.val) as ⟨_, s2, hs2⟩
  have hsl : s2.length = 114 := by change s2.val.length = 114; rw [hs2]; unfold bytesToU8 shake256 sponge squeeze; simp
  rw [hback s2 hsl, hs2]

theorem clamped_scalar_from_expanded_spec (expanded : Array U8 114#usize) :
    mid.ed448.clamped_scalar_from_expanded expanded ⦃ out =>
      leNat out.val = curve448Clamp (leNat (expanded.val.take 56)) % n448 ∧
      leNat out.val < n448 ⦄ := by
  unfold mid.ed448.clamped_scalar_from_expanded
  rcases hts : Array.to_slice_mut (Array.repeat 56#usize 0#u8) with ⟨s, back⟩
  simp only [hts, lift, bind_ok, uncurry]
  have hslen : s.length = 56 := by
    have : s = (Array.to_slice_mut (Array.repeat 56#usize 0#u8)).1 := by rw [hts]
    rw [this]; simp [Slice.length, Array.to_slice_mut, Array.repeat]
  have hback : ∀ t : Slice U8, t.length = 56 → (back t).val = t.val := by
    intro t ht
    have : back = (Array.to_slice_mut (Array.repeat 56#usize 0#u8)).2 := by rw [hts]
    rw [this]; simp [Array.to_slice_mut, Array.from_slice_val, ht]
  step with slice_index_range_to_spec expanded 56#usize (by scalar_tac) as ⟨s1, hs1_val, hs1_len⟩
  step with copy_from_slice_spec core.marker.CopyU8 s s1 (by omega) as ⟨s2, hs2⟩
  set a1 := back s2
  have ha1_val : a1.val = expanded.val.take 56 := by
    rw [hback s2 (by rw [hs2]; exact hs1_len), hs2, hs1_val]
  step as ⟨i0, hi0⟩; step as ⟨a2, ha2⟩; step as ⟨i55, hi55⟩; step as ⟨a3, ha3⟩
  have ha1_len : a1.val.length = 56 := a1.property
  have h0_eq : i0 = a1.val[0]! := by rw [hi0, ← getElem!_pos a1.val 0 (by omega)]
  have h55_eq : i55 = a1.val[55]! := by
    rw [hi55, ← getElem!_pos a2.val 55 (by rw [a2.property]; scalar_tac), ha2, Std.Array.set_val_eq,
        getElem!_pos _ 55 (by simp [ha1_len]), List.getElem_set_ne (by scalar_tac),
        ← getElem!_pos a1.val 55 (by omega)]
  have ha3_le : leNat a3.val = curve448Clamp (leNat (expanded.val.take 56)) := by
    rw [ha3, Std.Array.set_val_eq, ha2, Std.Array.set_val_eq, h0_eq, h55_eq,
        show (0#usize).val = 0 by rfl, show (55#usize).val = 55 by rfl,
        clamp_bytes56_leNat a1, ha1_val]
  step with scalar_reduce_u448_spec a3 as ⟨out, hout_mod, hout_lt⟩
  exact ⟨by rw [hout_mod, ha3_le], hout_lt⟩

/-- Invariant satisfied by a `mid::ed448::SigningKey` constructed from `seed`. -/
def SigningKeyValid (sk : mid.ed448.SigningKey) (seed : Array U8 57#usize) : Prop :=
  sk.seed = seed ∧
  sk.expanded.val = bytesToU8 (shake256 (u8ToBytes seed.val) 114) ∧
  sk.verifying_key.bytes.val = ed448PublicKey seed.val ∧
  TwRepr sk.verifying_key.point ((ed448Scalar seed.val % n448) • B448)

theorem SigningKey.from_seed_spec (hD : IfmaDispatchValid) (seed : Array U8 57#usize) :
    mid.ed448.SigningKey.from_seed seed ⦃ sk => SigningKeyValid sk seed ⦄ := by
  unfold mid.ed448.SigningKey.from_seed
  simp only [low.ct.into_secret, low.ct.into_public, lift, bind_ok]
  step with shake256_114_1_spec seed.to_slice as ⟨expanded, hexp⟩
  rw [Array.val_to_slice] at hexp
  step with clamped_scalar_from_expanded_spec expanded as ⟨a, ha_eq, ha_lt⟩
  have ha_scalar : leNat a.val = ed448Scalar seed.val % n448 := by
    rw [ha_eq, hexp]
    unfold ed448Scalar bytesToU8
    rw [← List.map_take]
  step with hD.ed448_base_mul_keypair_spec a ha_lt as ⟨pub_bytes, pt, _, hpub_bytes, hpt⟩
  refine ⟨rfl, hexp, ?_, ha_scalar ▸ hpt⟩
  rw [hpub_bytes, ha_scalar]
  unfold ed448PublicKey
  have hpow : ed448Pow ed448B (ed448Scalar seed.val % n448) = ed448Pow ed448B (ed448Scalar seed.val) := by
    rw [← ofUntwPoint_B448, ed448Pow_ofUntwPoint, ed448Pow_ofUntwPoint,
        smul_mod_n448_B448 _ _ (Nat.mod_mod _ _)]
  rw [hpow]

theorem SigningKey.sign_spec (hD : IfmaDispatchValid)
    (sk : mid.ed448.SigningKey) (seed : Array U8 57#usize) (hsk : SigningKeyValid sk seed)
    (msg : Slice U8) :
    mid.ed448.SigningKey.sign sk msg ⦃ sig => sig.val = ed448Sign seed.val msg.val ⦄ := by
  obtain ⟨_, hexp, hvk_bytes, _⟩ := hsk
  unfold mid.ed448.SigningKey.sign
  simp only [low.ct.into_public, lift, bind_ok]
  step with clamped_scalar_from_expanded_spec sk.expanded as ⟨a, ha_eq, ha_lt⟩
  have ha_scalar : leNat a.val = ed448Scalar seed.val % n448 := by
    rw [ha_eq, hexp]; unfold ed448Scalar bytesToU8; rw [← List.map_take]
  step with slice_index_range_spec sk.expanded 57#usize 114#usize (by scalar_tac) (by scalar_tac)
    as ⟨pref, hpref_val, _⟩
  step with shake256_114_dom2_spec pref msg as ⟨r_hash, hr_hash⟩
  step with scalar_reduce_wide_114_spec r_hash as ⟨r, hr_mod, hr_lt⟩
  have hpref_bytes : u8ToBytes pref.val = (shake256 (u8ToBytes seed.val) 114).drop 57 := by
    rw [hpref_val, List.slice, hexp,
        List.take_of_length_le (by unfold bytesToU8 shake256 sponge squeeze; simp)]
    have hid : ∀ bs : List Byte, u8ToBytes (bytesToU8 bs) = bs := fun bs => by
      induction bs with
      | nil => rfl
      | cons b tl ih => simp only [bytesToU8, u8ToBytes, List.map_cons]; exact congrArg (b :: ·) ih
    rw [show u8ToBytes ((bytesToU8 (shake256 (u8ToBytes seed.val) 114)).drop 57) =
        (u8ToBytes (bytesToU8 (shake256 (u8ToBytes seed.val) 114))).drop 57 by
      unfold u8ToBytes; rw [List.map_drop], hid]
  have hr_spec : leNat r.val =
      leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ (shake256 (u8ToBytes seed.val) 114).drop 57 ++ u8ToBytes msg.val) 114)) % n448 := by
    rw [hr_mod, hr_hash, hpref_bytes]
  step with hD.ed448_base_mul_compress_spec (Array.repeat 57#usize 0#u8) r hr_lt as ⟨sig_r, _, hsig_r_bytes⟩
  step with shake256_114_dom3_spec sig_r.to_slice sk.verifying_key.bytes.to_slice msg as ⟨k_hash, hk_hash⟩
  step with scalar_reduce_wide_114_spec k_hash as ⟨k, hk_mod, hk_lt⟩
  step with scalar_madd_spec k a r as ⟨s2, hs2_mod, hs2_lt⟩
  step with array_index_mut_range_spec (Array.repeat 114#usize 0#u8) 0#usize 57#usize (by scalar_tac) (by scalar_tac)
    as ⟨s3, back0, hs3_len, hback0⟩
  step with copy_from_slice_spec core.marker.CopyU8 s3 sig_r.to_slice (by simp [hs3_len, sig_r.property]) as ⟨s5, hs5⟩
  set sig1 := back0 s5
  have hsigr_len : sig_r.val.length = 57 := sig_r.property
  have hs2_len : s2.val.length = 56 := s2.property
  have hsig1_val : sig1.val = sig_r.val ++ List.replicate 57 0#u8 := by
    have h1 := hback0 s5 (by rw [hs5]; simp [sig_r.property])
    rw [h1, hs5, Array.val_to_slice, show (Array.repeat 114#usize 0#u8).val = List.replicate 114 0#u8 by rfl]
    simp
  step with array_index_mut_range_spec sig1 57#usize 113#usize (by scalar_tac) (by scalar_tac)
    as ⟨s6, back1, hs6_len, hback1⟩
  step with copy_from_slice_spec core.marker.CopyU8 s6 s2.to_slice (by simp [hs6_len, s2.property]) as ⟨s8, hs8⟩
  set sig2 := back1 s8
  have hsig2_val : sig2.val = sig_r.val ++ s2.val ++ [0#u8] := by
    have h1 := hback1 s8 (by rw [hs8]; simp [s2.property])
    rw [h1, hs8, Array.val_to_slice, hsig1_val]
    have htk : (sig_r.val ++ List.replicate 57 0#u8).take 57 = sig_r.val :=
      List.take_left' hsigr_len
    have hdr : (sig_r.val ++ List.replicate 57 0#u8).drop 113 = [0#u8] := by
      rw [List.drop_append, hsigr_len, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_replicate]
      rfl
    rw [htk, hdr]
  step as ⟨sig3, hsig3⟩
  have hsig3_val : sig3.val = sig_r.val ++ (s2.val ++ [0#u8]) := by
    rw [hsig3, Std.Array.set_val_eq, show (113#usize).val = 113 by rfl, hsig2_val]
    have hlen113 : (sig_r.val ++ s2.val).length = 113 := by simp [hsigr_len, hs2_len]
    rw [List.append_assoc]
    apply List.ext_getElem (by simp [hsigr_len, hs2_len])
    intro i hi1 hi2
    by_cases h113 : i = 113
    · subst h113
      rw [List.getElem_set_self, List.getElem_append_right (by omega),
          List.getElem_append_right (by omega)]
      simp [hsigr_len, hs2_len]
    · rw [List.getElem_set_ne (Ne.symm h113)]
  rw [hsig3_val]
  unfold ed448Sign
  dsimp only
  have hR_eq : sig_r.val = leBytesOf448 57 (ed448Encode (ed448Pow ed448B
      (leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ (shake256 (u8ToBytes seed.val) 114).drop 57 ++ u8ToBytes msg.val) 114)) % n448))) := by
    rw [hsig_r_bytes, hr_spec]
  rw [hR_eq]
  congr 1
  have hs57_le : leNat (s2.val ++ [0#u8]) =
      (leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ u8ToBytes (leBytesOf448 57 (ed448Encode (ed448Pow ed448B
        (leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ (shake256 (u8ToBytes seed.val) 114).drop 57 ++ u8ToBytes msg.val) 114)) % n448)))) ++
        u8ToBytes (ed448PublicKey seed.val) ++ u8ToBytes msg.val) 114)) % n448 * ed448Scalar seed.val +
        leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ (shake256 (u8ToBytes seed.val) 114).drop 57 ++ u8ToBytes msg.val) 114)) % n448) % n448 := by
    rw [leNat_append, leNat_cons, leNat_nil, mul_zero, add_zero, show (0#u8).val = 0 by rfl, mul_zero, add_zero,
        hs2_mod, ha_scalar, hk_mod, hk_hash, Array.val_to_slice, Array.val_to_slice, hR_eq, hvk_bytes, hr_spec]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  exact leBytesOf448_eq_of_leNat (s2.val ++ [0#u8]) 57 _ (by simp [hs2_len]) hs57_le

theorem VerifyingKey.from_bytes_spec (bytes : Slice U8) :
    mid.ed448.VerifyingKey.from_bytes bytes ⦃ res =>
      (∀ vk, res = .Ok vk →
        vk.bytes.val = bytes.val ∧
        ∃ P : UntwPoint d448F, TwRepr vk.point P ∧
          ed448Encode (ofUntwPoint P) = leNat bytes.val ∧ 4 • P ≠ 0) ∧
      (∀ e, res = .Err e →
        bytes.val.length ≠ 57 ∨ ¬ ed448ValidEncode (leNat bytes.val) ∨
        ∃ P : UntwPoint d448F, ed448Encode (ofUntwPoint P) = leNat bytes.val ∧ 4 • P = 0) ⦄ := by
  unfold mid.ed448.VerifyingKey.from_bytes
  step with core.array.TryFromArrayCopySlice.try_from.step 57#usize core.marker.CopyU8 bytes as ⟨r, hr⟩
  cases r with
  | Ok arr =>
    obtain ⟨harr_val, _⟩ := hr
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with ed448_decode_public_key_spec arr as ⟨o, hsome, hnone⟩
    cases o with
    | none =>
      simp only [core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, bind_tc_ok, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), fun _ _ => Or.inr ?_⟩
      simpa [harr_val] using hnone rfl
    | some tw =>
      simp only [core.option.Option.ok_or, bind_ok, WP.spec_ok]
      refine ⟨fun vk h => ?_, fun _ h => by cases h⟩
      injection h with hvk; subst hvk
      obtain ⟨P, htw, hP_enc, h4ne⟩ := hsome tw rfl
      exact ⟨harr_val, P, htw, harr_val ▸ hP_enc, h4ne⟩
  | Err e =>
    have hlen : bytes.val.length ≠ 57 := hr
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      mid.ed448.VerifyingKey.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorKeyFormatError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, bind_tc_ok, WP.spec_ok]
    exact ⟨fun _ h => (by cases h), fun _ _ => Or.inl hlen⟩

theorem VerifyingKey.verify_spec (hD : IfmaDispatchValid)
    (vk : mid.ed448.VerifyingKey) (A : UntwPoint d448F) (hA : TwRepr vk.point A)
    (sig : Array U8 114#usize) (msg : Slice U8) :
    mid.ed448.VerifyingKey.verify vk sig msg ⦃ res =>
      res = .Ok () ↔ ed448Verifies (ofUntwPoint A) vk.bytes.val msg.val sig.val ⦄ := by
  unfold mid.ed448.VerifyingKey.verify
  rcases hts0 : Array.to_slice_mut (Array.repeat 57#usize 0#u8) with ⟨s0, back0⟩
  simp only [hts0, lift, bind_ok, uncurry]
  have hs0_len : s0.length = 57 := by
    have : s0 = (Array.to_slice_mut (Array.repeat 57#usize 0#u8)).1 := by rw [hts0]
    rw [this]; simp [Slice.length, Array.to_slice_mut, Array.repeat]
  have hback0 : ∀ t : Slice U8, t.length = 57 → (back0 t).val = t.val := by
    intro t ht
    have : back0 = (Array.to_slice_mut (Array.repeat 57#usize 0#u8)).2 := by rw [hts0]
    rw [this]; simp [Array.to_slice_mut, Array.from_slice_val, ht]
  step with slice_index_range_spec sig 0#usize 57#usize (by scalar_tac) (by scalar_tac) as ⟨s1, hs1_val, hs1_len⟩
  step with copy_from_slice_spec core.marker.CopyU8 s0 s1 (by omega) as ⟨s2, hs2⟩
  step with slice_index_range_spec sig 57#usize 114#usize (by scalar_tac) (by scalar_tac) as ⟨s4, hs4_val, hs4_len⟩
  step with copy_from_slice_spec core.marker.CopyU8 s0 s4 (by omega) as ⟨s5, hs5⟩
  set r_bytes1 := back0 s2
  set s_bytes1 := back0 s5
  have hr_val : r_bytes1.val = sig.val.take 57 := by
    rw [hback0 s2 (by rw [hs2]; exact hs1_len), hs2, hs1_val, List.slice]; simp
  have hs_val : s_bytes1.val = sig.val.drop 57 := by
    rw [hback0 s5 (by rw [hs5]; exact hs4_len), hs5, hs4_val, List.slice,
        List.take_of_length_le (by simp [sig.property])]
  step with scalar_is_canonical_spec s_bytes1 as ⟨b, hb⟩
  cases hb_v : b
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, reduceCtorEq, false_iff]
    intro hver
    have hlt : leNat s_bytes1.val < n448 := by rw [hs_val]; exact hver.2.1
    rw [hb_v, decide_eq_true hlt] at hb; simp at hb
  · simp only [↓reduceIte]
    have hs_lt : leNat s_bytes1.val < n448 := by
      rw [hb_v] at hb; exact of_decide_eq_true hb.symm
    rcases hts2 : Array.to_slice_mut (Array.repeat 56#usize 0#u8) with ⟨s6, back2⟩
    have hs6_len : s6.length = 56 := by
      have : s6 = (Array.to_slice_mut (Array.repeat 56#usize 0#u8)).1 := by rw [hts2]
      rw [this]; simp [Slice.length, Array.to_slice_mut, Array.repeat]
    have hback2 : ∀ t : Slice U8, t.length = 56 → (back2 t).val = t.val := by
      intro t ht
      have : back2 = (Array.to_slice_mut (Array.repeat 56#usize 0#u8)).2 := by rw [hts2]
      rw [this]; simp [Array.to_slice_mut, Array.from_slice_val, ht]
    step with slice_index_range_spec s_bytes1 0#usize 56#usize (by scalar_tac) (by scalar_tac) as ⟨s7, hs7_val, hs7_len⟩
    step with copy_from_slice_spec core.marker.CopyU8 s6 s7 (by omega) as ⟨s8, hs8⟩
    set s561 := back2 s8
    have hs56_val : s561.val = s_bytes1.val.take 56 := by
      rw [hback2 s8 (by rw [hs8]; exact hs7_len), hs8, hs7_val, List.slice]; simp; rfl
    have hs56_le : leNat s561.val = leNat s_bytes1.val := by
      have hsp := leNat_split_57 s_bytes1.val s_bytes1.property
      have hlt448 : leNat s_bytes1.val < 2 ^ 448 := lt_trans hs_lt (lt_trans n448_lt_pow446 (by norm_num))
      have hb56 : s_bytes1.val[56]!.val = 0 := by omega
      rw [hs56_val]; omega
    step with shake256_114_dom3_spec r_bytes1.to_slice vk.bytes.to_slice msg as ⟨k_hash, hk_hash⟩
    step with scalar_reduce_wide_114_spec k_hash as ⟨k, hk_mod, hk_lt⟩
    step with hD.ed448_verify_vartime_spec vk.point A hA r_bytes1 s561 k (hs56_le ▸ hs_lt) hk_lt as ⟨b1, hb1⟩
    have hiff_ver :
        (∃ R : UntwPoint d448F, ed448Encode (ofUntwPoint R) = leNat r_bytes1.val ∧
          4 • (leNat s561.val • B448) = 4 • (R + leNat k.val • A)) ↔
        ed448Verifies (ofUntwPoint A) vk.bytes.val msg.val sig.val := by
      unfold ed448Verifies
      have hsig_len : sig.val.length = 114 := sig.property
      have hk_eq : leNat k.val =
          leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ u8ToBytes (sig.val.take 57) ++ u8ToBytes vk.bytes.val ++ u8ToBytes msg.val) 114)) % n448 := by
        rw [hk_mod, hk_hash, Array.val_to_slice, Array.val_to_slice, hr_val]
      constructor
      · rintro ⟨R, hR_enc, h4eq⟩
        refine ⟨hsig_len, hs_val ▸ hs_lt, ofUntwPoint R, ed448OnCurve_ofUntwPoint R, hr_val ▸ hR_enc, ?_⟩
        dsimp only
        rw [← hk_eq, ← hs_val, ← hs56_le, ← ofUntwPoint_B448,
            ed448Pow_ofUntwPoint, ed448Pow_ofUntwPoint, ed448Pow_ofUntwPoint,
            ed448Add_ofUntwPoint, ed448Pow_ofUntwPoint, h4eq]
      · rintro ⟨_, _, R_pt, hR_curve, hR_enc, h4eq⟩
        let R : UntwPoint d448F := toUntwPoint R_pt hR_curve
        refine ⟨R, ?_, ?_⟩
        · rw [ofUntwPoint_toUntwPoint, hr_val]; exact hR_enc
        · dsimp only at h4eq
          rw [← hk_eq, ← hs_val, ← hs56_le, ← ofUntwPoint_B448, ← ofUntwPoint_toUntwPoint R_pt hR_curve,
              ed448Pow_ofUntwPoint, ed448Pow_ofUntwPoint, ed448Pow_ofUntwPoint,
              ed448Add_ofUntwPoint, ed448Pow_ofUntwPoint] at h4eq
          have h1 := congrArg Prod.fst h4eq
          have h2 := congrArg Prod.snd h4eq
          simp only [ofUntwPoint, Nat.cast_inj] at h1 h2
          exact Subtype.ext (Prod.ext (ZMod.val_injective p448 h1) (ZMod.val_injective p448 h2))
    cases hb1_v : b1
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, reduceCtorEq, false_iff]
      intro hver; exact (by rw [hb1_v] at hb1; exact hb1.mpr (hiff_ver.mpr hver) : false = true) |> Bool.noConfusion
    · simp only [↓reduceIte, WP.spec_ok, true_iff]
      exact hiff_ver.mp (hb1.mp hb1_v)

end rind.x86_64.curve448.Points
