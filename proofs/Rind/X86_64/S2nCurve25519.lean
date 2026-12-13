module
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.S2nBignum
public import Rind.X86_64.Generated.S2nCurve25519
public import Rind.X86_64.VgCurve25519
public import Rind.X86_64.AvxIfmaCurve25519
public import Rind.Ed25519
public import Rind.SpecTest.Ed25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curve25519

/-!
# s2n-bignum's Curve25519 and Ed25519 contracts on x86_64
-/

namespace rind.x86_64

/-! ### s2n-bignum's projective coordinates and `Rind.Ed25519`'s

The generated axioms state edwards25519's projective coordinates as HOL Light
defines them, `edProjectiveXyz` and `edExprojectiveXyzw`, by division in the
field; the hand-written statements, as `Projective` and `ExProjective`, by
congruences of the words. These agree for a point on the curve. -/

section Projective

local notation "F" => ZMod p25519

instance : Fact (Nat.Prime p25519) := ⟨p25519_prime⟩

/-- A number below p as an element of the field, read back. -/
theorem ed_val_cast {x : Int} (h0 : 0 ≤ x) (h : x < p25519) : (((x : F).val : Nat) : Int) = x := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h]

theorem ed_cast_ne {Z : Nat} (h : Z < p25519) (h0 : Z ≠ 0) : (Z : F) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd h)

/-- `X / Z` is `x`, for `x` and `Z` in [0, p) and `Z` nonzero, exactly when
`X ≡ x Z`. -/
theorem ed_div_iff {X Z : Nat} {x : Int} (hZ : Z < p25519) (hZ0 : Z ≠ 0) (hx0 : 0 ≤ x) (hx : x < p25519) :
    ((((X : F) * (Z : F)⁻¹).val : Nat) : Int) = x ↔ (X : Int) ≡ x * Z [ZMOD p25519] := by
  have hz := ed_cast_ne hZ hZ0
  rw [← div_eq_mul_inv, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  constructor
  · intro h
    have h' := congrArg (fun i : Int => (i : F)) h
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h'
    rw [← h', div_mul_cancel₀ _ hz]
  · intro h
    rw [h, mul_div_cancel_right₀ _ hz]
    exact ed_val_cast hx0 hx

/-- Four coordinates of `q` as `bignum_quadruple_from_memory (q,4)` reads
them. -/
abbrev edQuad (q : List U64) : Nat × Nat × Nat × Nat :=
  (wordsNat (q.take 4), wordsNat ((q.drop 4).take 4), wordsNat ((q.drop 8).take 4), wordsNat ((q.drop 12).take 4))

/-- Three coordinates of `q` as `bignum_triple_from_memory (q,4)` reads
them. -/
abbrev edTriple (q : List U64) : Nat × Nat × Nat :=
  (wordsNat (q.take 4), wordsNat ((q.drop 4).take 4), wordsNat ((q.drop 8).take 4))

/-- A point's coordinates lie in [0, p), as those of a point on the curve
and of every sum do. -/
abbrev EdRange (P : EdPoint) : Prop := 0 ≤ P.1 ∧ P.1 < p25519 ∧ 0 ≤ P.2 ∧ P.2 < p25519

theorem EdRange.of_onCurve {P : EdPoint} (h : edOnCurve P) : EdRange P :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem edMul_range (P Q : EdPoint) : EdRange (edMul P Q) :=
  ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _), Int.natCast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩

theorem projective_xyz {P : EdPoint} (hP : EdRange P) {q : List U64} :
    Projective P q ↔ edProjectiveXyz P (edTriple q) := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  unfold Projective edProjectiveXyz
  constructor
  · rintro ⟨hx, hy, hz, hz0, ex, ey⟩
    exact ⟨h1, h2, h3, h4, hx, hy, hz, hz0, (ed_div_iff hz hz0 h1 h2).2 ex, (ed_div_iff hz hz0 h3 h4).2 ey⟩
  · rintro ⟨-, -, -, -, hx, hy, hz, hz0, ex, ey⟩
    exact ⟨hx, hy, hz, hz0, (ed_div_iff hz hz0 h1 h2).1 ex, (ed_div_iff hz hz0 h3 h4).1 ey⟩

/-- With `X ≡ x Z` and `Y ≡ y Z`, `W / Z` is `x y` exactly when `W Z ≡ X Y`. -/
theorem ed_w_iff {X Y Z W : Nat} {x y : Int} (hZ : Z < p25519) (hZ0 : Z ≠ 0)
    (ex : (X : Int) ≡ x * Z [ZMOD p25519]) (ey : (Y : Int) ≡ y * Z [ZMOD p25519]) :
    ((((W : F) * (Z : F)⁻¹).val : Nat) : Int) = ((((x * y : Int) : F).val : Nat) : Int) ↔
      (W : Int) * Z ≡ (X : Int) * Y [ZMOD p25519] := by
  have hz := ed_cast_ne hZ hZ0
  rw [← div_eq_mul_inv]
  rw [← ZMod.intCast_eq_intCast_iff] at ex ey ⊢
  push_cast at ex ey ⊢
  rw [Int.natCast_inj, (ZMod.val_injective _).eq_iff, ex, ey, div_eq_iff hz]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_right_cancel₀ hz
    rw [h]
    ring

theorem exProjective_xyzw {P : EdPoint} (hP : EdRange P) {q : List U64} :
    ExProjective P q ↔ edExprojectiveXyzw P (edQuad q) := by
  unfold ExProjective edExprojectiveXyzw
  constructor
  · rintro ⟨hpr, hw, ew⟩
    refine ⟨(projective_xyz hP).1 hpr, hw, ?_⟩
    obtain ⟨-, -, hz, hz0, ex, ey⟩ := hpr
    exact (ed_w_iff hz hz0 ex ey).2 ew
  · rintro ⟨hpr, hw, ew⟩
    have hpr' : Projective P q := (projective_xyz hP).2 hpr
    refine ⟨hpr', hw, ?_⟩
    obtain ⟨-, -, hz, hz0, ex, ey⟩ := hpr'
    exact (ed_w_iff hz hz0 ex ey).1 ew

end Projective

/-- `CURVE25519_X25519_SUBROUTINE_CORRECT`, from `curve25519_x25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem curve25519_x25519_spec (res scalar point : Std.Array U64 4#usize) :
    low.x86_64.curve25519_x25519.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) (wordsNat point.val) ⦄ :=
  curve25519_x25519_spec_generated res scalar point

/-- `CURVE25519_X25519_ALT_SUBROUTINE_CORRECT`, from `curve25519_x25519_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem curve25519_x25519_alt_spec (res scalar point : Std.Array U64 4#usize) :
    low.x86_64.curve25519_x25519_alt.curve25519_x25519_alt res scalar point ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) (wordsNat point.val) ⦄ :=
  curve25519_x25519_alt_spec_generated res scalar point

/-- `CURVE25519_X25519BASE_SUBROUTINE_CORRECT`, from `curve25519_x25519base_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem curve25519_x25519base_spec (res scalar : Std.Array U64 4#usize) :
    low.x86_64.curve25519_x25519base.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) 9 ⦄ :=
  curve25519_x25519base_spec_generated res scalar

/-- `CURVE25519_X25519BASE_ALT_SUBROUTINE_CORRECT`, from `curve25519_x25519base_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem curve25519_x25519base_alt_spec (res scalar : Std.Array U64 4#usize) :
    low.x86_64.curve25519_x25519base_alt.curve25519_x25519base_alt res scalar ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) 9 ⦄ :=
  curve25519_x25519base_alt_spec_generated res scalar

/-! ### Ed25519 -/

/-- `EDWARDS25519_DECODE_SUBROUTINE_CORRECT`, whose 0 for a valid
encoding the wrapper returns as `true`, from `edwards25519_decode_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_decode_spec (z : Std.Array U64 8#usize) (c : Std.Array U8 32#usize) :
    low.x86_64.edwards25519_decode.edwards25519_decode z c ⦃ r =>
      (r.1 = true ↔ edValidEncode (leNat c.val)) ∧
        (edValidEncode (leNat c.val) → pairNat r.2.val = edModEncodePair (edDecode (leNat c.val))) ⦄ :=
  WP.spec_mono (edwards25519_decode_spec_generated z c) fun r ⟨h1, h2⟩ =>
    ⟨by by_cases e : edValidEncode (leNat c.val) <;> simp_all, h2⟩

/-- `EDWARDS25519_SCALARMULBASE_SUBROUTINE_CORRECT`, whose `tables`
preconditions hold because rind links s2n-bignum's constant table, which the
routine addresses PC-relative,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/edwards25519_scalarmulbase.ml#L5312 -/
@[step]
theorem edwards25519_scalarmulbase_spec (res : Std.Array U64 8#usize)
    (scalar : Std.Array U64 4#usize) :
    low.x86_64.edwards25519_scalarmulbase.edwards25519_scalarmulbase res scalar ⦃ r =>
      pairNat r.val = edModEncodePair (edPow edB (wordsNat scalar.val)) ⦄ :=
  edwards25519_scalarmulbase_spec_generated res scalar

/-- `BIGNUM_MADD_N25519_SUBROUTINE_CORRECT`, from `bignum_madd_n25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_madd_n25519_spec (z x y c : Std.Array U64 4#usize) :
    low.x86_64.bignum_madd_n25519.bignum_madd_n25519 z x y c ⦃ r =>
      wordsNat r.val = (wordsNat x.val * wordsNat y.val + wordsNat c.val) % n25519 ⦄ :=
  bignum_madd_n25519_spec_generated z x y c

/-- `EDWARDS25519_DECODE_ALT_SUBROUTINE_CORRECT`, whose 0 for a valid
encoding the wrapper returns as `true`, from `edwards25519_decode_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_decode_alt_spec (z : Std.Array U64 8#usize) (c : Std.Array U8 32#usize) :
    low.x86_64.edwards25519_decode_alt.edwards25519_decode_alt z c ⦃ r =>
      (r.1 = true ↔ edValidEncode (leNat c.val)) ∧
        (edValidEncode (leNat c.val) → pairNat r.2.val = edModEncodePair (edDecode (leNat c.val))) ⦄ :=
  WP.spec_mono (edwards25519_decode_alt_spec_generated z c) fun r ⟨h1, h2⟩ =>
    ⟨by by_cases e : edValidEncode (leNat c.val) <;> simp_all, h2⟩

/-- `EDWARDS25519_SCALARMULBASE_ALT_SUBROUTINE_CORRECT`, whose `tables`
preconditions hold because rind links s2n-bignum's constant table, which the
routine addresses PC-relative,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/edwards25519_scalarmulbase_alt.ml#L5418 -/
@[step]
theorem edwards25519_scalarmulbase_alt_spec (res : Std.Array U64 8#usize)
    (scalar : Std.Array U64 4#usize) :
    low.x86_64.edwards25519_scalarmulbase_alt.edwards25519_scalarmulbase_alt res scalar ⦃ r =>
      pairNat r.val = edModEncodePair (edPow edB (wordsNat scalar.val)) ⦄ :=
  edwards25519_scalarmulbase_alt_spec_generated res scalar

/-- `BIGNUM_MADD_N25519_ALT_SUBROUTINE_CORRECT`, from `bignum_madd_n25519_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_madd_n25519_alt_spec (z x y c : Std.Array U64 4#usize) :
    low.x86_64.bignum_madd_n25519_alt.bignum_madd_n25519_alt z x y c ⦃ r =>
      wordsNat r.val = (wordsNat x.val * wordsNat y.val + wordsNat c.val) % n25519 ⦄ :=
  bignum_madd_n25519_alt_spec_generated z x y c

/-- `BIGNUM_MOD_N25519_SUBROUTINE_CORRECT`, for the slice's length as `k`, from `bignum_mod_n25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mod_n25519_spec (z : Std.Array U64 4#usize) (x : Slice U64) :
    low.x86_64.bignum_mod_n25519.bignum_mod_n25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n25519 ⦄ :=
  bignum_mod_n25519_spec_generated z x

/-- `BIGNUM_ADD_P25519_SUBROUTINE_CORRECT`, from `bignum_add_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_add_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_add_p25519.bignum_add_p25519 z x y ⦃ r =>
      wordsNat x.val < p25519 → wordsNat y.val < p25519 →
      wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p25519 ⦄ :=
  WP.spec_mono (bignum_add_p25519_spec_generated z x y) fun r h => by simp_all

/-- `BIGNUM_SUB_P25519_SUBROUTINE_CORRECT`, from `bignum_sub_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_sub_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_sub_p25519.bignum_sub_p25519 z x y ⦃ r =>
      wordsNat x.val < p25519 → wordsNat y.val < p25519 →
      (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % p25519 ⦄ :=
  WP.spec_mono (bignum_sub_p25519_spec_generated z x y) fun r h => by simp_all

/-- `BIGNUM_SQR_P25519_SUBROUTINE_CORRECT`, from `bignum_sqr_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_sqr_p25519_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_sqr_p25519.bignum_sqr_p25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val ^ 2 % p25519 ⦄ :=
  bignum_sqr_p25519_spec_generated z x

/-- `BIGNUM_SQR_P25519_ALT_SUBROUTINE_CORRECT`, from `bignum_sqr_p25519_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_sqr_p25519_alt_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_sqr_p25519_alt.bignum_sqr_p25519_alt z x ⦃ r =>
      wordsNat r.val = wordsNat x.val ^ 2 % p25519 ⦄ :=
  bignum_sqr_p25519_alt_spec_generated z x

/-- `BIGNUM_NEG_P25519_SUBROUTINE_CORRECT`, from `bignum_neg_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_neg_p25519_spec (z x : Std.Array U64 4#usize) :
    low.x86_64.bignum_neg_p25519.bignum_neg_p25519 z x ⦃ r =>
      wordsNat x.val ≤ p25519 → wordsNat r.val = (p25519 - wordsNat x.val) % p25519 ⦄ :=
  bignum_neg_p25519_spec_generated z x

/-- `BIGNUM_MUL_P25519_SUBROUTINE_CORRECT`, from `bignum_mul_p25519_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mul_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_mul_p25519.bignum_mul_p25519 z x y ⦃ r =>
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p25519 ⦄ :=
  bignum_mul_p25519_spec_generated z x y

/-- `BIGNUM_MUL_P25519_ALT_SUBROUTINE_CORRECT`, from `bignum_mul_p25519_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mul_p25519_alt_spec (z x y : Std.Array U64 4#usize) :
    low.x86_64.bignum_mul_p25519_alt.bignum_mul_p25519_alt z x y ⦃ r =>
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p25519 ⦄ :=
  bignum_mul_p25519_alt_spec_generated z x y

/-- `EDWARDS25519_EPADD_SUBROUTINE_CORRECT`, from `edwards25519_epadd_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_epadd_spec (p3 p1 p2 : Std.Array U64 16#usize) :
    low.x86_64.edwards25519_epadd.edwards25519_epadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, edOnCurve P1 → edOnCurve P2 → ExProjective P1 p1.val → ExProjective P2 p2.val →
        ExProjective (edMul P1 P2) r.val ⦄ :=
  WP.spec_mono (edwards25519_epadd_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 h3 h4 =>
    (exProjective_xyzw (edMul_range P1 P2)).2 (h P1 P2
      ⟨h1, h2, (exProjective_xyzw (.of_onCurve h1)).1 h3, (exProjective_xyzw (.of_onCurve h2)).1 h4⟩)

/-- `EDWARDS25519_EPADD_ALT_SUBROUTINE_CORRECT`, from `edwards25519_epadd_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_epadd_alt_spec (p3 p1 p2 : Std.Array U64 16#usize) :
    low.x86_64.edwards25519_epadd_alt.edwards25519_epadd_alt p3 p1 p2 ⦃ r =>
      ∀ P1 P2, edOnCurve P1 → edOnCurve P2 → ExProjective P1 p1.val → ExProjective P2 p2.val →
        ExProjective (edMul P1 P2) r.val ⦄ :=
  WP.spec_mono (edwards25519_epadd_alt_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 h3 h4 =>
    (exProjective_xyzw (edMul_range P1 P2)).2 (h P1 P2
      ⟨h1, h2, (exProjective_xyzw (.of_onCurve h1)).1 h3, (exProjective_xyzw (.of_onCurve h2)).1 h4⟩)

/-- `EDWARDS25519_EPDOUBLE_SUBROUTINE_CORRECT`, from `edwards25519_epdouble_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_epdouble_spec (p3 : Std.Array U64 16#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.edwards25519_epdouble.edwards25519_epdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → ExProjective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_epdouble_spec_generated p3 p1) fun _ h P1 h1 h2 =>
    (exProjective_xyzw (edMul_range P1 P1)).2 (h P1 ⟨h1, (projective_xyz (.of_onCurve h1)).1 h2⟩)

/-- `EDWARDS25519_EPDOUBLE_ALT_SUBROUTINE_CORRECT`, from `edwards25519_epdouble_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_epdouble_alt_spec (p3 : Std.Array U64 16#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.edwards25519_epdouble_alt.edwards25519_epdouble_alt p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → ExProjective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_epdouble_alt_spec_generated p3 p1) fun _ h P1 h1 h2 =>
    (exProjective_xyzw (edMul_range P1 P1)).2 (h P1 ⟨h1, (projective_xyz (.of_onCurve h1)).1 h2⟩)

/-- `EDWARDS25519_PDOUBLE_SUBROUTINE_CORRECT`, from `edwards25519_pdouble_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_pdouble_spec (p3 : Std.Array U64 12#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.edwards25519_pdouble.edwards25519_pdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → Projective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_pdouble_spec_generated p3 p1) fun _ h P1 h1 h2 =>
    (projective_xyz (edMul_range P1 P1)).2 (h P1 ⟨h1, (projective_xyz (.of_onCurve h1)).1 h2⟩)

/-- `EDWARDS25519_PDOUBLE_ALT_SUBROUTINE_CORRECT`, from `edwards25519_pdouble_alt_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem edwards25519_pdouble_alt_spec (p3 : Std.Array U64 12#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.edwards25519_pdouble_alt.edwards25519_pdouble_alt p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → Projective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_pdouble_alt_spec_generated p3 p1) fun _ h P1 h1 h2 =>
    (projective_xyz (edMul_range P1 P1)).2 (h P1 ⟨h1, (projective_xyz (.of_onCurve h1)).1 h2⟩)

/-- The AVX-IFMA check returned `a`: a token on CPUs with AVX-IFMA, where
X25519's variable-point ladder, without AVX-512 IFMA, and Ed25519
verification of a key loaded from its bytes run rind's AVX-IFMA re-encoding of
pyca/verified-garbage's routines, which `Rind.X86_64.AvxIfmaCurve25519`
restates, and `none` where they run s2n-bignum's and rind's glue. The check
reads no input. -/
def AvxIfma (a : Option low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma) : Prop :=
  low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = ok a

/-- The AVX-IFMA check returned none, so a key loaded from its bytes, where
the AVX-512 IFMA check returns none too, verifies on rind's own arithmetic;
`Rind.X86_64.Ed25519AvxIfma` proves the other case. -/
def NoAvxIfma : Prop := AvxIfma none

/-- The CPU check for pyca/verified-garbage's AVX-512 IFMA X25519 and Ed25519
returned `o`: a token where X25519 and Ed25519 run VG's routines,
`Rind.X86_64.VgCurve25519` restates, and `none` where they run s2n-bignum's
and rind's glue, as X25519's public key always does then, and its agreement
does where the AVX-IFMA check returns none too. The check reads no input. -/
def CurveIfma (o : Option low.x86_64.curve25519_ifma.Curve25519Ifma) : Prop :=
  low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok o

/-- `CurveIfma o`, and where `o` is `none`, that the AVX-IFMA check, which
X25519's variable-point ladder then reads, returns. The base-point routines
need only `CurveIfma o`. The checks read no input. -/
def CurveIfmaLadder (o : Option low.x86_64.curve25519_ifma.Curve25519Ifma) : Prop :=
  CurveIfma o ∧ (o = none → ∃ a, AvxIfma a)

/-- The CPU lacks AVX-512 IFMA, so Ed25519 signing runs s2n-bignum's routines
and rind's glue, as verification does where `NoAvxIfma` holds too. Ed25519's
proofs on VG's routines are in `Rind.X86_64.Ed25519Ifma`, and on rind's
AVX-IFMA re-encoding of its verification in `Rind.X86_64.Ed25519AvxIfma`. -/
def NoCurveIfma : Prop := low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok none

/-- RFC 7748's X25519, common to every proven path of the variable-point
ladder's dispatch: s2n-bignum's, VG's, and rind's AVX-IFMA re-encoding of
VG's. -/
def cpuX25519 (_ : Option low.x86_64.curve25519_ifma.Curve25519Ifma) : Nat → Nat → Nat :=
  rfcx25519

/-- X25519 of a scalar and the base point, 9, as the dispatch computes it
where `CurveIfma o`: `rfcx25519` at 9 on every path. armv7, whose proofs
are this target's renamed, runs its public key on other code than its shared
secret, so the shared proofs name this apart. -/
def cpuX25519Base (_ : Option low.x86_64.curve25519_ifma.Curve25519Ifma) (k : Nat) : Nat :=
  rfcx25519 k 9

/-- The 32 bytes of four words' number, read back, are the number. -/
theorem decodeLE_encodeLE_words (w : Std.Array U64 4#usize) :
    VG.Spec.Ed25519.decodeLE (VG.Spec.Ed25519.encodeLE 32 (wordsNat w.val)) = wordsNat w.val := by
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt]
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 64) (l := w.val.map (·.val)) (by norm_num)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact y.hBounds)
  rw [List.length_map, w.property] at h
  simpa [wordsNat] using h

/-- The dispatch runs VG's routine, rind's AVX-IFMA re-encoding of it, or one
of s2n-bignum's twins, whose contracts agree. -/
@[step]
theorem curve25519_x25519_mux_spec {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (h : Runs) (hi : CurveIfmaLadder o) (res scalar point : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = cpuX25519 o (wordsNat scalar.val) (wordsNat point.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  obtain ⟨hi, ha⟩ := hi
  unfold low.x86_64.adx_mux.curve25519_x25519
  rw [hi]
  rcases o with _ | ifma
  · obtain ⟨a, ha⟩ := ha rfl
    rw [ha, ht]
    simp only [cpuX25519]
    rcases a with _ | avx
    · cases t <;> step*
    · step as ⟨r, hr⟩
      rw [← decodeLE_encodeLE_words r, hr]
      exact vgX25519_eq_rfcx25519 _ _
  · step as ⟨r, hr⟩
    rw [← decodeLE_encodeLE_words r, hr]
    exact vgX25519_eq_rfcx25519 _ _

@[step]
theorem curve25519_x25519base_mux_spec {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (h : Runs) (hi : CurveIfma o) (res scalar : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = cpuX25519Base o (wordsNat scalar.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.curve25519_x25519base
  rw [hi, ht]
  rcases o with _ | ifma
  · simp only [cpuX25519Base]
    cases t <;> step*
  · step as ⟨r, hr⟩
    rw [← decodeLE_encodeLE_words r, hr, ← encodeLE_nine]
    exact vgX25519_eq_rfcx25519 _ _

@[step]
theorem edwards25519_decode_mux_spec (h : Runs) (z : Std.Array U64 8#usize)
    (c : Std.Array U8 32#usize) :
    low.x86_64.adx_mux.edwards25519_decode z c ⦃ r =>
      (r.1 = true ↔ edValidEncode (leNat c.val)) ∧
        (edValidEncode (leNat c.val) → pairNat r.2.val = edModEncodePair (edDecode (leNat c.val))) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_decode
  rw [ht]
  cases t <;> step*

@[step]
theorem edwards25519_scalarmulbase_mux_spec (h : Runs) (res : Std.Array U64 8#usize)
    (scalar : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.edwards25519_scalarmulbase res scalar ⦃ r =>
      pairNat r.val = edModEncodePair (edPow edB (wordsNat scalar.val)) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_scalarmulbase
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_madd_n25519_mux_spec (h : Runs) (z x y c : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_madd_n25519 z x y c ⦃ r =>
      wordsNat r.val = (wordsNat x.val * wordsNat y.val + wordsNat c.val) % n25519 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_madd_n25519
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_sqr_p25519_mux_spec (h : Runs) (z x : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_sqr_p25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val ^ 2 % p25519 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_sqr_p25519
  rw [ht]
  cases t <;> step*

@[step]
theorem bignum_mul_p25519_mux_spec (h : Runs) (z x y : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.bignum_mul_p25519 z x y ⦃ r =>
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p25519 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.bignum_mul_p25519
  rw [ht]
  cases t <;> step*

@[step]
theorem edwards25519_epadd_mux_spec (h : Runs) (p3 p1 p2 : Std.Array U64 16#usize) :
    low.x86_64.adx_mux.edwards25519_epadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, edOnCurve P1 → edOnCurve P2 → ExProjective P1 p1.val → ExProjective P2 p2.val →
        ExProjective (edMul P1 P2) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_epadd
  rw [ht]
  cases t <;> step*

@[step]
theorem edwards25519_epdouble_mux_spec (h : Runs) (p3 : Std.Array U64 16#usize) (p1 : Std.Array U64 12#usize) :
    low.x86_64.adx_mux.edwards25519_epdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → ExProjective (edMul P1 P1) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_epdouble
  rw [ht]
  cases t <;> step*

@[step]
theorem edwards25519_pdouble_mux_spec (h : Runs) (p3 p1 : Std.Array U64 12#usize) :
    low.x86_64.adx_mux.edwards25519_pdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → Projective (edMul P1 P1) r.val ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold low.x86_64.adx_mux.edwards25519_pdouble
  rw [ht]
  cases t <;> step*

end rind.x86_64
