module
public import Rind.Aarch64.S2nBignum
import Rind.Aarch64.Generated.S2nCurve25519
public import Rind.Ed25519
import Rind.Ed25519Coords
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# s2n-bignum's Curve25519 and Ed25519 contracts on aarch64
-/

namespace rind.aarch64

/-- `CURVE25519_X25519_BYTE_ALT_CORRECT`, between the wrapper's stack saves and restores. -/
theorem curve25519_x25519_spec (res scalar point : Std.Array U64 4#usize) :
    low.aarch64.curve25519_x25519.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) (wordsNat point.val) ⦄ :=
  curve25519_x25519_spec_generated res scalar point

/-- `CURVE25519_X25519BASE_BYTE_ALT_SUBROUTINE_CORRECT`, whose `tables`
precondition holds because rind's copy of the constant table is s2n-bignum's,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/curve25519_x25519base_byte_alt.ml#L3876 -/
theorem curve25519_x25519base_spec (res scalar : Std.Array U64 4#usize) :
    low.aarch64.curve25519_x25519base.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) 9 ⦄ :=
  curve25519_x25519base_spec_generated res scalar

/-! ### Ed25519 -/

/-- `EDWARDS25519_DECODE_ALT_SUBROUTINE_CORRECT`, whose 0 for a valid
encoding the wrapper returns as `true`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_decode_alt.ml#L1703 -/
@[step]
theorem edwards25519_decode_spec (z : Std.Array U64 8#usize) (c : Std.Array U8 32#usize) :
    low.aarch64.edwards25519_decode.edwards25519_decode z c ⦃ r =>
      (r.1 = true ↔ edValidEncode (leNat c.val)) ∧
        (edValidEncode (leNat c.val) → pairNat r.2.val = edModEncodePair (edDecode (leNat c.val))) ⦄ :=
  WP.spec_mono (edwards25519_decode_spec_generated z c) fun _ ⟨h1, h2⟩ =>
    ⟨by rw [h1]; by_cases hv : edValidEncode (leNat c.val) <;> simp [hv], h2⟩

/-- `EDWARDS25519_SCALARMULBASE_ALT_SUBROUTINE_CORRECT`, whose `tables`
preconditions hold because rind links s2n-bignum's constant table, which the
routine addresses PC-relative,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_scalarmulbase_alt.ml#L3878 -/
@[step]
theorem edwards25519_scalarmulbase_spec (res : Std.Array U64 8#usize)
    (scalar : Std.Array U64 4#usize) :
    low.aarch64.edwards25519_scalarmulbase.edwards25519_scalarmulbase res scalar ⦃ r =>
      pairNat r.val = edModEncodePair (edPow edB (wordsNat scalar.val)) ⦄ :=
  edwards25519_scalarmulbase_spec_generated res scalar

/-- `BIGNUM_MADD_N25519_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_madd_n25519_alt.ml#L829 -/
@[step]
theorem bignum_madd_n25519_spec (z x y c : Std.Array U64 4#usize) :
    low.aarch64.bignum_madd_n25519.bignum_madd_n25519 z x y c ⦃ r =>
      wordsNat r.val = (wordsNat x.val * wordsNat y.val + wordsNat c.val) % n25519 ⦄ :=
  bignum_madd_n25519_spec_generated z x y c

/-- `BIGNUM_MOD_N25519_SUBROUTINE_CORRECT`, for the slice's length as `k`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_mod_n25519.ml#L434 -/
@[step]
theorem bignum_mod_n25519_spec (z : Std.Array U64 4#usize) (x : Slice U64) :
    low.aarch64.bignum_mod_n25519.bignum_mod_n25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n25519 ⦄ :=
  bignum_mod_n25519_spec_generated z x

/-- `BIGNUM_ADD_P25519_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_add_p25519.ml#L118 -/
@[step]
theorem bignum_add_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_add_p25519.bignum_add_p25519 z x y ⦃ r =>
      wordsNat x.val < p25519 → wordsNat y.val < p25519 →
      wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p25519 ⦄ :=
  WP.spec_mono (bignum_add_p25519_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_SUB_P25519_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_sub_p25519.ml#L109 -/
@[step]
theorem bignum_sub_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_sub_p25519.bignum_sub_p25519 z x y ⦃ r =>
      wordsNat x.val < p25519 → wordsNat y.val < p25519 →
      (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % p25519 ⦄ :=
  WP.spec_mono (bignum_sub_p25519_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_SQR_P25519_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_sqr_p25519_alt.ml#L257 -/
@[step]
theorem bignum_sqr_p25519_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_sqr_p25519.bignum_sqr_p25519 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val ^ 2 % p25519 ⦄ :=
  bignum_sqr_p25519_spec_generated z x

/-- `BIGNUM_NEG_P25519_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_neg_p25519.ml#L90 -/
@[step]
theorem bignum_neg_p25519_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_neg_p25519.bignum_neg_p25519 z x ⦃ r =>
      wordsNat x.val ≤ p25519 → wordsNat r.val = (p25519 - wordsNat x.val) % p25519 ⦄ :=
  bignum_neg_p25519_spec_generated z x

/-- `BIGNUM_MUL_P25519_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/bignum_mul_p25519_alt.ml#L281 -/
@[step]
theorem bignum_mul_p25519_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_mul_p25519.bignum_mul_p25519 z x y ⦃ r =>
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p25519 ⦄ :=
  bignum_mul_p25519_spec_generated z x y

/-- `EDWARDS25519_EPADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_epadd_alt.ml#L1872 -/
@[step]
theorem edwards25519_epadd_spec (p3 p1 p2 : Std.Array U64 16#usize) :
    low.aarch64.edwards25519_epadd.edwards25519_epadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, edOnCurve P1 → edOnCurve P2 → ExProjective P1 p1.val → ExProjective P2 p2.val →
        ExProjective (edMul P1 P2) r.val ⦄ :=
  WP.spec_mono (edwards25519_epadd_spec_generated p3 p1 p2) fun _ h P1 P2 h1 h2 e1 e2 => by
    have e := h P1 P2 ⟨h1, h2, (exProjective_xyzw (edReduced_of_onCurve h1)).1 e1,
      (exProjective_xyzw (edReduced_of_onCurve h2)).1 e2⟩
    exact (exProjective_xyzw (edReduced_of_xyz e.1)).2 e

/-- `EDWARDS25519_EPDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_epdouble_alt.ml#L1561 -/
@[step]
theorem edwards25519_epdouble_spec (p3 : Std.Array U64 16#usize) (p1 : Std.Array U64 12#usize) :
    low.aarch64.edwards25519_epdouble.edwards25519_epdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → ExProjective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_epdouble_spec_generated p3 p1) fun _ h P1 h1 e1 => by
    have e := h P1 ⟨h1, (projective_xyz (edReduced_of_onCurve h1)).1 e1⟩
    exact (exProjective_xyzw (edReduced_of_xyz e.1)).2 e

/-- `EDWARDS25519_PDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/edwards25519_pdouble_alt.ml#L1458 -/
@[step]
theorem edwards25519_pdouble_spec (p3 p1 : Std.Array U64 12#usize) :
    low.aarch64.edwards25519_pdouble.edwards25519_pdouble p3 p1 ⦃ r =>
      ∀ P1, edOnCurve P1 → Projective P1 p1.val → Projective (edMul P1 P1) r.val ⦄ :=
  WP.spec_mono (edwards25519_pdouble_spec_generated p3 p1) fun _ h P1 h1 e1 => by
    have e := h P1 ⟨h1, (projective_xyz (edReduced_of_onCurve h1)).1 e1⟩
    exact (projective_xyz (edReduced_of_xyz e)).2 e

/-- The check for x86_64's AVX-512 IFMA X25519 and Ed25519 returned `o`, as
on x86_64; every aarch64 CPU runs s2n-bignum's routines whatever it returns. -/
def CurveIfma (o : Option low.aarch64.curve25519_ifma.Curve25519Ifma) : Prop :=
  low.aarch64.curve25519_ifma.Curve25519Ifma.check = ok o

/-- X25519 and Ed25519 run s2n-bignum's routines and rind's glue, as they do
on every aarch64 CPU, which lacks the x86_64 AVX-512 IFMA routines. -/
def NoCurveIfma : Prop := CurveIfma none

/-- The check for x86_64's AVX-IFMA X25519 and Ed25519 verification returned
`none`, as it does on every aarch64 CPU, so Ed25519 verification runs
s2n-bignum's routines and rind's glue, as on x86_64 where `NoAvxIfma` holds. -/
def NoAvxIfma : Prop := low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check = ok none

/-- `CurveIfma o` alone: x86_64's X25519 agreement also reads the AVX-IFMA
check where `o` is `none`, but every aarch64 CPU runs s2n-bignum's ladder
whatever either check returns, so aarch64's agreement needs nothing about
AVX-IFMA. -/
def CurveIfmaLadder (o : Option low.aarch64.curve25519_ifma.Curve25519Ifma) : Prop :=
  CurveIfma o

/-- RFC 7748's X25519 on every aarch64 CPU. The s2n-bignum contracts use
the HOL Light definition equivalence in `proofs/README.md`'s trust base. -/
def cpuX25519 (_ : Option low.aarch64.curve25519_ifma.Curve25519Ifma) : Nat → Nat → Nat := rfcx25519

/-- X25519 of a scalar and the base point, 9: `cpuX25519 o` at 9, the spec
s2n-bignum proves `curve25519_x25519base` against. -/
def cpuX25519Base (o : Option low.aarch64.curve25519_ifma.Curve25519Ifma) (k : Nat) : Nat :=
  cpuX25519 o k 9

/-- `curve25519_x25519_spec`, as the shared X25519 proof states it. -/
@[step]
theorem curve25519_x25519_cpu_spec {o : Option low.aarch64.curve25519_ifma.Curve25519Ifma}
    (_hi : CurveIfmaLadder o) (res scalar point : Std.Array U64 4#usize) :
    low.aarch64.curve25519_x25519.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = cpuX25519 o (wordsNat scalar.val) (wordsNat point.val) ⦄ :=
  curve25519_x25519_spec res scalar point

/-- `curve25519_x25519base_spec`, as the shared X25519 proof states it. -/
@[step]
theorem curve25519_x25519base_cpu_spec {o : Option low.aarch64.curve25519_ifma.Curve25519Ifma}
    (_hi : CurveIfma o) (res scalar : Std.Array U64 4#usize) :
    low.aarch64.curve25519_x25519base.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = cpuX25519Base o (wordsNat scalar.val) ⦄ :=
  curve25519_x25519base_spec res scalar

end rind.aarch64
