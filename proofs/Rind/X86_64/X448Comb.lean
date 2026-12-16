module
public import Rind.Curve448Ladder
public import Rind.X86_64.Curve448Points
@[expose] public section
open rind.x86_64.p448
open Aeneas Aeneas.Std Result rind.spec rind.curve448_group
open rind.spec.curve448
open rind.x86_64.curve448.Field rind.x86_64.curve448.Scalar
set_option maxHeartbeats 800000

/-!
# The Ed448 comb computes RFC 7748's X448 public key (x86_64)

`comb_x448_public_spec` runs the translated `scalar_reduce_u448`,
`scalar_div_by_4` and `basepoint_mul_twisted` on a clamped scalar, then maps
the untwisted point `(X : Y : Z)` to `u = (Y/X)²` with the translated field
inversion, multiplication, squaring and encoding, and proves the 56 bytes are
`rfcx448 a 5`. A zero `X` (the scalar `4L`) inverts to zero and gives the
all-zero encoding, as the ladder does. No Rust caller runs this sequence yet:
it is the conversion a comb-based X448 public key would use, stated over
the translated functions.
-/

namespace rind.x86_64.curve448.Points

open rind.x86_64.curve448
open rind.x86_64.curve448.low.generic.curve448

private theorem div_div_div_cancel {a b c : ZMod p448} (hc : c ≠ 0) : a / c / (b / c) = a / b := by
  rw [div_div_div_eq, mul_comm c b, mul_div_mul_right _ _ hc]

/-- `(Y/X)²` of a projective untwisted point is RFC 7748's u-coordinate. -/
theorem comb_u_spec (x y z : Fe) (P : UntwPoint d448F) (hP : UntwProjRepr x y z P) :
    (do
      let ix ← low.p448.fiat_p448_tight_field_element.invert x
      let q ← low.p448.fiat_p448_tight_field_element.mul y ix
      let l ← low.p448.fiat_p448_tight_field_element.loose q
      let s ← low.p448.fiat_p448_loose_field_element.square l
      low.p448.fiat_p448_tight_field_element.encode s) ⦃ r =>
      leNat r.val = (uOf P).val ⦄ := by
  obtain ⟨hx, hy, _, hz0, hpx, hpy⟩ := hP
  step with Field.invert_spec x hx as ⟨ix, hixt, hixv⟩
  step with Field.mul_spec y ix hy hixt as ⟨q, hqt, hqv⟩
  step with Field.loose_spec q hqt as ⟨l, hleq, hll⟩
  step with Loose.square_spec l hll as ⟨s, hst, hsv⟩
  step with Field.encode_spec s hst as ⟨r, _, hr, hrlt⟩
  have hu : feVal s = uOf P := by
    rw [hsv, hleq, hqv, hixv, uOf, ← hpx, ← hpy, div_div_div_cancel hz0, ← div_eq_mul_inv, sq]
  rw [← hu, ← hr, ZMod.val_natCast, Nat.mod_eq_of_lt hrlt]

/-- The comb on a clamped scalar, reduced and divided by 4 as the Ed448 paths
do, followed by `u = (Y/X)²`, gives RFC 7748's X448 public key. -/
theorem comb_x448_public_spec (scalar : Array U8 56#usize) (a : Nat)
    (hs : leNat scalar.val = curve448Clamp a) :
    (do
      let r ← scalar_reduce_u448 scalar
      let s_div_4 ← scalar_div_by_4 r
      let (x, y, _) ← basepoint_mul_twisted s_div_4
      let ix ← low.p448.fiat_p448_tight_field_element.invert x
      let q ← low.p448.fiat_p448_tight_field_element.mul y ix
      let l ← low.p448.fiat_p448_tight_field_element.loose q
      let s ← low.p448.fiat_p448_loose_field_element.square l
      low.p448.fiat_p448_tight_field_element.encode s) ⦃ pk =>
      leNat pk.val = rfcx448 a 5 ⦄ := by
  step with scalar_reduce_u448_spec scalar as ⟨r, hr, hrlt⟩
  step with scalar_div_by_4_spec r hrlt as ⟨s4, hs4, hs4lt⟩
  step with basepoint_mul_twisted_spec s4 hs4lt as ⟨x, y, z, hxyz⟩
  have hpt : (4 * leNat s4.val) • B448 = (curve448Clamp a % n448) • B448 := by
    rw [← nsmul_mod_n448_B448 (4 * leNat s4.val), hs4, hr, hs]
  rw [hpt] at hxyz
  rw [rfcx448_base]
  exact comb_u_spec x y z _ hxyz

end rind.x86_64.curve448.Points
