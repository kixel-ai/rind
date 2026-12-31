module
public import Rind.P256Multiples
public import Rind.VgNist
public import Rind.VgOutcome
public import VerifiedGarbage.Spec.EcKey
public import VerifiedGarbage.Spec.Ecdsa.Verify
public import VerifiedGarbage.Spec.P256
@[expose] public section
open Aeneas Aeneas.Std rind.spec VG.Spec.Weierstrass

/-!
# pyca/verified-garbage's P-256 is rind's

VG's P-256 (`VG.Spec.P256.curve`) is rind's (`Rind/Spec/Nist.lean`), so
`Rind/VgNist.lean`'s proofs that VG's points, keys, and ECDSA verification
are rind's hold of it.
-/

namespace rind.spec.vgP256

open vgNist

/-- VG's P-256. -/
abbrev C : Curve := VG.Spec.P256.curve

theorem nBits_eq : VG.Spec.Ecdsa.nBits C = 256 := by
  unfold VG.Spec.Ecdsa.nBits
  rw [Nat.log2_eq_iff (by simp [C, VG.Spec.P256.curve, VG.Spec.P256.n]) |>.mpr]
  simp only [C, VG.Spec.P256.curve, VG.Spec.P256.n]
  constructor <;> norm_num

/-- VG's P-256 is rind's. -/
theorem curve_matches : Matches C p256 n256 b256 p256G where
  p_eq := by simp only [C, VG.Spec.P256.curve, VG.Spec.P256.p, p256]
  n_eq := by simp only [C, VG.Spec.P256.curve, VG.Spec.P256.n, n256]
  a_eq := by simp only [C, VG.Spec.P256.curve, VG.Spec.P256.p, p256]
  b_eq := rfl
  g_eq := by simp only [G, ofVg, C, VG.Spec.P256.curve, p256G]; rfl
  g_on := p256OnCurve_G
  b_ne := b256_ne_two
  p_le := by simp only [C, VG.Spec.P256.curve, p256]; decide
  hash_bits := by rw [nBits_eq]; decide
  g_mult := g_mult


end rind.spec.vgP256
