module
public import Rind.MlDsaSpec
public import Rind.VgSha3
public import VerifiedGarbage.Spec.MlDsa
@[expose] public section

namespace rind.spec.mldsa

/-- VG's byte encoding agrees with pure ML-DSA framing, including rejection. -/
theorem formatPure_eq (ctx msg : List (BitVec 8)) :
    formatPure ctx msg = VG.Spec.MlDsa.formatMessage ctx msg := by
  unfold formatPure VG.Spec.MlDsa.formatMessage
  split <;> split <;> first | omega | simp [VG.Spec.MlDsa.integerToBytes, List.range_succ]

/-- Preserve Table 1's parameters field by field. -/
def Params.toVg (p : Params) : VG.Spec.MlDsa.Params :=
  ⟨p.k, p.ℓ, p.η, p.τ, p.lam, p.γ₁, p.γ₂, p.ω⟩

/-- Keep exhaustion observable at exactly the same bounds. -/
def Bounds.toVg (b : Bounds) : VG.Spec.MlDsa.Bounds :=
  ⟨b.sign, b.rejBounded, b.rejNTT, b.ball⟩

example : mlDsa44.toVg = VG.Spec.MlDsa.mlDsa44 := rfl
example : mlDsa65.toVg = VG.Spec.MlDsa.mlDsa65 := rfl
example : mlDsa87.toVg = VG.Spec.MlDsa.mlDsa87 := rfl
example : minBounds.toVg = VG.Spec.MlDsa.minBounds := rfl

private theorem H_eq : H = VG.Spec.MlDsa.H :=
  funext fun s => funext fun n => (vgSha3.shake256_eq_vg s n).symm

private theorem G_eq : G = VG.Spec.MlDsa.G :=
  funext fun s => funext fun n => (vgSha3.shake128_eq_vg s n).symm

private theorem rejNTTLoop_eq_vg (a : List Zq) (xs : List Byte) :
    rejNTTLoop a xs = VG.Spec.MlDsa.rejNTTLoop a xs := by
  induction a, xs using rejNTTLoop.induct <;>
    simp_all only [rejNTTLoop, VG.Spec.MlDsa.rejNTTLoop, VG.Spec.MlDsa.n, n, ↓reduceIte]
  rfl

private theorem rejBoundedLoop_eq_vg (η : Nat) (a : List Int) (xs : List Byte) :
    rejBoundedLoop η a xs = VG.Spec.MlDsa.rejBoundedLoop η a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [rejBoundedLoop, VG.Spec.MlDsa.rejBoundedLoop]
    simp only [ih]
    rfl

private theorem ballLoop_eq_vg (τ : Nat) (h : Array Bool) (c : IPoly) (i : Nat) (xs : List Byte) :
    ballLoop τ h c i xs = VG.Spec.MlDsa.ballLoop τ h c i xs := by
  induction xs generalizing c i with
  | nil => rfl
  | cons x xs ih =>
    rw [ballLoop, VG.Spec.MlDsa.ballLoop]
    simp only [ih]

private theorem expandA_eq (p : Params) (b : Bounds) :
    expandA p b = VG.Spec.MlDsa.expandA p.toVg b.toVg := by
  funext ρ
  simp only [expandA, rejNTTPoly, G_eq, rejNTTLoop_eq_vg]
  rfl

/-- Algorithm 6 agrees for every seed, including sampler exhaustion. -/
theorem keyGenInternal_eq (p : Params) (b : Bounds) :
    keyGenInternal p b = VG.Spec.MlDsa.keyGenInternal p.toVg b.toVg := by
  funext ξ
  simp only [keyGenInternal, expandA_eq, expandS, rejBoundedPoly, H_eq, rejBoundedLoop_eq_vg]
  rfl

private theorem signLoop_eq (p : Params) (b : Bounds) (a : List (List Poly))
    (s₁ s₂ t₀ : List Poly) (μ ρ : List Byte) (iters κ : Nat) :
    signLoop p b a s₁ s₂ t₀ μ ρ iters κ =
      VG.Spec.MlDsa.signLoop p.toVg b.toVg a s₁ s₂ t₀ μ ρ iters κ := by
  induction iters generalizing κ with
  | zero => rfl
  | succ i ih =>
    rw [signLoop, VG.Spec.MlDsa.signLoop]
    simp only [ih, signIteration, signCommit, expandMask, sampleInBall, H_eq, ballLoop_eq_vg]
    rfl

/-- Algorithm 7 agrees for every message, randomness and signing bound. -/
theorem signInternal_eq (p : Params) (b : Bounds) :
    signInternal p b = VG.Spec.MlDsa.signInternal p.toVg b.toVg := by
  funext sk msg rnd
  simp only [signInternal, signMu, messageRep, expandA_eq, signLoop_eq, H_eq]
  rfl

/-- Algorithm 8 agrees on acceptance, rejection and sampler exhaustion. -/
theorem verifyInternal_eq (p : Params) (b : Bounds) :
    verifyInternal p b = VG.Spec.MlDsa.verifyInternal p.toVg b.toVg := by
  funext pk msg sig
  simp only [verifyInternal, verifyMu, messageRep, pkTr, expandA_eq, sampleInBall, H_eq, ballLoop_eq_vg]
  rfl

end rind.spec.mldsa
