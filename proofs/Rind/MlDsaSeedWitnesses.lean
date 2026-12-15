module
public import Rind.MlDsaSample
public import Rind.VgSha3
@[expose] public section

open VG.Spec.MlDsa rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

/-! Prove the rejection bounds for the zero seed once per parameter set.
Only the counts need evaluation. The key bytes stay symbolic. -/

def seed := List.replicate 32 (0 : Byte)

def expanded (p : Params) (ξ : List Byte) := H (ξ ++ integerToBytes p.k 1 ++ integerToBytes p.ℓ 1) 128

private theorem mapSome {α : Type} (l : List Nat) (f : Nat → Option α)
    (h : ∀ i ∈ l, ∃ v, f i = some v) : ∃ vs, l.mapM f = some vs := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons i l ih =>
    obtain ⟨v, hv⟩ := h i (by simp)
    obtain ⟨vs, hvs⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨v :: vs, by simp [List.mapM_cons, hv, hvs]⟩

def enoughA (b : Bounds) (p : Params) (ξ : List Byte) (i j : Nat) : Prop :=
  256 ≤ (accepted (G ((expanded p ξ).take 32 ++ integerToBytes j 1 ++ integerToBytes i 1) b.rejNTT)).length

def enoughS (b : Bounds) (p : Params) (ξ : List Byte) (i : Nat) : Prop :=
  256 ≤ (etaAccepted p.η (H (((expanded p ξ).drop 32).take 64 ++ integerToBytes i 2) b.rejBounded)).length

theorem keygen (b : Bounds) (p : Params) (ξ : List Byte) (ha : ∀ i < p.k, ∀ j < p.ℓ, enoughA b p ξ i j)
    (hs : ∀ i < p.ℓ + p.k, enoughS b p ξ i) :
    ∃ pk sk, keyGenInternal p b ξ = some (pk, sk) := by
  have hA : ∃ a, expandA p b ((expanded p ξ).take 32) = some a := by
    unfold expandA
    apply mapSome
    intro i hi
    apply mapSome
    intro j hj
    have hh := ha i (List.mem_range.mp hi) j (List.mem_range.mp hj)
    unfold enoughA at hh
    simp only [rejNTTPoly, rejNTTLoop_eq _ [] (by simp), List.nil_append, ite_eq_left hh]
    exact ⟨_, rfl⟩
  let rho := ((expanded p ξ).drop 32).take 64
  have hS (i : Nat) (hi : i < p.ℓ + p.k) :
      ∃ v, rejBoundedPoly p.η b.rejBounded (rho ++ integerToBytes i 2) = some v := by
    have hh := hs i hi
    unfold enoughS at hh
    simp only [rejBoundedPoly, rejBoundedLoop_eq _ _ [] (by simp), List.nil_append, rho, ite_eq_left hh]
    exact ⟨_, rfl⟩
  obtain ⟨a, ha'⟩ := hA
  obtain ⟨s1, h1⟩ := mapSome (List.range p.ℓ) (fun i =>
    rejBoundedPoly p.η b.rejBounded (rho ++ integerToBytes i 2))
    (fun i hi => hS i (by rw [List.mem_range] at hi; omega))
  obtain ⟨s2, h2⟩ := mapSome (List.range p.k) (fun i =>
    rejBoundedPoly p.η b.rejBounded (rho ++ integerToBytes (i + p.ℓ) 2))
    (fun i hi => hS _ (by rw [List.mem_range] at hi; omega))
  have hS' : expandS p b rho = some (s1, s2) := by
    simp [expandS, h1, h2]
  unfold rho expanded at hS'
  unfold expanded at ha'
  simp only [keyGenInternal, ha', hS', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact ⟨_, _, rfl⟩

end rind.witness.mlDsa
