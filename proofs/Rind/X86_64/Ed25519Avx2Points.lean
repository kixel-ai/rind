module
public import Rind.X86_64.Ed25519Avx2Field
@[expose] public section
open Aeneas Aeneas.Std rind.simd rind.spec rind.spec.Avx2 rind.edwards

/-!
# The AVX2 multiplication's point operations: shuffles and blends

The shuffle controls and blend masks that
`low::x86_64::edwards25519_msm_avx2`'s `Extended::double` and `add`, and
`Cached::from` and `neg`, apply, with the lanes each moves or picks, over
`Rind.X86_64.Ed25519Avx2Field`'s models. That those operations keep every
limb within `R` and compute dalek's formulas, which `Rind/Ed25519Points.lean`
proves give the group's double, sum, and negation, is not yet proven:
`quest/m4/verified/ed25519-avx2-verify.md` lists it under what remains.
-/

namespace rind.x86_64

namespace Avx2Points

open Avx2Vec Avx2Field

/-- Lane `k`'s field element. -/
def valOf (x : Vecs) (k : Nat) : Fp := (val10 (limb x k) : Fp)

/-- Every limb of lane `k` at most `b k i`. -/
def Bnd (x : Vecs) (b : Nat → Nat → Nat) : Prop := ∀ k < 4, ∀ i < 10, limb x k i ≤ b k i

theorem R_le (i : Nat) : R i ≤ 2 ^ 26 + 2 ^ 17 := by
  simp only [R, limbWidth]
  have := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega : 26 - i % 2 ≤ 26)
  omega

theorem pLimb_le_R (i : Nat) : pLimb i ≤ R i := by
  simp only [pLimb, R, limbWidth]
  split_ifs with h
  · subst h; norm_num
  · have := Nat.one_le_two_pow (n := 26 - i % 2)
    omega

/-! ## Controls and blends -/

/-- The vector of a shuffle's control. -/
def ctl (l : List Nat) : BitVec 256 := ofLanes32x8 fun i => BitVec.ofNat 32 (l[i]!)

theorem L32_ctl (l : List Nat) {i : Nat} (hi : i < 8) (hl : ∀ j < 8, l[j]! < 8) : L32 (ctl l) i = l[i]! := by
  rw [L32, ctl, lane32x8_ofLanes32x8 _ hi, BitVec.toNat_ofNat]
  have := hl i hi
  omega

/-- Moves by a control, checked lane by lane. -/
theorem moves_of (l : List Nat) (π : List Nat) (hl : ∀ j < 8, l[j]! < 8)
    (h : ∀ k < 4, ∀ par < 2, l[limbLane k par]! % 8 = limbLane π[k]! par) : Moves (ctl l) (fun k => π[k]!) := by
  intro k hk par hp
  rw [L32_ctl _ (limbLane_lt hk par) hl]
  exact h k hk par hp

def ABAB := [0, 1, 2, 3, 0, 1, 2, 3]
def BADC := [1, 0, 3, 2, 5, 4, 7, 6]
def AAAA := [0, 0, 2, 2, 0, 0, 2, 2]
def BBBB := [1, 1, 3, 3, 1, 1, 3, 3]
def CACA := [4, 0, 6, 2, 4, 0, 6, 2]
def DBBD := [5, 1, 7, 3, 1, 5, 3, 7]
def ADDA := [0, 5, 2, 7, 5, 0, 7, 2]
def CBCB := [4, 1, 6, 3, 4, 1, 6, 3]
def BACD := [1, 0, 3, 2, 4, 5, 6, 7]
def ABDC := [0, 1, 2, 3, 5, 4, 7, 6]

theorem mv_ABAB : Moves (ctl ABAB) (fun k => [0, 1, 0, 1][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_BADC : Moves (ctl BADC) (fun k => [1, 0, 3, 2][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_AAAA : Moves (ctl AAAA) (fun k => [0, 0, 0, 0][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_BBBB : Moves (ctl BBBB) (fun k => [1, 1, 1, 1][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_CACA : Moves (ctl CACA) (fun k => [2, 0, 2, 0][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_DBBD : Moves (ctl DBBD) (fun k => [3, 1, 1, 3][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_ADDA : Moves (ctl ADDA) (fun k => [0, 3, 3, 0][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_CBCB : Moves (ctl CBCB) (fun k => [2, 1, 2, 1][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_BACD : Moves (ctl BACD) (fun k => [1, 0, 2, 3][k]!) :=
  moves_of _ _ (by decide) (by decide)
theorem mv_ABDC : Moves (ctl ABDC) (fun k => [0, 1, 3, 2][k]!) :=
  moves_of _ _ (by decide) (by decide)

/-- A blend of whole lanes: lane `k` from `y` where `sel` holds. -/
theorem limb_blendF' (LANES : Std.I32) (sel : List Bool)
    (h : ∀ k < 4, ∀ par < 2, (LANES.bv.toNat % 256).testBit (limbLane k par) = sel[k]!) (x y : Vecs) {k : Nat}
    (hk : k < 4) (i : Nat) : limb (blendF LANES x y) k i = if sel[k]! then limb y k i else limb x k i := by
  rw [limb_blendF _ _ _ hk, ← limbLane_mod k i, h k hk (i % 2) (Nat.mod_lt _ (by omega))]

theorem bl_A_C : ∀ k < 4, ∀ par < 2, ((85#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [true, false, true, false][k]! := by decide
theorem bl_AB : ∀ k < 4, ∀ par < 2, ((15#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [true, true, false, false][k]! := by decide
theorem bl_C : ∀ k < 4, ∀ par < 2, ((80#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [false, false, true, false][k]! := by decide
theorem bl_D : ∀ k < 4, ∀ par < 2, ((160#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [false, false, false, true][k]! := by decide
theorem bl_AD : ∀ k < 4, ∀ par < 2, ((165#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [true, false, false, true][k]! := by decide
theorem bl_BC : ∀ k < 4, ∀ par < 2, ((90#i32 : Std.I32).bv.toNat % 256).testBit (limbLane k par) =
    [false, true, true, false][k]! := by decide

/-- The zero `Fe4`. -/
def zeroF : Vecs := fun _ => 0

theorem limb_zeroF (k i : Nat) : limb zeroF k i = 0 := by
  simp [limb, zeroF, L32, lane32x8]

end Avx2Points

end rind.x86_64
