module
public import Rind.Exec.Keccak
public import Rind.SymCrypt.Sha3
public import Mathlib.Tactic.IntervalCases
@[expose] public section

namespace rind.spec

open Spec Spec.SHA3
open scoped Spec.Notations

/-! ## Lanes as FIPS 202's bit strings -/

/-- A lane's bits, least significant first. -/
def lane (a : BitVec 64) : Lane := Vector.ofFn fun z => a.getLsbD z

/-- The string whose bits are the lanes', in order (FIPS 202 section 3.1.3). -/
def lanesToString (L : List (BitVec 64)) : Vector Bool b :=
  Vector.ofFn fun i => L[i.val / 64]!.getLsbD (i.val % 64)

/-- The state array of the lanes, `A[x, y]` lane `5 * y + x`. -/
def lanesToState (L : List (BitVec 64)) : State :=
  Vector.ofFn fun x => Vector.ofFn fun y => lane L[5 * y.val + x.val]!

@[simp] theorem getElem_vxor (u v : Vector Bool n) (i : Nat) (h : i < n) :
    (u ⊕ v)[i] = (u[i] != v[i]) := by
  simp [HXor.hXor, Vector.getElem_zipWith]

@[simp] theorem getElem_vand (u v : Vector Bool n) (i : Nat) (h : i < n) :
    (u &&& v)[i] = (u[i] && v[i]) := by
  simp [HAnd.hAnd, Vector.getElem_zipWith]

@[simp] theorem getElem_vnot (u : Vector Bool n) (i : Nat) (h : i < n) :
    (~~~u)[i] = !u[i] := by
  simp [Complement.complement]

@[simp] theorem getElem_lane (a : BitVec 64) (z : Nat) (h : z < 64) :
    (lane a)[z] = a.getLsbD z := by
  simp [lane, BitVec.getLsbD_eq_getElem h]

theorem lane_xor (a c : BitVec 64) : lane (a ^^^ c) = lane a ⊕ lane c := by
  ext z hz; simp only [w] at hz; simp [hz]

theorem lane_and (a c : BitVec 64) : lane (a &&& c) = lane a &&& lane c := by
  ext z hz; simp only [w] at hz; simp [hz]

theorem lane_not (a : BitVec 64) : lane (~~~a) = ~~~lane a := by
  ext z hz; simp only [w] at hz; simp [hz]

theorem lane_rotateLeft (a : BitVec 64) (k : Nat) :
    lane (a.rotateLeft k) = (lane a).rotateLeft k := by
  ext z hz
  simp only [w] at hz ⊢
  simp only [Vector.rotateLeft, show (64 = 0) = False by decide, dite_false,
    Vector.getElem_ofFn, getElem_lane _ _ hz, BitVec.getLsbD_rotateLeft]
  rw [getElem_lane _ _ (Nat.mod_lt _ (by omega))]
  split <;> rename_i h
  · congr 1; omega
  · simp only [hz, decide_true, Bool.true_and]; congr 1; omega

theorem stringToState_lanesToString (L : List (BitVec 64)) :
    stringToState (lanesToString L) = lanesToState L := by
  ext x hx y hy z hz
  simp only [w] at hz
  simp only [stringToState, lanesToString, lanesToState, Vector.getElem_ofFn, getElem_lane _ _ hz, w]
  congr 2 <;> omega

theorem stateToString_lanesToState (L : List (BitVec 64)) :
    stateToString (lanesToState L) = lanesToString L := by
  ext i hi
  simp only [b] at hi
  simp only [stateToString, lanesToString, lanesToState, Vector.getElem_ofFn, w]
  rw [getElem_lane _ _ (by omega)]
  congr 2; omega

/-- FIPS 202 section 3.2.2's Table 2, which Algorithm 2's loop computes. -/
theorem ρ_offsets :
    ρ.Offsets = #v[#v[0, 36, 3, 105, 210], #v[1, 300, 10, 45, 66], #v[190, 6, 171, 15, 253],
      #v[28, 55, 153, 21, 120], #v[91, 276, 231, 136, 78]] := by
  simp only [ρ.Offsets, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  decide

set_option maxHeartbeats 4000000 in
/-- Algorithm 6's round constants, from Algorithm 5's LFSR, are s2n-bignum's. -/
theorem ι_RC (i : Nat) (hi : i < 24) : ι.RC i = lane keccakRoundConstants[i]! := by
  interval_cases i <;>
  · simp only [ι.RC, rc, Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range',
      Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    decide +kernel

/-! ## Each step mapping on lanes -/

/-- A state's lanes, `A[x, y]` at `x y`. -/
abbrev Lanes := Fin 5 → Fin 5 → BitVec 64

/-- The state array of lanes. -/
def toState (f : Lanes) : State := Vector.ofFn fun x => Vector.ofFn fun y => lane (f x y)

/-- θ on lanes. -/
def θL (f : Lanes) : Lanes :=
  let C := fun x => f x 0 ^^^ (f x 1 ^^^ (f x 2 ^^^ (f x 3 ^^^ f x 4)))
  fun x y => f x y ^^^ (C (x - 1) ^^^ (C (x + 1)).rotateLeft 1)

/-- ρ's offsets, Table 2, modulo the lane size. -/
def ρL.offset (x y : Fin 5) : Nat :=
  (#v[#v[0, 36, 3, 41, 18], #v[1, 44, 10, 45, 2], #v[62, 6, 43, 15, 61],
    #v[28, 55, 25, 21, 56], #v[27, 20, 39, 8, 14]] : Vector (Vector Nat 5) 5)[x][y]

/-- ρ on lanes. -/
def ρL (f : Lanes) : Lanes := fun x y => (f x y).rotateLeft (ρL.offset x y)

/-- π on lanes. -/
def πL (f : Lanes) : Lanes := fun x y => f (x + 3 * y) x

/-- χ on lanes. -/
def χL (f : Lanes) : Lanes := fun x y => f x y ^^^ (~~~f (x + 1) y &&& f (x + 2) y)

/-- ι on lanes, with round constant `rc`. -/
def ιL (rc : BitVec 64) (f : Lanes) : Lanes :=
  fun x y => if x = 0 ∧ y = 0 then f x y ^^^ rc else f x y

theorem θ_toState (f : Lanes) : θ (toState f) = toState (θL f) := by
  ext x hx y hy : 2
  simp only [θ, θL, toState, Fin.getElem_fin, Vector.getElem_ofFn, lane_xor, lane_rotateLeft]
  rfl

theorem ρ_offset (x y : Fin 5) : ρ.Offsets[x.val][y.val] % w = ρL.offset x y := by
  rw [ρ_offsets]; revert x y; decide

theorem ρ_toState (f : Lanes) : ρ (toState f) = toState (ρL f) := by
  ext x hx y hy : 2
  simp only [ρ, ρL, toState, Fin.getElem_fin, Vector.getElem_ofFn, lane_rotateLeft, ρ_offset]

theorem π_toState (f : Lanes) : π (toState f) = toState (πL f) := by
  ext x hx y hy : 2
  simp only [π, πL, toState, Fin.getElem_fin, Vector.getElem_ofFn]

theorem χ_toState (f : Lanes) : χ (toState f) = toState (χL f) := by
  ext x hx y hy : 2
  simp only [χ, χL, toState, Fin.getElem_fin, Vector.getElem_ofFn, lane_xor, lane_and, lane_not]

theorem ι_toState (f : Lanes) (i : Nat) (rc : BitVec 64) (h : ι.RC i = lane rc) :
    ι (toState f) i = toState (ιL rc f) := by
  ext x hx y hy : 2
  simp only [ι, ιL, toState, Fin.getElem_fin, Vector.getElem_ofFn, h]
  split <;> simp [lane_xor]

/-- One round of FIPS 202's on the lanes' state array is s2n-bignum's. -/
theorem Rnd_lanesToState (L : List (BitVec 64)) (i : Nat) (hi : i < 24) :
    Rnd (lanesToState L) i = lanesToState (keccakRound keccakRoundConstants[i]! L) := by
  have hL : lanesToState L = toState fun x y => L[5 * y.val + x.val]! := rfl
  have hR : lanesToState (keccakRound keccakRoundConstants[i]! L) =
      toState fun x y => (keccakRound keccakRoundConstants[i]! L)[5 * y.val + x.val]! := rfl
  rw [hL, hR, Rnd, θ_toState, ρ_toState, π_toState, χ_toState,
    ι_toState _ _ _ (ι_RC i hi)]
  congr 1
  funext x y
  fin_cases x <;> fin_cases y <;> rfl

theorem foldl_Rnd_lanesToState (L : List (BitVec 64)) (n : Nat) (hn : n ≤ 24) :
    (List.range' 0 n).foldl (fun A i => Rnd A i) (lanesToState L) = lanesToState (keccak n L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
      Rnd_lanesToState _ _ (by omega), keccak, Nat.zero_add, Nat.one_mul]

/-- s2n-bignum's `keccak 24` is FIPS 202's `KECCAK-f[1600]`. -/
theorem keccak_eq_KECCAK_f (L : List (BitVec 64)) :
    lanesToString (keccak 24 L) = KECCAK_f (lanesToString L) := by
  simp only [KECCAK_f, KECCAK_p, ℓ]
  simp only [Id.run, Std.Legacy.Range.forIn'_eq_forIn'_range', List.forIn'_pure_yield_eq_foldl,
    stringToState_lanesToString, List.foldl_attach, pure_bind]
  rw [show (12 + 2 * 6 - 24) = 0 by rfl, show [0:12 + 2 * 6].size = 24 by rfl,
    foldl_Rnd_lanesToState _ _ (by omega), stateToString_lanesToState]
  rfl

end rind.spec
