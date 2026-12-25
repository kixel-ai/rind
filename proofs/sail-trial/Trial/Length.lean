module
public import Trial.Reads
@[expose] public section

/-! Arm's search for the vector length: the largest power of two up to the one asked for. -/

namespace Trial
open scoped Sail
open Armv9 Register Functions
set_option autoImplicit true
theorem pow_cast (n : Nat) : ((2 : Int) ^ (n : Int)) = ((2 ^ n : Nat) : Int) := by
  show (2 : Int) ^ ((n : Int).nat!) = _
  rw [nat!_natCast, Int.natCast_pow]; rfl
theorem ReadsE.mono [Hooks] {v : Values} {p : Armv9.SailME ε α} {E E' : ε → Prop} {P P' : α → Prop} (h : ReadsE v p E P) (e : ∀ a, E a → E' a) (k : ∀ a, P a → P' a) : ReadsE v p E' P' :=
  Reads.mono h fun a q => by cases a <;> first | exact e _ q | exact k _ q
section
variable [Hooks] {v : Values}
/-- Sail's search for the first power of two past `x`. -/
theorem count {x : Nat} (h : 0 < x) (d n : Nat) (e : n + d = x.log2 + 1) (pos : 0 < n) :
      (forIn Lean.Loop.mk (n : Int) (fun _ s => if decide ((x : Int) ≥ (2 : Int) ^ s) = true then Pure.pure (.yield (s + 1)) else Pure.pure (.done s)) :
        Armv9.SailM Int) = Pure.pure ((x.log2 + 1 : Nat) : Int) := by
  induction d generalizing n with
  | zero =>
    have : x < 2 ^ n := by have := Nat.lt_log2_self (n := x); rwa [show n = x.log2 + 1 by omega]
    rw [loop_eq]
    simp only [pow_cast, ge_iff_le, Int.ofNat_le, Nat.not_le.mpr this, decide_false, Bool.false_eq_true, ite_false, pure_bind]
    exact congrArg _ (congrArg _ e)
  | succ d ih =>
    have : 2 ^ n ≤ x := (Nat.le_log2 (by omega)).mp (by omega)
    rw [loop_eq]; simp only [pow_cast, ge_iff_le, Int.ofNat_le, this, decide_true, ite_true, pure_bind]; exact ih (n + 1) (by omega) (by omega)
theorem floorPow2 {x : Nat} (h : 0 < x) : Reads v (FloorPow2 x) (· = 2 ^ x.log2) := by
  unfold FloorPow2
  refine Reads.bind (Reads.assert (by simp)) fun _ _ => ?_
  rw [ite_eq_right (by simp; omega)]
  have := count h x.log2 1 (by omega) (by omega)
  simp only [Int.natCast_one] at this
  simp only [this, pure_bind, show ((x.log2 + 1 : Nat) : Int) - 1 = (x.log2 : Int) by omega, pow_cast]
  exact Reads.bind (Reads.assert (decide_eq_true (Int.natCast_nonneg _))) fun _ _ => Reads.pure (nat!_natCast _)
def isPow2 (x : Nat) : Bool := 2 ^ x.log2 == 2 ^ (x - 1).log2 * 2
theorem pow2 {x : Nat} (h : 1 < x) : Reads v (IsPow2 x) (· = isPow2 x) := by
  unfold IsPow2 CeilPow2
  rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
  refine Reads.bind (floorPow2 (by omega)) fun a e => ?_
  subst e
  dsimp only
  rw [show (x : Int) - 1 = ((x - 1 : Nat) : Int) by omega]
  simp only [bind_assoc, pure_bind]
  refine Reads.bind (floorPow2 (by omega)) fun a e => ?_
  subst e
  exact Reads.pure (congrArg _ rfl)
/-- The largest power of two up to `k + 1`, less 1. -/
def fit : Nat → Nat
  | 0 => 0
  | k + 1 => if isPow2 (128 * (k + 2)) then k + 1 else fit k
omit [Hooks] in
theorem sizes : ∀ k < 16, isPow2 (128 * (k + 1)) = true → k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 15 := by decide
omit [Hooks] in
theorem fit_size : ∀ k < 16, fit k = 0 ∨ fit k = 1 ∨ fit k = 3 ∨ fit k = 7 ∨ fit k = 15 := by decide
omit [Hooks] in
theorem aligned : ∀ k < 16, (Align_int (128 * ((k : Nat) + 1)) 128 == (128 * ((k : Nat) + 1) : Int)) = true := by decide
/-- Sail's search for the largest supported length up to the one asked for. -/
theorem longest (k : Nat) (h : k < 16) {P : Int → Prop} (last : fit k = 0 → P 128) : ReadsE v (forIn Lean.Loop.mk (128 * ((k : Int) + 1)) fun _ s =>
      if decide (s > 128) = true then do
        let p ← liftM (IsPow2 s)
        if p = true then do
          liftM (sail_assert (s == 128 || s == 256 || s == 512 || s == 1024 || s == 2048) text)
          let x ← SailME.throw s
          Pure.pure (ForInStep.yield x)
        else do
          Pure.pure (ForInStep.yield (s - 128))
      else Pure.pure (ForInStep.done s)) (· = 128 * ((fit k : Int) + 1)) P := by
  induction k with
  | zero => rw [loop_eq]; exact ReadsE.pure (last rfl)
  | succ k ih =>
    rw [loop_eq, ite_eq_left (by simp; omega)]
    simp only [bind_assoc]
    refine ReadsE.bind (ReadsE.lift (by exact_mod_cast pow2 (x := 128 * (k + 2)) (by omega))) fun b e => ?_
    subst e
    split
    · rename_i yes
      simp only [bind_assoc]
      refine ReadsE.bind (ReadsE.lift (Reads.assert ?_)) fun _ _ => ?_
      · rcases sizes _ h yes with h | h | h | h | h <;> simp_all
      · refine ReadsE.bind (Q := fun _ => False) (ReadsE.throw ?_) fun _ e => e.elim
        rw [fit, ite_eq_left yes]
    · rename_i no
      simp only [pure_bind]
      have : fit (k + 1) = fit k := by rw [fit, ite_eq_right no]
      rw [this] at last ⊢
      rw [show 128 * (((k + 1 : Nat) : Int) + 1) - 128 = 128 * ((k : Int) + 1) by omega]
      exact ih (by omega) last
theorem sveLength (k : Nat) (h : k < 16) : Reads v (ImplementedSVEVectorLength (128 * ((k : Int) + 1))) (· = 128 * ((fit k : Int) + 1)) := by
  unfold ImplementedSVEVectorLength MaxImplementedVL
  refine Reads.run ?_
  dsimp only
  refine ReadsE.bind (ReadsE.lift (pow2 (x := 2048) (by omega))) fun _ e => ?_
  subst e
  refine ReadsE.bind (ReadsE.lift (Reads.assert (by decide))) fun _ _ => ?_
  have small : min (128 * ((k : Int) + 1)) (Functions.MAX_VL : Int) = 128 * ((k : Int) + 1) := by
    simp only [Functions.MAX_VL]; omega
  rw [small]
  refine ReadsE.bind (ReadsE.lift (Reads.assert ?_)) fun _ _ => ?_
  · rw [aligned k h, Bool.and_true, Bool.and_eq_true]; constructor <;> (rw [decide_eq_true_eq]; omega)
  simp only [bind_assoc, pure_bind]
  refine ReadsE.bind (longest k h (P := fun s => s = 128 * ((fit k : Int) + 1)) (by intro e; rw [e]; rfl)) fun _ e => ?_
  subst e
  refine ReadsE.bind (ReadsE.lift (Reads.assert ?_)) fun _ _ => ReadsE.pure rfl
  rcases fit_size _ h with h | h | h | h | h <;> simp [h]
theorem smeLength (k : Nat) (h : k < 16) (m : v .__max_implemented_smeveclen ∈ [128, 256, 512, 1024, 2048]) :
    Reads v (ImplementedSMEVectorLength (128 * ((k : Int) + 1))) fun _ => True := by
  unfold ImplementedSMEVectorLength MaxImplementedSVL
  refine Reads.run ?_
  refine ReadsE.bind (ReadsE.lift (Reads.reg _)) fun _ e => ?_
  subst e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  refine ReadsE.bind (ReadsE.lift (Reads.assert (by rcases m with h | h | h | h | h <;> simp [h]))) fun _ _ => ?_
  obtain ⟨j, hj, e⟩ : ∃ j : Nat, j < 16 ∧ min (128 * ((k : Int) + 1)) (v .__max_implemented_smeveclen) = 128 * ((j : Int) + 1) := by
    rcases m with h | h | h | h | h <;> rw [h]
    · exact ⟨min k 0, by omega, by omega⟩
    · exact ⟨min k 1, by omega, by omega⟩
    · exact ⟨min k 3, by omega, by omega⟩
    · exact ⟨min k 7, by omega, by omega⟩
    · exact ⟨min k 15, by omega, by omega⟩
  dsimp only
  rw [e]
  refine ReadsE.bind (ReadsE.lift (Reads.assert ?_)) fun _ _ => ?_
  · rw [aligned j hj, Bool.and_true, Bool.and_eq_true]; constructor <;> (rw [decide_eq_true_eq]; omega)
  simp only [bind_assoc, pure_bind, SupportedPowerTwoSVL, Bool.and_true, ite_true]
  refine ReadsE.bind ((longest j hj (P := fun _ => True) fun _ => trivial).mono (fun _ _ => trivial) fun _ _ => trivial) fun _ _ => ?_
  rw [loop_eq]
  split
  · simp only [bind_assoc]
    refine ReadsE.bind (ReadsE.lift (Reads.assert rfl)) fun _ _ => ?_
    exact ReadsE.bind (Q := fun _ => False) (ReadsE.throw trivial) fun _ e => e.elim
  · exact ReadsE.pure trivial
end
end Trial
