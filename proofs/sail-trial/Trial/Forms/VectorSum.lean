module
public import Trial.Vector
@[expose] public section

/-! Sums across a register. -/

namespace Trial
open Armv9
set_option maxHeartbeats 1000000
set_option autoImplicit true

theorem ofInt_sum (a b : Nat) : (a : Int) + b = ((a + b : Nat) : Int) := (Int.natCast_add a b).symm

variable [Hooks] [El0]

theorem sumLongExec (hd : d ≤ 31) (hn : n ≤ 31)
    (h : (D, w, k) ∈ [(64, 8, 8), (128, 8, 16), (64, 16, 4), (128, 16, 8), (128, 32, 4)]) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_reduce_add_long d D (k : Nat) w n u)
    (ArmPilot.execute_aarch64_instrs_vector_reduce_add_long d D k w n u) := by
  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
  cases u
  · body; go
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (
    body; widths; go; unroll
    exact V_set' ‹_› (by simp) (by
      simp only [ArmPilot.sumLanes, ofInt_sum, BitVec.ofInt_natCast, ite_true]
      closed
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      closed
      exact congrArg (BitVec.ofNat _) (by omega)))

omit [Hooks] [El0] in
theorem sumLanes_split (x : BitVec N) (a b w : Nat) (hb : hi = b * w) (ha : lo = a * w) (hm : mid = a * w) :
    ArmPilot.sumLanes x (a + b) w = ArmPilot.sumLanes (x.extractLsb' 0 lo) a w + ArmPilot.sumLanes (x.extractLsb' mid hi) b w := by
  subst hb ha hm
  have part {lo n k : Nat} (h : k < n) : (x.extractLsb' lo (n * w)).extractLsb' (k * w) w = x.extractLsb' (lo + k * w) w := by
    have := Nat.mul_le_mul_right w (show k + 1 ≤ n from h)
    rw [Nat.succ_mul] at this
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [hj, Nat.add_assoc, show k * w + j < n * w by omega]
  simp only [ArmPilot.sumLanes, List.range_add, List.map_append, List.map_map, List.sum_append]
  congr 2
  · exact List.map_congr_left fun k h => by rw [part (List.mem_range.mp h), Nat.zero_add]
  · exact List.map_congr_left fun k h => by simp only [Function.comp]; rw [part (List.mem_range.mp h), Nat.add_mul]

theorem reduce (hw : w = 8 ∨ w = 16 ∨ w = 32) : ∀ j {N} (x : BitVec N), N = 2 ^ j * w →
    Reports (Functions.Reduce__1 .ReduceOp_ADD x w altFP) (· = .ofNat w (ArmPilot.sumLanes x (2 ^ j) w)) := by
  intro j
  induction j with
  | zero =>
    intro N x h; rw [Functions.Reduce__1]; simp only [Nat.pow_zero, Nat.one_mul] at h; subst h
    tidy; go1; tidy; go1; tidy
    rw [ite_eq_left (by simp)]
    exact .pure (by simp [ArmPilot.sumLanes, List.range_succ])
  | succ j ih =>
    intro N x h; rw [Functions.Reduce__1]
    have big : w ≤ 2 ^ j * w := Nat.le_mul_of_pos_left w (Nat.two_pow_pos j)
    rw [Nat.pow_succ, Nat.mul_right_comm] at h
    have half : ((N : Int).ediv 2).nat! = 2 ^ j * w := by
      rw [show (N : Int).ediv 2 = ((2 ^ j * w : Nat) : Int) by show (N : Int) / 2 = _; omega]; rfl
    have top : ((N : Int) - 1).nat! = N - 1 := by rw [nat!_eq (by omega)]; omega
    have low : ((N : Int).ediv 2 - 1).nat! = 2 ^ j * w - 1 := by
      rw [show (N : Int).ediv 2 = ((2 ^ j * w : Nat) : Int) by show (N : Int) / 2 = _; omega, nat!_eq (by omega)]; omega
    tidy; go1; tidy; go1; tidy
    rw [ite_eq_right (by simp; omega)]
    refine Refines.skip (ih _ (by omega)) ?_; intro _ e; subst e
    refine Refines.skip (ih _ (by omega)) ?_; intro _ e; subst e
    refine .pure ?_
    rw [Nat.pow_succ, Nat.mul_two, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat w) (sumLanes_split x _ _ w (by omega) (by omega) half).symm

/-- Sail asks how to add floating-point numbers, whatever it adds. -/
theorem reduce' (hw : w = 8 ∨ w = 16 ∨ w = 32) (h : N = 2 ^ j * w) (x : BitVec N) :
    Reports (Functions.Reduce .ReduceOp_ADD x w) (· = .ofNat w (ArmPilot.sumLanes x (2 ^ j) w)) := by
  unfold Functions.Reduce
  simp only [bind_assoc, pure_bind]
  refine Refines.skip HaveAltFP fun _ _ => ?_
  refine Refines.skip UsingAArch32 fun _ _ => ?_
  refine Refines.skip readFPCR fun _ _ => ?_
  exact reduce hw j x h

theorem sumExec (hd : d ≤ 31) (hn : n ≤ 31)
    (h : (D, w) ∈ [(64, 8), (128, 8), (64, 16), (128, 16), (128, 32)]) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_reduce_add_simd d D w n .ReduceOp_ADD)
    (ArmPilot.execute_aarch64_instrs_vector_reduce_add_simd d D w n) := by
  obtain ⟨hw, hD, j, hj⟩ : (w = 8 ∨ w = 16 ∨ w = 32) ∧ (D = 64 ∨ D = 128) ∧ ∃ j, D = 2 ^ j * w ∧ D / w = 2 ^ j := by
    simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp, by simp, 3, by simp⟩
    · exact ⟨by simp, by simp, 4, by simp⟩
    · exact ⟨by simp, by simp, 2, by simp⟩
    · exact ⟨by simp, by simp, 3, by simp⟩
    · exact ⟨by simp, by simp, 2, by simp⟩
  body; go
  refine Refines.skip (reduce' hw hj.1 _) ?_; intro _ e
  exact V_set' ‹_› (by simp; omega) (by rw [e, hj.2])

def isSum : ArmPilot.Fields → Bool
  | .addv .. | .uaddlv .. => true
  | _ => false

theorem sum : ∀ f, isSum f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form fields size Q by [sumLongExec, sumExec]

end Trial
