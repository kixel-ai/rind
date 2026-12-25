module
public import Trial.Forms.MemoryElement
@[expose] public section

/-! Loads of one element into every lane. -/

namespace Trial
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 1000
open Armv9 Register
/-- Copies of one element, in Sail and in the slice. -/
theorem replicated {z : BitVec u} (hv : v = u) (hv' : v' = u) (hc : c = k + 1) (hw : u * c = w) (hw' : w' = w) :
    ((Sail.BitVec.replicateBits (z.setWidth v) c).setWidth w).setWidth w' = (ArmPilot.lanes (fun _ => z.setWidth v') k).setWidth w' := by
  subst hv hv' hc hw hw'
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have : j % v' < v' := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at hj; omega)
  simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, lanes_getLsbD _ _ _ hj, Sail.BitVec.replicateBits,
    BitVec.getLsbD_replicate, this]

variable [Hooks] [El0]

theorem setReplicated {r r' : Nat} (hr : r' ≤ 31) (h : r = r') (hb : w ∈ [8, 16, 32, 64, 128]) {z : BitVec u} (hv : v = u) (hv' : v' = u)
    (hc : c = k + 1) (hw : u * c = w) (hw' : w' = w) : Refines Eq (Functions.V_set r w ((Sail.BitVec.replicateBits (z.setWidth v) c).setWidth w))
      (ArmPilot.V_set r' w' ((ArmPilot.lanes (fun _ => z.setWidth v') k).setWidth w')) := by
  subst h
  rw [← replicated hv hv' hc hw hw']
  subst hw'
  rw [BitVec.setWidth_eq]
  exact V_set hr hb

macro_rules | `(tactic| go1) => `(tactic| first
  | (atCall V_set; with_reducible refine Refines.bind (setReplicated (by side) rfl (by side) (by width) (by width) (by width) (by width) (by width)) ?_; intro _ _ _)
  | fail)

theorem replicateExec [Later j] {m : Nat} {m' : Int} (hn : n ≤ 31) (ht : t ≤ 31) (hm : m ≤ 31) (same : wb = true → m' = m) (hw : w = 64 ∨ w = 128)
    (he : e ∈ [8, 16, 32, 64]) (hs : s = e / 8) (hst : st = false) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_vector_single_no_wb w e i m' .MemOp_LOAD n nt true 4 t tag wb)
    (ArmPilot.execute_aarch64_instrs_memory_vector_single_no_wb w e m .MemOp_LOAD n nt' true 4 t tag' wb >>= checked j s st) := by
  heads
  unrolled 4
  simp only [ArmPilot.replicateLoads]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  tidy
  iterate 5 (go1 <;> tidy)
  refine Refines.bind (baseAddress hn) ?_
  intro _ _ e; subst e
  rcases hw with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl
  all_goals
    tidy
    repeat first
      | exact Refines.skip (anyReg _) fun _ _ => Refines.sample sampleFP (postIndex hn hm same (by value)).last
      | (go1 <;> tidy)

end Trial
