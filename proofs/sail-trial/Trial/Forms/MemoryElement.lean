module
public import Trial.Forms.MemoryVectorRules
public import Trial.Lanes
@[expose] public section

/-! Loads and stores of one vector element. -/

namespace Trial
set_option maxHeartbeats 4000000
open Armv9 Register
@[sail] theorem nextRegister (t : Nat) : Functions.fmod_int ((t : Int) + 1) 32 = (((t + 1) % 32 : Nat) : Int) := by
  simp only [Functions.fmod_int, Functions.fdiv_int]
  rw [ite_eq_right (by simp; omega), ite_eq_right (by simp)]
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega

@[sail] theorem copies (a b : Nat) : (Int.ediv a b).nat! = a / b := nat!_natCast (a / b)

variable [Hooks] [El0]

/-- A loop of a few known steps. -/
scoped macro "unrolled " k:num : tactic => `(tactic| simp only [loop _ $k rfl, show (List.range 4).map Int.ofNat = [0, 1, 2, 3] from rfl,
  show (List.range 2).map Int.ofNat = [0, 1] from rfl, show (List.range 1).map Int.ofNat = [0] from rfl, List.forIn_cons, List.forIn_nil])

omit [Hooks] [El0] in
@[sail high] theorem replaceWord (x : BitVec 128) (y : BitVec (8 * 4)) :
    ArmPilot.replaceBits x lo y = Sail.BitVec.updateSubrange' x lo 32 (y.setWidth 32) := by
  rw [replaceBits]; congr 1

macro_rules | `(tactic| value) => `(tactic| (simp (disch := width) only [sail]; exact BitVec.setWidth_eq _))

/-- The base register's new value: past the registers, or by a register's amount. -/
theorem postIndex {n m : Nat} {m' : Int} {a o o' : BitVec 64} (hn : n ≤ 31) (hm : m ≤ 31) (same : wb = true → m' = m) (ho : o = o') : Refines Eq
    (if wb = true then (if (m' != 31) = true then Functions.X_read m' 64 else Pure.pure o) >>= fun x =>
      if (n == 31) = true then Functions.SP_set (a + x) else Functions.X_set n 64 (a + x) else Pure.pure ())
    (if wb = true then (if (m != 31) = true then ArmPilot.X_read m 64 else Pure.pure o') >>= fun x =>
      if (n == 31) = true then ArmPilot.SP_set (a + x) else ArmPilot.X_set n 64 (a + x) else Pure.pure ()) := by
  subst ho
  split
  · next h =>
    cases same h
    refine Refines.bind (R := Eq) ?_ ?_
    · rw [show ((m : Int) != 31) = (m != 31) by rw [Bool.eq_iff_iff]; simp only [bne_iff_ne]; omega]
      split
      · exact X_read hm (by simp)
      · exact .pure rfl
    · intro x _ e; subst e
      split
      · exact SP_set
      · exact X_set hn (by simp)
  · exact .pure rfl

theorem loadLaneExec [Later j] {i : Nat} (hn : n ≤ 31) (ht : t ≤ 31) (hi : i < 4) (hs : s = 4) (hst : st = false) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_vector_single_no_wb w 32 i m .MemOp_LOAD n nt false 1 t tag false)
    (ArmPilot.execute_aarch64_instrs_memory_vector_single_no_wb_lane w' 32 i m' .MemOp_LOAD n nt' false 1 t tag' false >>= checked j s st) := by
  heads
  unrolled 1
  have lane (x : BitVec 128) := elem_read x i 32 (by omega) (by decide)
  have set (x : BitVec 128) y := elem_set x i 32 y (by omega) (by decide)
  simp only [Int.ofNat_eq_natCast] at lane set
  tidy
  simp only [set, pure_bind]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> go

theorem storeLaneExec [Later j] {i : Nat} (hn : n ≤ 31) (ht : t ≤ 31) (hi : i < 4) (hs : s = 4) (hst : st = true) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_vector_single_no_wb w 32 i m .MemOp_STORE n nt false 1 t tag false)
    (ArmPilot.execute_aarch64_instrs_memory_vector_single_no_wb_lane_store w' 32 i m' .MemOp_STORE n nt' false 1 t tag' false >>= checked j s st) := by
  heads
  unrolled 1
  have lane (x : BitVec 128) := elem_read x i 32 (by omega) (by decide)
  have set (x : BitVec 128) y := elem_set x i 32 y (by omega) (by decide)
  simp only [Int.ofNat_eq_natCast] at lane set
  tidy
  simp only [lane, pure_bind]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> go

end Trial
