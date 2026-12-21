module
public import ArmPilot.Relation
public import ArmPilot.Scope
public import ArmPilot.Symbol
import Std.Tactic.BVDecide

/-!
Each legal instance can actually execute, including every scaled offset.
The EL0 relation and successful-execution premise admit the same witness.
-/

public section
namespace ArmPilot
open VG.AArch64

private def zero : State :=
  { gpr := fun _ => 0, sp := 0, mem := fun _ => 0, rd := [], wr := [⟨0, 65536⟩] }

private def machine (vl : VL) : Machine :=
  { x := fun _ => 0, sp := 0, pc := 0, nzcv := 0, dit := false, vl,
    z := fun _ => 0, mem := fun _ => 0 }

private theorem memory_ok (sz : Size) (t n : Reg) (off : Nat)
    (h : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    (∃ s, exec (.ldr sz t n off) zero = some s) ∧ (∃ s, exec (.str sz t n off) zero = some s) := by
  have h' : off < 4096 * sz.bytes := by cases sz <;> simp [Size.bytes] at * <;> omega
  have ok : VG.InRegions (zero.rd ++ zero.wr) (zero.gpr n + BitVec.ofNat 64 off) sz.bytes := by
    refine ⟨⟨0, 65536⟩, by simp [zero], ?_⟩
    simp [VG.Region.Contains, zero, BitVec.toNat_ofNat]
    cases sz <;> simp [Size.bytes] at * <;> omega
  have wr : VG.InRegions zero.wr (zero.gpr n + BitVec.ofNat 64 off) sz.bytes := ok
  simp only [exec, addr, ite_eq_left (And.intro h.1 h'), Option.bind_some, State.load,
    State.store, ite_eq_left ok, ite_eq_left wr]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private theorem stack_ok (t : Reg) (off : Nat) (h : off % 8 = 0 ∧ off / 8 < 4096) :
    (∃ s, exec (.ldrSp t off) zero = some s) ∧ (∃ s, exec (.strSp t off) zero = some s) := by
  have enc : off % 8 = 0 ∧ off < 32768 := by omega
  have wr : VG.InRegions zero.wr (zero.sp + BitVec.ofNat 64 off) 8 := by
    refine ⟨⟨0, 65536⟩, by simp [zero], ?_⟩
    simp [VG.Region.Contains, zero, BitVec.toNat_ofNat]
    omega
  have rd : VG.InRegions (zero.rd ++ zero.wr) (zero.sp + BitVec.ofNat 64 off) 8 := wr
  simp only [exec, ite_eq_left enc, State.load, State.store, ite_eq_left rd, ite_eq_left wr]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private theorem zero_related (vl : VL) : Related zero (machine vl) :=
  ⟨fun _ => rfl, rfl, rfl, rfl, fun _ => by simp [machine, zero], rfl⟩

private theorem buffer (len off : Nat) (h : off + len ≤ 65536) :
    VG.InRegions zero.wr (BitVec.ofNat 64 off) len := by
  refine ⟨⟨0, 65536⟩, by simp [zero], ?_⟩
  simp [VG.Region.Contains, BitVec.toNat_ofNat]
  omega

private theorem bytes_ok (t n : Reg) (off : Nat) (h : off < 4096) :
    (∃ s, exec (.ldrb t n off) zero = some s) ∧ (∃ s, exec (.strb t n off) zero = some s) := by
  have wr := buffer 1 off (by omega)
  have ok : VG.InRegions zero.wr (zero.gpr n + BitVec.ofNat 64 off) 1 := by
    rw [show zero.gpr n = 0#64 by rfl, BitVec.zero_add]; exact wr
  have rd : VG.InRegions (zero.rd ++ zero.wr) (zero.gpr n + BitVec.ofNat 64 off) 1 := ok
  have enc : off % 1 = 0 ∧ off < 4096*1 := by omega
  simp only [exec, addr, ite_eq_left enc, Option.bind_some, State.load, State.store,
    ite_eq_left ok, ite_eq_left rd]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private theorem quad_ok (t : VReg) (n : Reg) (off : Nat) (h : off % 16 = 0 ∧ off / 16 < 4096) :
    (∃ s, exec (.ldrq t n off) zero = some s) ∧ (∃ s, exec (.strq t n off) zero = some s) := by
  have wr := buffer 16 off (by omega)
  have ok : VG.InRegions zero.wr (zero.gpr n + BitVec.ofNat 64 off) 16 := by
    rw [show zero.gpr n = 0#64 by rfl, BitVec.zero_add]; exact wr
  have rd : VG.InRegions (zero.rd ++ zero.wr) (zero.gpr n + BitVec.ofNat 64 off) 16 := ok
  have enc : off % 16 = 0 ∧ off < 4096*16 := by omega
  simp only [exec, addr, ite_eq_left enc, Option.bind_some, State.load, State.store,
    ite_eq_left ok, ite_eq_left rd]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private theorem pair_ok (t u n : Reg) (off : Nat) (h : off % 8 = 0 ∧ off ≤ 504) :
    (t ≠ u → ∃ s, exec (.ldp t u n off) zero = some s) ∧
    (∃ s, exec (.stp t u n off) zero = some s) := by
  let p := zero.gpr n + BitVec.ofNat 64 off
  have wr : VG.InRegions zero.wr p 8 := by
    simpa [p, zero] using buffer 8 off (by omega)
  have wr' : VG.InRegions zero.wr (p + 8) 8 := by
    simpa [p, zero, BitVec.ofNat_add] using buffer 8 (off+8) (by omega)
  have rd : VG.InRegions (zero.rd ++ zero.wr) p 8 := wr
  have rd' : VG.InRegions (zero.rd ++ zero.wr) (p+8) 8 := wr'
  dsimp only [p] at wr wr' rd rd'
  constructor
  · intro ne
    simp only [exec, ite_eq_left (And.intro ne h), State.load, ite_eq_left rd, ite_eq_left rd']
    exact ⟨_, rfl⟩
  · simp only [exec, ite_eq_left h, State.store, ite_eq_left wr, Option.bind_some, ite_eq_left wr']
    exact ⟨_, rfl⟩

private theorem quad_store_ok (t u : VReg) (n : Reg) (off : Nat) (h : off % 16 = 0 ∧ off ≤ 1008) :
    ∃ s, exec (.stpq t u n off) zero = some s := by
  let p := zero.gpr n + BitVec.ofNat 64 off
  have wr : VG.InRegions zero.wr p 16 := by
    simpa [p, zero] using buffer 16 off (by omega)
  have wr' : VG.InRegions zero.wr (p + 16) 16 := by
    simpa [p, zero, BitVec.ofNat_add] using buffer 16 (off+16) (by omega)
  dsimp only [p] at wr wr'
  simp only [exec, ite_eq_left h, State.store, ite_eq_left wr, Option.bind_some, ite_eq_left wr']
  exact ⟨_, rfl⟩

set_option maxHeartbeats 1000000 in
theorem succeeds (i : Instr) (vl : VL) (hc : covered i) (hl : Legal i) :
    ∃ s a t, Related s a ∧ a.pc = 0 ∧ a.sp = 0 ∧ a.vl = vl ∧ exec i s = some t := by
  suffices ∃ t, exec i zero = some t by
    obtain ⟨t, ht⟩ := this
    exact ⟨zero, machine vl, t, zero_related vl, rfl, rfl, rfl, ht⟩
  have dup (a : VArr) (d : VReg) (r : Reg) : ∃ t, exec (.vop (.dup a d r)) zero = some t := by
    cases a <;> exact ⟨_, rfl⟩
  have ins (a : VArr) (d : VReg) (i : Nat) (r : Reg) (h : i < 128 / a.esize) :
      ∃ t, exec (.vop (.ins a d i r)) zero = some t := by
    cases a <;> simp [VArr.esize] at h <;> simp [exec, VOp.eval, h]
  have sq (d n m : VReg) : ∃ t, exec (.vop (.sqdmulh d n m)) zero = some t := by
    simp [exec, VOp.eval, sqdmulhLane, zero, vword]
  unfold covered at hc
  split at hc <;> first
    | contradiction
    | exact dup _ _ _
    | exact ins _ _ _ _ hl
    | exact sq _ _ _
    | exact ⟨_, rfl⟩
    | exact (memory_ok _ _ _ _ hl).1
    | exact (memory_ok _ _ _ _ hl).2
    | exact (pair_ok _ _ _ _ hl.2).1 hl.1
    | exact (pair_ok _ _ _ _ hl).2
    | exact quad_store_ok _ _ _ _ hl
    | exact (bytes_ok _ _ _ hl).1
    | exact (bytes_ok _ _ _ hl).2
    | exact (quad_ok _ _ _ hl).1
    | exact (quad_ok _ _ _ hl).2
    | exact (stack_ok _ _ hl).1
    | exact (stack_ok _ _ hl).2
    | simp only [Legal] at hl; simp [exec, VOp.eval, hl]
  · rename_i op _ _ _
    cases op <;> simp [zero, vhalf, VMulHOp.lane, sqdmulhHLane]
  · rename_i op _ _ _ _
    cases op <;> simp [zero, vhalf, VMulHOp.lane, sqdmulhHLane]

-- Separate region permissions from the actual register and memory contents.
-- The longest single access is the 32-byte LD2.
private theorem rind_ok (i : Rind.AArch64.Instr) (hc : rindCovered i) (hl : RindLegal i)
    (g : State) (vectors : g.v = fun _ => 0) (aligned : g.sp.toNat % 16 = 0)
    (writable : ∀ (p : VG.Addr) (n : Nat), n ≤ 32 → VG.InRegions g.wr p n) :
    ∃ t, Rind.AArch64.exec i ⟨g, 0⟩ = some t := by
  have readable (p : VG.Addr) (n : Nat) (h : n ≤ 32) : VG.InRegions (g.rd ++ g.wr) p n := by
    obtain ⟨r, mem, ok⟩ := writable p n h
    exact ⟨r, List.mem_append_right _ mem, ok⟩
  have count (k : Nat) (h : 1 ≤ k ∧ k ≤ 4) : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have bound (sz : Size) : sz.bytes ≤ 32 := by cases sz <;> decide
  -- Case on the constructor instead of splitting the long `rindCovered` match, which
  -- exceeds the recursion depth. Uncovered forms reduce `hc` to `false = true`.
  cases i <;> first
    | exact absurd (show false = true from hc) (by decide)
    | simp only [RindLegal] at hl
  all_goals
    try rcases count _ hl with rfl | rfl | rfl | rfl
  all_goals
    simp (disch := first | apply bound | decide) [Rind.AArch64.exec, Rind.AArch64.ldVecs, Rind.AArch64.stVecs, Rind.AArch64.ldReps,
      Rind.AArch64.ldQ, Rind.AArch64.stQ, Rind.AArch64.ldD, Rind.AArch64.stD, hl,
      Rind.AArch64.loadPairW, guard, Rind.AArch64.FrameBase.aligned, Rind.AArch64.Base.aligned,
      Rind.AArch64.Base.addr, State.load, State.store, State.setV,
      aligned, readable, writable, vectors]
  all_goals first | rfl | exact ⟨_, _, rfl, rfl⟩

theorem rindSucceeds (i : Rind.AArch64.Instr) (vl : VL) (hc : rindCovered i) (hl : RindLegal i) :
    ∃ s a t, RindRelated s a ∧ a.pc = 0 ∧ a.sp = 0 ∧ a.vl = vl ∧ Rind.AArch64.exec i s = some t := by
  -- Two overlapping modular regions cover reads and writes across zero too.
  let g := { zero with wr := [⟨0, 2^64⟩, ⟨-32, 64⟩] }
  have rel : RindRelated ⟨g, 0⟩ (machine vl) := by
    have h := zero_related vl
    exact ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, h.mem⟩, rfl⟩
  have ok : ∀ (p : VG.Addr) (n : Nat), n ≤ 32 → VG.InRegions g.wr p n := by
    intro p n h
    simp [g, VG.InRegions, VG.Region.Contains, BitVec.toNat_sub]
    omega
  obtain ⟨t, ht⟩ := rind_ok i hc hl g rfl rfl ok
  exact ⟨_, _, t, rel, rfl, rfl, rfl, ht⟩

/-- Place ADRP on the page of S+A to witness the signed displacement premise. -/
theorem adrOffsetSucceeds (d : Reg) (name : String) (off : Nat) (vl : VL) :
    ∃ s a t, RindRelated s a ∧ a.vl = vl ∧ a.pc.toNat % 4 = 0 ∧
      Rind.AArch64.exec (.adrOffset d name off) s = some t ∧
      let p := s.vg.syms name + BitVec.ofNat 64 off
      ((delta a.pc p).setWidth 21).signExtend 64 = delta a.pc p := by
  let p := zero.syms name + BitVec.ofNat 64 off
  let a := { machine vl with pc := page p }
  have h := zero_related vl
  refine ⟨⟨zero, 0⟩, a, _, ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, h.mem⟩, rfl⟩, rfl, ?_, rfl, ?_⟩
  · change (page p).toNat % 4 = 0
    rw [show 4 = 2^2 by decide, ← BitVec.toNat_setWidth]
    have z : (page p).setWidth 2 = 0 := by unfold page; bv_decide
    rw [z]; rfl
  · change ((delta (page p) p).setWidth 21).signExtend 64 = delta (page p) p
    have z : delta (page p) p = 0 := by
      unfold delta page
      bv_decide
    rw [z]; rfl

theorem frameSucceeds (i : Instr) (vl : VL) (hc : frame i) (hl : Legal i) :
    ∃ s a t, Related s a ∧ a.sp.toNat % 16 = 0 ∧ a.vl = vl ∧
      (push i s = some t ∨ pop i s s = some t) := by
  let start (n : Nat) : State := { zero with sp := 4096, wr := [⟨4096, n⟩] }
  let a := { machine vl with sp := 4096 }
  have aligned : a.sp.toNat % 16 = 0 := by change (4096 : BitVec 64).toNat % 16 = 0; decide
  have h (n) : Related (start n) a := by
    have r := zero_related vl
    exact ⟨r.gpr, rfl, r.nzcv, r.dit, r.low, r.mem⟩
  unfold frame at hc
  split at hc
  · exact ⟨_, a, _, h 16, aligned, rfl, .inl rfl⟩
  · exact ⟨_, a, _, h 16, aligned, rfl, .inr rfl⟩
  · rename_i n
    simp only [Legal] at hl
    have ok : 0 < n ∧ n < 4096 ∧ n % 16 = 0 ∧ n ≤ (start 16).sp.toNat :=
      ⟨hl.1, hl.2.1, hl.2.2, Nat.le_of_lt hl.2.1⟩
    have done : ∃ t, push (.alloc n) (start 16) = some t := by
      rw [push, ite_eq_left ok]
      exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := done
    exact ⟨_, a, t, h 16, aligned, rfl, .inl ht⟩
  · rename_i n
    simp only [Legal] at hl
    have done : ∃ t, pop (.free n) (start n) (start n) = some t := by
      rw [pop, ite_eq_left ⟨hl.1, hl.2.1, hl.2.2, rfl, rfl, rfl⟩]
      exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := done
    exact ⟨_, a, t, h n, aligned, rfl, .inr ht⟩
  · contradiction

open VG in
/-- Even an empty callee refutes forward simulation for an arbitrary VG run.
BL at zero writes four to x30, while VG's all-zero unknown stream supplies zero. -/
theorem callMismatch :
    ∃ s a u b, Related s a ∧ Exec isa (.call "leaf" (.block [])) s [] u ∧
      step execute 0x94000002 a = some b ∧
      ∀ c, step execute 0xd65f03c0 b = some c → ¬ Related u c := by
  let a := machine .b128
  let b := linked a 8
  refine ⟨zero, a, zero, b, zero_related _, ?_, rfl, ?_⟩
  · have eq : call zero = some zero := by
      simp [call, zero]
    exact Exec.call (M := isa) (s := zero) (s₁ := zero) (s₂ := zero) (t := [])
      (body := .block []) eq (.block rfl) rfl
  · intro c hc h
    have same : c = { b with pc := b.x 30 } := Option.some.inj hc.symm
    subst c
    have bad : (4 : BitVec 64) = 0 := h.gpr .x30
    contradiction

end ArmPilot
