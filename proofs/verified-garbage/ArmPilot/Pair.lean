module
public import ArmPilot.Transfer
public import ArmPilot.PairWords
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG VG.AArch64

private theorem scaled (off : Nat) (h : off % 8 = 0 ∧ off < 512) :
    sign_extend (BitVec.ofNat 7 (off / 8)) 64 <<< 3 = BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  simp [sign_extend, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  split <;> omega

private theorem negative (off : Nat) (h : off % 16 = 0 ∧ 0 < off ∧ off ≤ 512) :
    sign_extend (BitVec.ofNat 7 ((128 - off / 8) % 128)) 64 <<< 3 = -BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  simp [sign_extend, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  split <;> omega

private theorem signed (off : Int) (h : off % 16 = 0 ∧ -1024 ≤ off ∧ off < 1024) :
    sign_extend (BitVec.ofNat 7 ((off / 16) % 128).toNat) 64 <<< 4 = BitVec.ofInt 64 off := by
  apply BitVec.eq_of_toNat_eq
  simp [sign_extend, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, Nat.shiftLeft_eq]
  split <;> omega

private theorem storeTwo {s a} (h : Related s a) (p : Addr) (n : Nat) (x y : BitVec (8*n)) :
    let q := p + BitVec.ofNat 64 n
    let m := (s.mem.write p n x).write q n y
    Result { s with mem := m } a { a with mem := m, trace := (a.trace ++ [p]) ++ [q] } [p,q] :=
  ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, rfl⟩, ⟨rfl, rfl, rfl, by simp⟩, rfl⟩

private theorem loadTwo {s a} (h : Related s a) (p : Addr) (t u : Reg) :
    let q := p + 8
    let x := s.mem.read p 8
    let y := s.mem.read q 8
    Result ((s.write .x t x).write .x u y) a
      { (a.writeX t.index x).writeX u.index y with trace := (a.trace ++ [p]) ++ [q] } [p,q] := by
  intro q x y
  have r := update (h.write .x t x) u y
  exact ⟨⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩, ⟨r.x18, r.vl, r.pc, by simp⟩, r.x29⟩

private theorem stack {s a b xs} (r : Result s a b xs) (p : Addr) :
    Result { s with sp := p } a { b with sp := p } xs :=
  ⟨⟨r.gpr, rfl, r.nzcv, r.dit, r.low, r.mem⟩, ⟨r.x18, r.vl, r.pc, r.trace⟩, r.x29⟩

theorem pair_store (t u n : Reg) (off : Nat) (hl : off % 8 = 0 ∧ off ≤ 504) :
    Refines execute (.stp t u n off) := by
  apply (pair_words t u n off hl).2.1.refines rfl
  intro s a b h _ ok
  simp only [exec, ite_eq_left hl, State.store, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, _, rfl⟩ := ok
  let p := s.gpr n + BitVec.ofNat 64 off
  refine ⟨_, ?_, storeTwo h p 8 (s.gpr t) (s.gpr u)⟩
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, X_set, normal, p,
    ← h.gpr, ← h.mem, ← scaled off (by omega)]
  rfl

theorem pair_load (t u n : Reg) (off : Nat) (hl : t ≠ u ∧ off % 8 = 0 ∧ off ≤ 504) :
    Refines execute (.ldp t u n off) := by
  apply (pair_words t u n off hl.2).1.refines rfl
  intro s a b h _ ok
  simp only [exec, ite_eq_left hl, State.load, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  have ne : (t.index == u.index) = false := by simp [gpr_inj, hl.1]
  let p := s.gpr n + BitVec.ofNat 64 off
  refine ⟨_, ?_, loadTwo h p t u⟩
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, X_set, normal, ne, p,
    ← h.gpr, ← h.mem, ← scaled off (by omega)]
  rfl

theorem pair_post (t u n : Reg) (off : Nat)
    (hl : t ≠ u ∧ t ≠ n ∧ u ≠ n ∧ off % 8 = 0 ∧ off < 512) :
    RindRefines execute (.ldpPost t u n off) := by
  apply (pair_words t u n off (by omega)).2.2.1.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, ite_eq_left hl, State.load, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  have tu : (t.index == u.index) = false := by simp [gpr_inj, hl.1]
  have tn : (t.index == n.index) = false := by simp [gpr_inj, hl.2.1]
  have un : (u.index == n.index) = false := by simp [gpr_inj, hl.2.2.1]
  let p := s.vg.gpr n
  refine ⟨_, ?_, liftResult h (update (loadTwo h.toRelated p t u) n (p + BitVec.ofNat 64 off))⟩
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, X_set, normal, tu, tn, un, p,
    ← h.gpr, ← h.mem, ← scaled off hl.2.2.2]
  rfl

theorem pair_zero (t : Reg) (off : Nat) (hl : off % 8 = 0 ∧ off < 512) :
    RindRefines execute (.stpZr t off) := by
  apply (pair_words t t t off (by omega)).2.2.2.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.store, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨⟨aligned, _⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.sp + BitVec.ofNat 64 off
  refine ⟨_, ?_, liftResult h (storeTwo h.toRelated p 8 (s.vg.gpr t) 0)⟩
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, normal, p,
    ← h.gpr, ← h.mem, ← h.sp, ← scaled off hl]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
  rfl

private theorem frame_word : RindDecodes .stpFrame (.stpPre 29 31 30 126 0 2) :=
  ⟨0xa9bf7bfd, rfl, rfl⟩

private theorem frame_run (a : Machine) (al : a.sp.toNat % 16 = 0) (off : BitVec 7) :
    let p := a.sp + (sign_extend off 64 <<< 3)
    let m := (Mem.write a.mem p 8 (a.x 29)).write (p+8) 8 (a.x 30)
    execute (.stpPre 29 31 30 off 0 2) a =
      some { a with sp := p, mem := m, trace := (a.trace ++ [p]) ++ [p+8] } := by
  simp only [execute, run, decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx,
    execute_aarch64_instrs_memory_pair_general_post_idx]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend, X_read]
  rfl

private theorem frame_offset (sp : BitVec 64) : sp - 16 = sp + (sign_extend (126 : BitVec 7) 64 <<< 3) := by
  unfold sign_extend
  bv_decide

theorem pair_frame : RindRefines execute .stpFrame := by
  apply frame_word.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.store, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨aligned, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.sp - 16
  have addr : s.vg.sp - 8 = p + 8 := by unfold p; bv_decide
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  simp only [Rind.AArch64.addrs, accesses, addr]
  refine ⟨_, ?_, liftResult h (stack (storeTwo h.toRelated p 8 s.x29 (s.vg.gpr .x30)) p)⟩
  rw [frame_run a al, ← frame_offset, h.sp, h.fp, h.mem, ← h.gpr]
  rfl

private theorem loadVec {s a} (h : Related s a) (p q : Addr) (t u : VReg) (n : Nat) :
    let x := s.mem.read p n
    let y := s.mem.read q n
    Result ((s.setV t (x.setWidth 128)).setV u (y.setWidth 128)) a
      { (a.writeZ t.index (x.setWidth 2048)).writeZ u.index (y.setWidth 2048) with
        trace := (a.trace ++ [p]) ++ [q] } [p,q] := by
  intro x y
  have r := h.setV t (x.setWidth 2048)
  have v := r.toRelated.setV u (y.setWidth 2048)
  simp only [BitVec.setWidth_setWidth_of_le _ (show 128 ≤ 2048 by decide)] at v
  exact ⟨⟨v.gpr, v.sp, v.nzcv, v.dit, v.low, v.mem⟩, ⟨rfl, rfl, rfl, by simp⟩, rfl⟩

theorem double_load (t u : VReg) (off : Nat) (hl : t ≠ u ∧ off % 8 = 0 ∧ off < 512) :
    RindRefines execute (.ldpD t u off) := by
  apply (double_words t u off (by omega)).1.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, Rind.AArch64.ldD, State.load, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some,
    Option.some.injEq] at ok
  obtain ⟨⟨aligned, _⟩, _, ⟨_, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩, rfl⟩ := ok
  let p := s.vg.sp + BitVec.ofNat 64 off
  refine ⟨_, ?_, liftResult h (loadVec h.toRelated p (p+8) t u 8)⟩
  have ne : (t.index == u.index) = false := by simp [vec_inj, hl.1]
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  simp only [execute, run, decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset,
    execute_aarch64_instrs_memory_pair_simdfp_post_idx, vec_nat, ne, p, ← h.sp, ← h.mem, ← scaled off hl.2]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
  rfl

theorem double_post (t u : VReg) (off : Nat) (hl : t ≠ u ∧ off % 16 = 0 ∧ off < 512) :
    RindRefines execute (.ldpDPost t u off) := by
  apply (double_words t u off (by omega)).2.2.1.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, Rind.AArch64.ldD, State.load, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some,
    Option.some.injEq] at ok
  obtain ⟨⟨aligned, _⟩, _, ⟨_, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩, rfl⟩ := ok
  let p := s.vg.sp
  refine ⟨_, ?_, liftResult h (stack (loadVec h.toRelated p (p+8) t u 8) (p + BitVec.ofNat 64 off))⟩
  have ne : (t.index == u.index) = false := by simp [vec_inj, hl.1]
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  simp only [execute, run, decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx,
    execute_aarch64_instrs_memory_pair_simdfp_post_idx, vec_nat, ne, p, ← h.sp, ← h.mem, ← scaled off (by omega)]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
  rfl

theorem double_store (t u : VReg) (off : Nat) (hl : off % 8 = 0 ∧ off < 512) :
    RindRefines execute (.stpD t u off) := by
  apply (double_words t u off (by omega)).2.1.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, Rind.AArch64.stD, State.store, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨⟨aligned, _⟩, _, ⟨_, ⟨_, rfl⟩, _, rfl⟩, rfl⟩ := ok
  let p := s.vg.sp + BitVec.ofNat 64 off
  refine ⟨_, ?_, liftResult h (storeTwo h.toRelated p 8 (Rind.AArch64.dreg s.vg t) (Rind.AArch64.dreg s.vg u))⟩
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  simp only [execute, run, decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset,
    execute_aarch64_instrs_memory_pair_simdfp_post_idx, vec_nat, p, ← h.sp, ← h.mem,
    Rind.AArch64.dreg, ← h.low, ← scaled off hl]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
  rfl

theorem double_pre (t u : VReg) (off : Nat) (hl : off % 16 = 0 ∧ 0 < off ∧ off ≤ 512) :
    RindRefines execute (.stpDPre t u off) := by
  apply (double_words t u off hl.2.2).2.2.2.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, Rind.AArch64.stD, State.store, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨⟨aligned, _⟩, _, ⟨_, ⟨_, rfl⟩, _, rfl⟩, rfl⟩ := ok
  let p := s.vg.sp - BitVec.ofNat 64 off
  refine ⟨_, ?_, liftResult h (stack (storeTwo h.toRelated p 8 (Rind.AArch64.dreg s.vg t) (Rind.AArch64.dreg s.vg u)) p)⟩
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  simp only [execute, run, decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx,
    execute_aarch64_instrs_memory_pair_simdfp_post_idx, vec_nat, p, ← h.sp, ← h.mem,
    Rind.AArch64.dreg, ← h.low, BitVec.sub_eq_add_neg, ← negative off hl]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
  rfl

theorem signed_quad (t u : VReg) (n : Reg) (off : Int)
    (hl : t ≠ u ∧ off % 16 = 0 ∧ -1024 ≤ off ∧ off < 1024) :
    RindRefines execute (.ldpQ t u n off) := by
  apply (quad_words t u n off hl.2).1.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, Rind.AArch64.ldQ, State.load, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some,
    Option.some.injEq] at ok
  obtain ⟨_, _, ⟨_, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n + BitVec.ofInt 64 off
  let q := s.vg.gpr n + BitVec.ofInt 64 (off + 16)
  refine ⟨_, ?_, liftResult h (loadVec h.toRelated p q t u 16)⟩
  have ne : (t.index == u.index) = false := by simp [vec_inj, hl.1]
  have addr : q = p + 16 := by unfold p q; rw [BitVec.ofInt_add, ← BitVec.add_assoc]; rfl
  simp only [execute, run, decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset,
    execute_aarch64_instrs_memory_pair_simdfp_post_idx, vec_nat, reg_nat, ne, X_read, normal,
    addr, p, ← h.gpr, ← h.mem, ← signed off hl.2]
  rfl

theorem quad_pair_post (t u : VReg) (n : Reg) (off : Nat) (hl : off % 16 = 0 ∧ off < 1024) :
    (t ≠ u → RindRefines execute (.ldpQPost t u n off)) ∧ RindRefines execute (.stpQPost t u n off) := by
  have enc : (off : Int) % 16 = 0 ∧ -1024 ≤ (off : Int) ∧ (off : Int) < 1024 := by omega
  obtain ⟨l, st⟩ := (quad_words t u n off enc).2 off rfl
  have disp := signed off enc
  rw [BitVec.ofInt_natCast] at disp
  refine ⟨fun neq => l.refines rfl ?_, st.refines rfl ?_⟩
  all_goals
    intro s a b h ok
    let p := s.vg.gpr n
    simp only [Rind.AArch64.exec, Rind.AArch64.ldQ, Rind.AArch64.stQ, State.load, State.store,
      Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some,
      Option.ite_none_left_eq_some, Option.some.injEq] at ok
  · obtain ⟨_, _, ⟨_, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩, rfl⟩ := ok
    refine ⟨_, ?_, liftResult h (update (loadVec h.toRelated p (p+16) t u 16) n (p + BitVec.ofNat 64 off))⟩
    have ne : (t.index == u.index) = false := by simp [vec_inj, neq]
    simp only [execute, run, decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx,
      execute_aarch64_instrs_memory_pair_simdfp_post_idx, vec_nat, reg_nat, ne, X_read, X_set, normal,
      p, ← h.gpr, ← h.mem, ← disp]
    rfl
  · obtain ⟨_, _, ⟨_, ⟨_, rfl⟩, _, rfl⟩, rfl⟩ := ok
    refine ⟨_, ?_, liftResult h (update (storeTwo h.toRelated p 16 (s.vg.v t) (s.vg.v u)) n (p + BitVec.ofNat 64 off))⟩
    simp only [execute, run, decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx,
      execute_aarch64_instrs_memory_pair_simdfp_post_idx, vec_nat, reg_nat, X_read, X_set, normal,
      p, ← h.gpr, ← h.mem, ← h.low, ← disp]
    rfl

end ArmPilot
