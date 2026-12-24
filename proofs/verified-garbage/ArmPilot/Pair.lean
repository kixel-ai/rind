module
public import ArmPilot.Transfer
public import ArmPilot.PairWords
public import ArmPilot.MixedWords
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

private theorem write_adjacent (m : VG.Mem) (p : Addr) (x y : BitVec 64) :
    (m.write p 8 x).write (p + 8) 8 y = (m.write (p + 8) 8 y).write p 8 x := by
  funext q
  by_cases h1 : (q - (p + 8)).toNat < 8
  · have h2 : ¬ (q - p).toNat < 8 := by
      intro h2
      have hp1 : p + BitVec.ofNat 64 (q - p).toNat = q := by bv_omega
      have hp2 : (p + 8) + BitVec.ofNat 64 (q - (p + 8)).toNat = q := by bv_omega
      bv_omega
    unfold VG.Mem.write
    split <;> simp_all <;> omega
  · by_cases h2 : (q - p).toNat < 8
    · unfold VG.Mem.write
      split <;> simp_all <;> omega
    · unfold VG.Mem.write
      split <;> simp_all <;> omega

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

theorem pair_post_store (t u n : Reg) (off : Fin 64) (hl : t ≠ n ∧ u ≠ n) :
    RindRefines execute (.stpPost t u n off) := by
  apply (mont_new_words t u t n u 0 0 0 off).2.2.2.2.2.2.refines rfl
  intro s a b h ok
  simp [Rind.AArch64.exec, hl, State.store, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, _, rfl⟩ := ok
  have tn : (t.index == n.index) = false := by simp [gpr_inj, hl.1]
  have un : (u.index == n.index) = false := by simp [gpr_inj, hl.2]
  let p := s.vg.gpr n
  refine ⟨_, ?_, liftResult h (update (storeTwo h.toRelated p 8 (s.vg.gpr t) (s.vg.gpr u)) n
    (p + BitVec.ofNat 64 (8 * off.val)))⟩
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, tn, un, p,
    X_read, normal, ← h.gpr, ← h.mem, ← h.low]
  simp [-List.append_assoc, StateT.run_bind]
  simp only [StateT.run, Option.bind_some, Function.comp_apply, X_read, X_set, Mem_set,
    Machine.writeX, h.gpr, h.mem]
  have hn := reg_lt n
  have hne31 : n.index ≠ 31 := by omega
  have disp : sign_extend (BitVec.ofNat 7 off.val) 64 <<< 3 = BitVec.ofNat 64 (8 * off.val) := by
    apply BitVec.eq_of_toNat_eq
    simp [sign_extend, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    split <;> omega
  simp [StateT.run, hn, hne31, disp, Option.bind, Option.map]
  funext q
  simpa [VG.Mem.write] using congrFun (write_adjacent (s.vg.mem) (s.vg.gpr n)
    (s.vg.gpr t) (s.vg.gpr u)).symm q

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

private theorem frame_run (a : Machine) (al : a.sp.toNat % 16 = 0) (off : BitVec 7)
    (t u : BitVec 5) (ht : (t.toNat == 31) = false) (hu : (u.toNat == 31) = false) :
    let p := a.sp + (sign_extend off 64 <<< 3)
    let m := (Mem.write a.mem p 8 (a.x t.toNat)).write (p+8) 8 (a.x u.toNat)
    execute (.stpPre t 31 u off 0 2) a =
      some { a with sp := p, mem := m, trace := (a.trace ++ [p]) ++ [p+8] } := by
  simp only [execute, run, decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx,
    execute_aarch64_instrs_memory_pair_general_post_idx, X_read, ht, hu]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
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
  have run := frame_run a al 126 29 30 (by decide) (by decide)
  simp only [show (29 : BitVec 5).toNat = 29 by decide, show (30 : BitVec 5).toNat = 30 by decide] at run
  rw [run, ← frame_offset, h.sp, h.fp, h.mem, ← h.gpr]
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

theorem quad_store (t u : VReg) (n : Reg) (off : Nat) (hl : off % 16 = 0 ∧ off ≤ 1008) :
    Refines execute (.stpq t u n off) := by
  apply (quad_store_word t u n off hl).refines rfl
  intro s a b h _ ok
  simp only [exec, ite_eq_left hl, State.store, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, _, rfl⟩ := ok
  let p := s.gpr n + BitVec.ofNat 64 off
  refine ⟨_, ?_, storeTwo h p 16 (s.v t) (s.v u)⟩
  have disp : sign_extend (BitVec.ofNat 7 (off / 16)) 64 <<< 4 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp [sign_extend, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    split <;> omega
  simp only [execute, run, decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset,
    execute_aarch64_instrs_memory_pair_simdfp_post_idx, vec_nat, reg_nat, X_read, normal,
    p, ← h.gpr, ← h.mem, ← h.low, ← disp]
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

private theorem word_scaled (off : Fin 64) :
    sign_extend (BitVec.ofNat 7 off.val) 64 <<< 2 = BitVec.ofNat 64 (4 * off.val) := by
  apply BitVec.eq_of_toNat_eq
  simp [sign_extend, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  split <;> omega

private theorem loadWords {s a} (h : Related s a) (p : Addr) (t u : Reg) :
    let x := s.mem.read p 4
    let y := s.mem.read (p+4) 4
    Result ((s.write .w t x).write .w u y) a
      { (a.writeX t.index (x.setWidth 64)).writeX u.index (y.setWidth 64) with
        trace := (a.trace ++ [p]) ++ [p+4] } [p,p+4] := by
  intro x y
  have first := h.write .w t x
  have last := first.toRelated.write .w u y
  exact ⟨⟨last.gpr, last.sp, last.nzcv, last.dit, last.low, last.mem⟩,
    ⟨last.x18.trans first.x18, rfl, rfl, by simp⟩, last.x29.trans first.x29⟩

theorem word_load (t u n : Reg) (off : Fin 64) (hne : t ≠ u) :
    RindRefines execute (.ldpW t u n off) := by
  apply (word_transfers t u n off).2.1.refines rfl
  intro s a b h ok
  simp [Rind.AArch64.exec, Rind.AArch64.loadPairW, guard, hne, State.load,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at ok
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  have ne : (t.index == u.index) = false := by simp [gpr_inj, hne]
  let p := s.vg.gpr n + BitVec.ofNat 64 (4 * off.val)
  refine ⟨_, ?_, liftResult h (loadWords h.toRelated p t u)⟩
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, X_set, normal, ne, p,
    ← h.gpr, ← h.mem, ← word_scaled off]
  rfl

theorem word_post (t u n : Reg) (hl : t ≠ u ∧ t ≠ n ∧ u ≠ n) :
    RindRefines execute (.ldpWPost t u n) := by
  apply (word_transfers t u n 0).2.2.1.refines rfl
  intro s a b h ok
  simp [Rind.AArch64.exec, Rind.AArch64.loadPairW, guard, hl, State.load,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at ok
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  have tu : (t.index == u.index) = false := by simp [gpr_inj, hl.1]
  have tn : (t.index == n.index) = false := by simp [gpr_inj, hl.2.1]
  have un : (u.index == n.index) = false := by simp [gpr_inj, hl.2.2]
  let p := s.vg.gpr n
  refine ⟨_, ?_, liftResult h (update (loadWords h.toRelated p t u) n (p+8))⟩
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, X_set, normal, tu, tn, un, p,
    ← h.gpr, ← h.mem]
  rfl

theorem word_store (t u n : Reg) (off : Fin 64) : RindRefines execute (.stpW t u n off) := by
  apply (word_transfers t u n off).2.2.2.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.store, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n + BitVec.ofNat 64 (4 * off.val)
  refine ⟨_, ?_, liftResult h (storeTwo h.toRelated p 4 (s.vg.read .w t) (s.vg.read .w u))⟩
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, normal, p,
    State.read, ← h.gpr, ← h.mem, ← word_scaled off]
  rfl

theorem frame_load (t u : Reg) (b : Rind.AArch64.FrameBase) (off : Fin 64) (hne : t ≠ u) :
    RindRefines execute (.ldpFrame t u b off) := by
  apply (frame_pairs t u b off).1.refines rfl
  intro s a z h ok
  simp only [Rind.AArch64.exec, State.load, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨⟨al, _⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  have ne : (t.index == u.index) = false := by simp [gpr_inj, hne]
  let p := b.addr s + BitVec.ofNat 64 (8 * off.val)
  refine ⟨_, ?_, liftResult h (loadTwo h.toRelated p t u)⟩
  have disp := scaled (8 * off.val) (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide)] at disp
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, X_set, normal, ne, p,
    ← h.mem, ← disp]
  cases b
  · have align : a.sp.toNat % 16 = 0 := by rw [h.sp]; simpa [Rind.AArch64.FrameBase.aligned] using al
    simp [-List.append_assoc, Rind.AArch64.FrameBase.addr, Rind.AArch64.FrameBase.index,
      ← h.sp, StateT.run_bind, sp_ok align]
    rfl
  · simp only [Rind.AArch64.FrameBase.addr, ← h.fp]
    rfl

theorem frame_store (t u : Reg) (b : Rind.AArch64.FrameBase) (off : Fin 64) :
    RindRefines execute (.stpFrameAt t u b off) := by
  apply (frame_pairs t u b off).2.refines rfl
  intro s a z h ok
  simp only [Rind.AArch64.exec, State.store, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨al, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := b.addr s + BitVec.ofNat 64 (8 * off.val)
  refine ⟨_, ?_, liftResult h (storeTwo h.toRelated p 8 (s.vg.gpr t) (s.vg.gpr u))⟩
  have disp := scaled (8 * off.val) (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide)] at disp
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, normal, p,
    ← h.gpr, ← h.mem, ← disp]
  cases b
  · have align : a.sp.toNat % 16 = 0 := by rw [h.sp]; simpa [Rind.AArch64.FrameBase.aligned] using al
    simp [-List.append_assoc, Rind.AArch64.FrameBase.addr, Rind.AArch64.FrameBase.index,
      ← h.sp, StateT.run_bind, sp_ok align]
    rfl
  · simp only [Rind.AArch64.FrameBase.addr, ← h.fp]
    rfl

theorem save_frame : RindRefines execute .saveFrame128 := by
  have word : RindDecodes .saveFrame128 (.stpPre 29 31 30 112 0 2) := ⟨0xa9b87bfd, rfl, rfl⟩
  apply word.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.store, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨aligned, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.sp - 128
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  refine ⟨_, ?_, liftResult h (stack (storeTwo h.toRelated p 8 s.x29 (s.vg.gpr .x30)) p)⟩
  have run := frame_run a al 112 29 30 (by decide) (by decide)
  simp only [show (29 : BitVec 5).toNat = 29 by decide, show (30 : BitVec 5).toNat = 30 by decide] at run
  rw [run, h.sp, h.fp, h.mem, ← h.gpr]
  unfold p
  rw [BitVec.sub_eq_add_neg]
  rfl

private theorem restore_run (a : Machine) (al : a.sp.toNat % 16 = 0) (off : BitVec 7) :
    execute (.ldpPost 29 31 30 off 1 2) a =
      some { (a.writeX 29 (Mem.read a.mem a.sp 8)).writeX 30 (Mem.read a.mem (a.sp+8) 8) with
        sp := a.sp + (sign_extend off 64 <<< 3), trace := (a.trace ++ [a.sp]) ++ [a.sp+8] } := by
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx,
    execute_aarch64_instrs_memory_pair_general_post_idx]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend, X_set]
  rfl

theorem restore_frame :
    RindRefines execute .restoreFrame128 ∧ RindRefines execute .restoreFrame16 := by
  have large : RindDecodes .restoreFrame128 (.ldpPost 29 31 30 16 1 2) := ⟨0xa8c87bfd, rfl, rfl⟩
  have small : RindDecodes .restoreFrame16 (.ldpPost 29 31 30 2 1 2) := ⟨0xa8c17bfd, rfl, rfl⟩
  refine ⟨large.refines rfl ?_, small.refines rfl ?_⟩
  all_goals
    intro s a b h ok
    simp only [Rind.AArch64.exec, State.load, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨aligned, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
    have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
    rw [restore_run a al, h.sp, h.mem]
    have fp := writeFP h (s.vg.mem.read s.vg.sp 8)
    have lr := fp.toRindRelated.write .x .x30 (s.vg.mem.read (s.vg.sp+8) 8)
    exact ⟨_, rfl, ⟨⟨⟨lr.gpr, rfl, lr.nzcv, lr.dit, lr.low, lr.mem⟩, lr.x29.trans fp.fp⟩,
      ⟨lr.x18.trans fp.x18, rfl, rfl, by simp [accesses, Rind.AArch64.addrs]⟩⟩⟩

-- The SP aliases use the same scaled displacement and checks as FrameBase.sp.
theorem stack_load (t u : Reg) (off : Fin 64) (hne : t ≠ u) :
    RindRefines execute (.ldpSp t u off) := by
  obtain ⟨w, enc, step⟩ := frame_load t u .sp off hne
  refine ⟨w, ?_, ?_⟩
  · rw [← enc]
    simp only [Rind.AArch64.Instr.encode, Rind.AArch64.FrameBase.index,
      show 0xA94003E0 = (0xA9400000 ||| (31 : Nat) <<< 5) by decide]
    ac_rfl
  · intro s a z h _ ok
    apply step s a z h trivial
    simpa [Rind.AArch64.exec, Rind.AArch64.FrameBase.aligned, Rind.AArch64.FrameBase.addr] using ok

theorem stack_store (t u : Reg) (off : Fin 64) :
    RindRefines execute (.stpSp t u off) := by
  obtain ⟨w, enc, step⟩ := frame_store t u .sp off
  refine ⟨w, ?_, ?_⟩
  · rw [← enc]
    simp only [Rind.AArch64.Instr.encode, Rind.AArch64.FrameBase.index,
      show 0xA90003E0 = (0xA9000000 ||| (31 : Nat) <<< 5) by decide]
    ac_rfl
  · intro s a z h _ ok
    apply step s a z h trivial
    simpa [Rind.AArch64.exec, Rind.AArch64.FrameBase.aligned, Rind.AArch64.FrameBase.addr] using ok

theorem save_pair (t u : Reg) : RindRefines execute (.savePair t u) := by
  apply (writeback_words t u).1.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.store, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨aligned, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.sp - 16
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  refine ⟨_, ?_, liftResult h (stack (storeTwo h.toRelated p 8 (s.vg.gpr t) (s.vg.gpr u)) p)⟩
  have run := frame_run a al 126 (reg t) (reg u) (by rw [reg_nat, normal]) (by rw [reg_nat, normal])
  rw [run, ← frame_offset, reg_nat, reg_nat, h.sp, h.mem, h.gpr, h.gpr]
  rfl

theorem restore_pair (t u : Reg) (hne : t ≠ u) : RindRefines execute (.restorePair t u) := by
  apply (writeback_words t u).2.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.load, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨⟨aligned, _⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  have ne : (t.index == u.index) = false := by simp [gpr_inj, hne]
  refine ⟨_, ?_, liftResult h (stack (loadTwo h.toRelated s.vg.sp t u) (s.vg.sp + 16))⟩
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_set, normal, ne, ← h.mem, ← h.sp]
  simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
  rfl

-- Unlike negative, zero units are allowed: imm7 0 is offset 0.
private theorem back_scaled (k : Nat) (h : k ≤ 64) :
    sign_extend (BitVec.ofNat 7 ((128 - k) % 128)) 64 <<< 3 = -BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp [sign_extend, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  all_goals first | omega | (split <;> omega)

theorem saveFp_refines (k : Fin 33) : RindRefines execute (.saveFp k) := by
  apply (mont_frame k 0).1.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.store, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨aligned, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.sp - BitVec.ofNat 64 (16 * k.val)
  have al : a.sp.toNat % 16 = 0 := h.sp ▸ aligned
  refine ⟨_, ?_, liftResult h (stack (storeTwo h.toRelated p 8 s.x29 (s.vg.gpr .x30)) p)⟩
  have run := frame_run a al (.ofNat 7 ((128 - 2 * k.val) % 128)) 29 30 (by decide) (by decide)
  simp only [show (29 : BitVec 5).toNat = 29 by decide, show (30 : BitVec 5).toNat = 30 by decide] at run
  have disp := back_scaled (2 * k.val) (by omega)
  rw [show 8 * (2 * k.val) = 16 * k.val by omega] at disp
  rw [run, disp, ← BitVec.sub_eq_add_neg, h.sp, h.fp, h.mem, ← h.gpr]
  rfl

theorem stpBack_refines (t u n : Reg) (k : Fin 65) : RindRefines execute (.stpBack t u n k) := by
  apply (mont_transfers t u n .sp 0 k 0).2.1.refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.store, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n - BitVec.ofNat 64 (8 * k.val)
  refine ⟨_, ?_, liftResult h (storeTwo h.toRelated p 8 (s.vg.gpr t) (s.vg.gpr u))⟩
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, reg_nat, X_read, normal, p,
    ← h.gpr, ← h.mem, BitVec.sub_eq_add_neg, ← back_scaled k.val (by omega)]
  rfl

theorem stpZeros_refines (b : Rind.AArch64.Base) (k : Fin 64) : RindRefines execute (.stpZeros b k) := by
  apply (mont_transfers .x0 .x0 .x0 b 0 0 k).2.2.refines rfl
  intro s a z h ok
  simp only [Rind.AArch64.exec, State.store, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨al, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := b.addr s + BitVec.ofNat 64 (8 * k.val)
  refine ⟨_, ?_, liftResult h (storeTwo h.toRelated p 8 0 0)⟩
  have disp := scaled (8 * k.val) (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide)] at disp
  simp only [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, X_read, p, ← h.mem, ← disp]
  cases b with
  | sp =>
    have align : a.sp.toNat % 16 = 0 := by rw [h.sp]; simpa [Rind.AArch64.Base.aligned] using al
    simp [-List.append_assoc, Rind.AArch64.Base.addr, Rind.AArch64.Base.index, ← h.sp,
      StateT.run_bind, sp_ok align]
    rfl
  | reg r =>
    have hr : (BitVec.ofNat 5 r.index).toNat = r.index := reg_nat r
    simp only [Rind.AArch64.Base.addr, Rind.AArch64.Base.index, hr, normal, ← h.gpr]
    rfl

end ArmPilot
