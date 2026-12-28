module
public import ArmPilot.Rind
public import ArmPilot.TransferWords
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1000000

private theorem recorded {a b s} (r : Result s a b []) (p : VG.Addr) :
    Result s a { b with trace := a.trace ++ [p] } [p] :=
  ⟨⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩, ⟨r.x18, r.vl, r.pc, rfl⟩, r.x29⟩

private theorem save {s a} (h : Related s a) (p : VG.Addr) (n : Nat) (v : BitVec (8*n)) :
    Result { s with mem := s.mem.write p n v } a
      { a with mem := s.mem.write p n v, trace := a.trace ++ [p] } [p] :=
  ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem update {s a b xs} (r : Result s a b xs) (n : Reg) (v : BitVec 64) :
    Result (s.write .x n v) a (b.writeX n.index v) xs := by
  have w := r.toRelated.write .x n v
  exact ⟨w.toRelated, ⟨w.x18.trans r.x18, r.vl, r.pc, r.trace⟩, w.x29.trans r.x29⟩

private theorem readV {s a} (h : Related s a) (p : VG.Addr) (t : VReg) (v : BitVec 128) :
    Result (s.setV t v) a { a.writeZ t.index (v.setWidth 2048) with trace := a.trace ++ [p] } [p] := by
  have r := h.setV t (v.setWidth 2048)
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at r
  exact recorded r p

theorem bytes_refine (t n : Reg) (off : Nat) (hl : off < 4096) :
    Refines execute (.ldrb t n off) ∧ Refines execute (.strb t n off) := by
  obtain ⟨l, st, _⟩ := byte_words t n off hl
  have enc : off % 1 = 0 ∧ off < 4096 * 1 := by omega
  have imm : extend (BitVec.ofNat 12 off) 64 = BitVec.ofNat 64 off :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) hl
  refine ⟨l.refines rfl ?_, st.refines rfl ?_⟩
  all_goals
    intro s a u h _ ok
    let p := s.gpr n + BitVec.ofNat 64 off
    simp only [exec, addr, ite_eq_left enc, Option.bind_some, State.load, State.store,
      Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  · obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
    refine ⟨_, ?_, recorded (h.write .w t ((s.mem.read p 1).setWidth 32)) p⟩
    simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, X_set, normal,
      imm, show (0 : BitVec 2).toNat = 0 by rfl, BitVec.shiftLeft_zero, p, ← h.gpr, ← h.mem]
    rfl
  · obtain ⟨_, rfl⟩ := ok
    refine ⟨_, ?_, save h p 1 ((s.read .w t).setWidth 8)⟩
    simp (disch := decide) only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, normal,
      imm, show (0 : BitVec 2).toNat = 0 by rfl, BitVec.shiftLeft_zero, p, State.read, ← h.gpr, ← h.mem, BitVec.setWidth_setWidth_of_le]
    rfl

private theorem qoffset (off : Nat) (hl : off % 16 = 0 ∧ off / 16 < 4096) :
    extend (BitVec.ofNat 12 (off / 16)) 64 <<< 4 = BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  simp [extend, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem load_quad {s a} (h : Related s a) (t : VReg) (n : Reg) (off : Nat)
    (hl : off % 16 = 0 ∧ off / 16 < 4096) :
    let p := s.gpr n + BitVec.ofNat 64 off
    ∃ b, execute (.ldrV (vec t) (reg n) (.ofNat 12 (off / 16)) 3 0) a = some b ∧
      Result (s.setV t (s.mem.read p 16)) a b [p] := by
  intro p
  refine ⟨_, ?_, readV h p t (s.mem.read p 16)⟩
  simp only [execute, run, decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned,
    execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, reg_nat, vec_nat,
    X_read, normal, p, ← h.gpr, ← h.mem, ← qoffset off hl]
  rfl

theorem quad_refines (t : VReg) (n : Reg) (off : Nat) (hl : off % 16 = 0 ∧ off / 16 < 4096) :
    Refines execute (.ldrq t n off) ∧ Refines execute (.strq t n off) := by
  obtain ⟨l, st, _⟩ := vector_words t n off hl
  have enc : off % 16 = 0 ∧ off < 4096 * 16 := by omega
  refine ⟨l.refines rfl ?_, st.refines rfl ?_⟩
  all_goals
    intro s a u h _ ok
    let p := s.gpr n + BitVec.ofNat 64 off
    simp only [exec, addr, ite_eq_left enc, Option.bind_some, State.load, State.store,
      Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  · obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
    exact load_quad h t n off hl
  · obtain ⟨_, rfl⟩ := ok
    refine ⟨_, ?_, save h p 16 (s.v t)⟩
    simp only [execute, run, decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned,
      execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, reg_nat, vec_nat,
      X_read, normal, p, ← h.gpr, ← h.mem, ← h.low, ← qoffset off hl]
    rfl

private theorem small_words (t : VReg) (n : Reg) :
    RindDecodes (.ldrD t n) (.ldrV (vec t) (reg n) 0 1 3) ∧
    ∀ imm : BitVec 8,
      RindDecodes (.ldrQPost t n imm) (.ldrVPost (vec t) (reg n) (imm.setWidth 9) 3 0) ∧
      RindDecodes (.strQPost t n imm) (.strVPost (vec t) (reg n) (imm.setWidth 9) 2 0) :=
  (vector_words t n 0 (by decide)).2.2

theorem ldrD_refines (t : VReg) (n : Reg) : RindRefines execute (.ldrD t n) := by
  apply (small_words t n).1.refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, Option.map_eq_some_iff, State.load,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n
  refine ⟨_, ?_, liftResult h (readV h.toRelated p t ((s.vg.mem.read p 8).setWidth 128))⟩
  simp only [execute, run, decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned,
    execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, reg_nat, vec_nat,
    X_read, normal, p, ← h.gpr, ← h.mem]
  change some { a.writeZ t.index (((readLE a.mem (a.x n.index + 0) 8).setWidth 64).setWidth 2048)
      with trace := a.trace ++ [a.x n.index + 0] } = _
  simp (disch := decide) only [show a.x n.index + 0 = a.x n.index by simp, BitVec.setWidth_setWidth]
  rfl

theorem quad_post (t : VReg) (n : Reg) (imm : BitVec 8) :
    RindRefines execute (.ldrQPost t n imm) ∧ RindRefines execute (.strQPost t n imm) := by
  obtain ⟨l, st⟩ := (small_words t n).2 imm
  have ex : sign_extend (imm.setWidth 9) 64 = imm.setWidth 64 := by unfold sign_extend; bv_decide
  refine ⟨l.refines rfl ?_, st.refines rfl ?_⟩
  all_goals
    intro s a u h ok
    let p := s.vg.gpr n
    simp only [Rind.AArch64.exec, State.load, State.store,
      Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  · refine ⟨_, ?_, liftResult h (update (readV h.toRelated p t (s.vg.mem.read p 16)) n (p + imm.setWidth 64))⟩
    simp only [execute, run, decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx,
      execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, reg_nat, vec_nat,
      X_read, X_set, normal, p, ← h.gpr, ← h.mem, ex]
    rfl
  · refine ⟨_, ?_, liftResult h (update (save h.toRelated p 16 (s.vg.v t)) n (p + imm.setWidth 64))⟩
    simp only [execute, run, decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx,
      execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, reg_nat, vec_nat,
      X_read, X_set, normal, p, ← h.gpr, ← h.low, ← h.mem, ex]
    rfl

private theorem dec (x : BitVec 64) : x - 1 = x + sign_extend 511#9 64 := by
  unfold sign_extend
  bv_decide

-- VG writes the base first. Distinct destinations commute.
private theorem commute (s : State) (n t : Reg) (hne : t ≠ n) (p : VG.Addr) (v : BitVec 32) :
    (s.write .x n p).write .w t v = (s.write .w t v).write .x n p := by
  apply congrArg (fun g => ({ s with gpr := g } : State))
    (a₁ := fun r => if r = t then v.setWidth 64 else if r = n then p.setWidth 64 else s.gpr r)
    (a₂ := fun r => if r = n then p.setWidth 64 else if r = t then v.setWidth 64 else s.gpr r)
  funext r
  by_cases rt : r = t <;> simp [rt, hne]

private theorem pre (t n : Reg) (ne : (n.index == t.index) = false) (a : Machine) :
    let p := a.x n.index + sign_extend 511#9 64
    let v := ((readLE a.mem p 1).setWidth 32).setWidth 64
    execute (.ldrbPre (reg t) (reg n) 511 1 0) a =
      some (({ a with trace := a.trace ++ [p] }.writeX t.index v).writeX n.index p) := by
  simp only [execute, run, decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, ne, X_read, X_set,
    normal]
  simp [extend, sign_extend]
  rfl

private theorem post (t n : Reg) (ne : (n.index == t.index) = false) (a : Machine) :
    let p := a.x n.index
    let v := (a.x t.index).setWidth 8
    execute (.strbPost (reg t) (reg n) 1 0 0) a =
      some (({ a with mem := VG.Mem.write a.mem p 1 v, trace := a.trace ++ [p] }).writeX n.index (p+1)) := by
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, ne, X_read, X_set,
    normal]
  simp [extend, sign_extend]
  rfl

theorem byte_update (t n : Reg) (hne : t ≠ n) :
    RindRefines execute (.ldrbPreDec t n) ∧ RindRefines execute (.strbPostInc t n) := by
  obtain ⟨_, _, l, st⟩ := byte_words t n 0 (by decide)
  have ne : (n.index == t.index) = false := by simp [gpr_inj, Ne.symm hne]
  refine ⟨l.refines rfl ?_, st.refines rfl ?_⟩
  all_goals
    intro s a u h ok
    simp only [Rind.AArch64.exec, ite_eq_left hne, State.load, State.store,
      Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  · let p := s.vg.gpr n - 1
    let v := ((s.vg.mem.read p 1).setWidth 32)
    rw [commute s.vg n t hne p v]
    refine ⟨_, ?_, liftResult h (update (recorded (h.write .w t v) p) n p)⟩
    simp only [pre t n ne, v, p, ← h.gpr, ← h.mem, dec]
    rfl
  · let p := s.vg.gpr n
    refine ⟨_, ?_, liftResult h (update (save h.toRelated p 1 ((s.vg.gpr t).setWidth 8)) n (p+1))⟩
    simp only [post t n ne, p, ← h.gpr, ← h.mem]

private theorem unscaledIndex (m : Reg) : ExtendReg m.index .ExtendType_UXTX 0 64 = X_read m.index 64 := by
    funext b
    simp only [ExtendReg, X_read, normal]
    change some (extend ((b.x m.index).setWidth 64 ++ 0#0) 64, b) = some ((b.x m.index).setWidth 64, b)
    simp [extend]

theorem byte_register (t n m : Reg) : RindRefines execute (.ldrbReg t n m) := by
  have word : RindDecodes (.ldrbReg t n m) (.ldrbReg (reg t) (reg n) 0 3 (reg m) 1 0) := by
    have := reg_lt t
    have := reg_lt n
    have := reg_lt m
    simp only [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Option.some.injEq,
      List.cons.injEq, and_true]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide
  apply word.refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, State.load, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n + s.vg.gpr m
  refine ⟨_, ?_, liftResult h (recorded (h.write .w t ((s.vg.mem.read p 1).setWidth 32)) p)⟩
  simp only [execute, run, decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register,
    execute_aarch64_instrs_memory_single_general_register, reg_nat,
    show DecodeRegExtend 3 = pure .ExtendType_UXTX by rfl, pure_bind,
    X_read, X_set, normal, p, ← h.gpr, ← h.mem]
  simp [unscaledIndex, X_read, normal, extend]
  rfl

theorem load_word_post (t n : Reg) (hne : t ≠ n) : RindRefines execute (.ldrWPost t n) := by
  apply (word_transfers t t n 0).1.refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, ite_eq_right hne, State.load, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  have ne : (n.index == t.index) = false := by simp [gpr_inj, Ne.symm hne]
  let p := s.vg.gpr n
  refine ⟨_, ?_, liftResult h (update (recorded (h.write .w t (s.vg.mem.read p 4)) p) n (p+4))⟩
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, ne, X_read, X_set,
    normal, p, ← h.gpr, ← h.mem]
  rfl

theorem load_post_x (t n : Reg) (k : Fin 256) (hne : t ≠ n) : RindRefines execute (.ldrPost t n k) := by
  apply (mont_transfers t t n .sp k 0 0).1.refines rfl
  intro s a u h ok
  simp [Rind.AArch64.exec, hne, State.load, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  have ne : (n.index == t.index) = false := by simp [gpr_inj, Ne.symm hne]
  let p := s.vg.gpr n
  refine ⟨_, ?_, liftResult h (update (recorded (h.write .x t (s.vg.mem.read p 8)) p) n
    (p + BitVec.ofNat 64 k.val))⟩
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, ne, X_read, X_set,
    normal, p, ← h.gpr, ← h.mem, ← imm9_ofNat k.val k.isLt]
  rfl

theorem load_pre_x (t n : Reg) (k : Fin 256) (hne : t ≠ n) : RindRefines execute (.ldrPre t n k) := by
  apply (mont_new_words t n t n n 0 k 0 0).2.2.1.refines rfl
  intro s a u h ok
  simp [Rind.AArch64.exec, hne, State.load, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  have ne : (n.index == t.index) = false := by simp [gpr_inj, Ne.symm hne]
  let p := s.vg.gpr n + BitVec.ofNat 64 k.val
  refine ⟨_, ?_, liftResult h (update (recorded (h.write .x t (s.vg.mem.read p 8)) p) n p)⟩
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, ne, X_read, X_set,
    normal, p, ← h.gpr, ← h.mem, ← imm9_ofNat k.val k.isLt]
  rfl

theorem store_post_x (t n : Reg) (k : Fin 256) (hne : t ≠ n) : RindRefines execute (.strPost t n k) := by
  apply (mont_new_words t n t n n 0 k 0 0).2.2.2.1.refines rfl
  intro s a u h ok
  simp [Rind.AArch64.exec, hne, State.store, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, rfl⟩ := ok
  have ne : (n.index == t.index) = false := by simp [gpr_inj, Ne.symm hne]
  let p := s.vg.gpr n
  refine ⟨_, ?_, liftResult h (update (save h.toRelated p 8 (s.vg.gpr t)) n (p + BitVec.ofNat 64 k.val))⟩
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, ne, X_read, X_set,
    normal, p, ← h.gpr, ← h.low, ← h.mem, ← imm9_ofNat k.val k.isLt]
  rfl

private theorem unscaled_offset (back : Fin 257) :
    sign_extend (BitVec.ofNat 9 ((512 - back.val) % 512)) 64 = -BitVec.ofNat 64 back.val := by
  apply BitVec.eq_of_toNat_eq
  simp [sign_extend, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  split <;> omega

theorem load_unscaled (t n : Reg) (back : Fin 257) : RindRefines execute (.ldur t n back) := by
  apply (mont_new_words t n t n n 0 0 back 0).2.2.2.2.1.refines rfl
  intro s a u h ok
  have hn := reg_lt n
  have ht := reg_lt t
  have hn31 : (n.index == 31) = false := by simp [Nat.ne_of_lt hn]
  have hnmod : n.index % 32 = n.index := by omega
  have htmod : t.index % 32 = t.index := by omega
  simp only [Rind.AArch64.exec, State.load, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n - BitVec.ofNat 64 back.val
  have haddr : s.vg.gpr n + -BitVec.ofNat 64 back.val = p := by
    simp [p, BitVec.sub_eq_add_neg]
  refine ⟨_, ?_, liftResult h (recorded (h.write .x t (s.vg.mem.read p 8)) p)⟩
  simp only [execute, run, decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, X_set,
    normal, p, hn31, ← h.gpr, ← h.mem, unscaled_offset back]
  simp [StateT.run_bind, hnmod, htmod]
  simp only [StateT.run, Option.bind_some, Function.comp_apply, Mem_read, Machine.writeX, h.gpr, h.mem]
  simp only [Option.map, Option.some.injEq]
  congr 1
  funext i
  simp [p, haddr, readLE, VG.Mem.read]
  all_goals simp [p, haddr]

theorem store_unscaled (t : Reg) (n : Reg) (back : Fin 257) :
    RindRefines execute (.stur (some t) n back) := by
    apply (mont_new_words t n t n n 0 0 back 0).2.2.2.2.2.1.refines rfl
    intro s a u h ok
    simp [Rind.AArch64.exec, State.store, Option.map_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨_, rfl⟩ := ok
    let p := s.vg.gpr n - BitVec.ofNat 64 back.val
    have haddr : s.vg.gpr n + -BitVec.ofNat 64 back.val = p := by
      simp [p, BitVec.sub_eq_add_neg]
    refine ⟨_, ?_, liftResult h (save h.toRelated p 8 (s.vg.gpr t))⟩
    have hn := reg_lt n
    have ht := reg_lt t
    have hn31 : (n.index == 31) = false := by simp [Nat.ne_of_lt hn]
    have hnmod : n.index % 32 = n.index := by omega
    have htmod : t.index % 32 = t.index := by omega
    simp only [execute, run, decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
      execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, normal,
      p, hn31, ← h.gpr, ← h.mem, unscaled_offset back]
    simp [StateT.run_bind, hnmod, htmod]
    simp only [StateT.run, Option.bind_some, Function.comp_apply, Mem_set, h.mem, h.gpr,
      State.read, Size.bits, BitVec.setWidth_eq]
    simp only [Option.map, Option.some.injEq]
    congr 1
    funext q
    simp [p, haddr, VG.Mem.write]
    all_goals simp [p, haddr]

theorem strhW_refines (t n : Reg) (off : Fin 4096) : RindRefines execute (.strhW t n off) := by
  apply (half_words t n off 0).1.refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, State.store, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n + BitVec.ofNat 64 (2 * off.val)
  have imm : extend (BitVec.ofNat 12 off.val) 64 <<< 1 = BitVec.ofNat 64 (2 * off.val) := by
    apply BitVec.eq_of_toNat_eq
    simp [extend, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  refine ⟨_, ?_, liftResult h (save h.toRelated p 2 ((s.vg.read .w t).setWidth 16))⟩
  simp (disch := decide) only [execute, run,
    decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, normal,
    show (1 : BitVec 2).toNat = 1 by rfl, imm, p, State.read, ← h.gpr, ← h.mem,
    BitVec.setWidth_setWidth_of_le]
  rfl

theorem sturhW_refines (t n : Reg) (back : Fin 257) : RindRefines execute (.sturhW t n back) := by
  apply (half_words t n 0 back).2.refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, State.store, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.vg.gpr n - BitVec.ofNat 64 back.val
  refine ⟨_, ?_, liftResult h (save h.toRelated p 2 ((s.vg.read .w t).setWidth 16))⟩
  have hn := reg_lt n
  have ht := reg_lt t
  have hn31 : (n.index == 31) = false := by simp [Nat.ne_of_lt hn]
  simp only [execute, run,
    decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read,
    p, hn31, ← h.gpr, ← h.mem, unscaled_offset back]
  simp only [StateT.run_bind, Nat.ne_of_lt ht, beq_iff_eq, ↓reduceIte]
  simp only [StateT.run, Option.bind_some, Option.bind_eq_bind, Function.comp_apply,
    ← BitVec.sub_eq_add_neg]
  rw [State.read, ← h.gpr, BitVec.setWidth_setWidth_of_le _ (by decide)]
  rfl

theorem store_unscaled_zero (n : Reg) (back : Fin 257) :
    RindRefines execute (.stur none n back) := by
  apply (sturZero_word n back).refines rfl
  intro s a u h ok
  simp [Rind.AArch64.exec, State.store, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, rfl⟩ := ok
  let p := s.vg.gpr n - BitVec.ofNat 64 back.val
  have haddr : s.vg.gpr n + -BitVec.ofNat 64 back.val = p := by
    simp [p, BitVec.sub_eq_add_neg]
  refine ⟨_, ?_, liftResult h (save h.toRelated p 8 0#64)⟩
  have hn := reg_lt n
  have hn31 : (n.index == 31) = false := by simp [Nat.ne_of_lt hn]
  have hnmod : n.index % 32 = n.index := by omega
  simp only [execute, run, decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
    execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, normal,
    p, hn31, ← h.gpr, ← h.mem, unscaled_offset back]
  simp [StateT.run_bind, hnmod]
  simp only [StateT.run, Option.bind_some, Function.comp_apply, Mem_set, h.mem, h.gpr,
    State.read, Size.bits, BitVec.setWidth_eq]
  simp only [Option.map, Option.some.injEq]
  congr 1
  funext q
  simp [p, haddr, VG.Mem.write]
  all_goals simp [p, haddr]

private theorem frame_disp (sz : Size) (off : Fin 4096) :
    extend (BitVec.ofNat 12 off.val) 64 <<< (if sz == .x then 3 else 2 : Nat) =
      BitVec.ofNat 64 (sz.bytes * off.val) := by
  rw [show extend (BitVec.ofNat 12 off.val) 64 = BitVec.ofNat 64 off.val from
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) off.isLt]
  apply BitVec.eq_of_toNat_eq
  cases sz <;> simp [Size.bytes, BitVec.toNat_ofNat, Nat.shiftLeft_eq] <;> omega

theorem frame_single (sz : Size) (t : Reg) (b : Rind.AArch64.FrameBase) (off : Fin 4096) :
    RindRefines execute (.ldrFrame sz t b off) ∧ RindRefines execute (.strFrame sz t b off) := by
  obtain ⟨load, store⟩ := frame_singles sz t b off
  refine ⟨load.refines rfl ?_, store.refines rfl ?_⟩
  all_goals
    intro s a u h ok
    simp only [Rind.AArch64.exec, State.load, State.store, Option.map_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨al, _, ⟨_, rfl⟩, rfl⟩ := ok
    let p := b.addr s + BitVec.ofNat 64 (sz.bytes * off.val)
  · refine ⟨_, ?_, liftResult h (recorded (h.write sz t ((s.vg.mem.read p sz.bytes).setWidth sz.bits)) p)⟩
    simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_set, normal,
      p, ← frame_disp sz off, ← h.mem]
    cases b
    · have align : a.sp.toNat % 16 = 0 := by rw [h.sp]; simpa [Rind.AArch64.FrameBase.aligned] using al
      cases sz <;> simp [Rind.AArch64.FrameBase.addr, Rind.AArch64.FrameBase.index, ← h.sp,
        StateT.run_bind, sp_ok align] <;> rfl
    · cases sz <;> simp only [Rind.AArch64.FrameBase.addr, Rind.AArch64.FrameBase.index, ← h.fp] <;> rfl
  · refine ⟨_, ?_, liftResult h (save h.toRelated p sz.bytes ((s.vg.read sz t).setWidth (8 * sz.bytes)))⟩
    simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, normal,
      p, ← frame_disp sz off, ← h.mem, State.read, ← h.gpr]
    cases b
    · have align : a.sp.toNat % 16 = 0 := by rw [h.sp]; simpa [Rind.AArch64.FrameBase.aligned] using al
      cases sz <;> simp [Rind.AArch64.FrameBase.addr, Rind.AArch64.FrameBase.index, ← h.sp,
        StateT.run_bind, sp_ok align] <;> rfl
    · cases sz <;> simp only [Rind.AArch64.FrameBase.addr, Rind.AArch64.FrameBase.index, ← h.fp] <;> rfl

private theorem ldrSSp_word (t : VReg) (k : Fin 4096) :
    RindDecodes (.ldrSSp t k) (.ldrV (vec t) 31 (.ofNat 12 k.val) 1 2) := by
  have := vec_lt t
  simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen (k := 12) k.isLt]
    simp [dispatch, ite_eq_iff, vec]
    bv_decide

theorem ldrSSp_refines (t : VReg) (k : Fin 4096) : RindRefines execute (.ldrSSp t k) := by
  apply (ldrSSp_word t k).refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, Option.ite_none_right_eq_some, State.load,
    Option.map_eq_some_iff, Option.some.injEq] at ok
  obtain ⟨al, _, ⟨_, rfl⟩, rfl⟩ := ok
  have aligned : a.sp.toNat % 16 = 0 := h.sp ▸ al
  let p := s.vg.sp + BitVec.ofNat 64 (4 * k.val)
  refine ⟨_, ?_, liftResult h (readV h.toRelated p t ((s.vg.mem.read p 4).setWidth 128))⟩
  have disp : extend (BitVec.ofNat 12 k.val) 64 <<< 2 = BitVec.ofNat 64 (4 * k.val) := frame_disp .w k
  simp only [execute, run, decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned,
    execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, vec_nat,
    p, ← h.sp, ← h.mem, ← disp]
  simp [StateT.run_bind, sp_ok aligned]
  rfl

private theorem strQReg_word (t : VReg) (n m : Reg) :
    RindDecodes (.strQRegShl t n m) (.strQReg (vec t) (reg n) 1 3 (reg m) 2 0) := by
  have := vec_lt t
  have := reg_lt n
  have := reg_lt m
  simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr]
    simp [dispatch, ite_eq_iff, vec, reg]
    bv_decide

theorem strQReg_refines (t : VReg) (n m : Reg) : RindRefines execute (.strQRegShl t n m) := by
  apply (strQReg_word t n m).refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.store, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  refine ⟨_, ?_, liftResult h (save h.toRelated (s.vg.gpr n + (s.vg.gpr m <<< 4)) 16 (s.vg.v t))⟩
  have shift (v : BitVec 64) : v <<< 4 = v.setWidth 60 ++ 0#4 := by bv_decide
  simp only [execute, run, decode_str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register,
    execute_aarch64_instrs_memory_single_simdfp_register, ExtendReg, reg_nat, vec_nat, X_read,
    normal, ← h.gpr, ← h.mem, ← h.low, shift]
  rfl

private theorem ld1S_word (t : VReg) (n : Reg) (i : Fin 4) :
    RindDecodes (.ld1S t n i) (.ld1S (vec t) (reg n) 0 (.ofNat 1 (i.val % 2)) 4 0 0 1
      (.ofNat 1 (i.val / 2))) := by
  have := vec_lt t
  have := reg_lt n
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr]
      simp [dispatch, ite_eq_iff, vec, reg]
      bv_decide

theorem ld1S_refines (t : VReg) (n : Reg) (i : Fin 4) : RindRefines execute (.ld1S t n i) := by
  apply (ld1S_word t n i).refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, State.load, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  refine ⟨_, ?_, liftResult h (readV h.toRelated (s.vg.gpr n) t
    (setLane (s.vg.v t) 32 i.val (s.vg.mem.read (s.vg.gpr n) 4)))⟩
  simp only [execute, run, decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
    execute_aarch64_instrs_memory_vector_single_no_wb_lane, reg_nat, vec_nat, X_read,
    normal, ← h.gpr, ← h.mem, ← h.low]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

private theorem subhn_word (high : Bool) (d n m : VReg) :
    RindDecodes (.subhnS high d n m) (.subhn (vec d) (vec n) 1 (vec m) 1 0 (.ofBool high)) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  cases high
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide

private theorem narrow_lanes (f : Nat → BitVec 16) :
    f 3 ++ f 2 ++ f 1 ++ f 0 = lanes f 3 := by
  simp [lanes]
  bv_decide

theorem subhn_refines (high : Bool) (d n m : VReg) : RindRefines execute (.subhnS high d n m) := by
  apply (subhn_word high d n m).refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst b
  let lane := fun i => (vword (s.vg.v n) i - vword (s.vg.v m) i).extractLsb' 16 16
  rw [narrow_lanes lane]
  let v := lanes lane 3
  let z := if high then (v ++ Rind.AArch64.dreg s.vg d).setWidth 2048 else v.setWidth 2048
  have r := h.setV d z
  have low : z.setWidth 128 = if high then v ++ Rind.AArch64.dreg s.vg d else v.setWidth 128 := by
    cases high <;> simp [z]
  rw [low] at r
  refine ⟨_, ?_, liftResult h r⟩
  simp only [execute, run, decode_subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow,
    execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, vec_nat, z, lane, v, vword,
    Rind.AArch64.dreg, ← h.low, BitVec.setWidth_setWidth_of_le _ (show 64 ≤ 128 by decide)]
  cases high <;> rfl

private theorem register_words (t n m : Reg) :
    RindDecodes (.ldrRegShl t n m) (.ldrReg (reg t) (reg n) 1 3 (reg m) 1 3) ∧
    RindDecodes (.strRegShl t n m) (.strReg (reg t) (reg n) 1 3 (reg m) 0 3) ∧
    RindDecodes (.strReg t n m) (.strReg (reg t) (reg n) 0 3 (reg m) 0 3) := by
  have := reg_lt t
  have := reg_lt n
  have := reg_lt m
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem register_transfers (t n m : Reg) :
    RindRefines execute (.ldrRegShl t n m) ∧ RindRefines execute (.strRegShl t n m) ∧
    RindRefines execute (.strReg t n m) := by
  obtain ⟨ld, st, unscaled⟩ := register_words t n m
  have shift (v : BitVec 64) : v <<< 3 = v.setWidth 61 ++ 0#3 := by bv_decide
  refine ⟨ld.refines rfl ?_, st.refines rfl ?_, unscaled.refines rfl ?_⟩
  all_goals
    intro s a u h ok
    simp only [Rind.AArch64.exec, State.load, State.store, Option.map_eq_some_iff,
      Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
  · let p := s.vg.gpr n + (s.vg.gpr m <<< 3)
    refine ⟨_, ?_, liftResult h (recorded (h.write .x t (s.vg.mem.read p 8)) p)⟩
    simp only [execute, run, decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register,
      execute_aarch64_instrs_memory_single_general_register, reg_nat,
      show DecodeRegExtend 3 = pure .ExtendType_UXTX by rfl, pure_bind, ExtendReg,
      X_read, X_set, normal, p, ← h.gpr, ← h.mem, shift]
    rfl
  · refine ⟨_, ?_, liftResult h (save h.toRelated (s.vg.gpr n + (s.vg.gpr m <<< 3)) 8 (s.vg.gpr t))⟩
    simp only [execute, run, decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register,
      execute_aarch64_instrs_memory_single_general_register, reg_nat,
      show DecodeRegExtend 3 = pure .ExtendType_UXTX by rfl, pure_bind, ExtendReg,
      X_read, normal, ← h.gpr, ← h.mem, shift]
    rfl
  · refine ⟨_, ?_, liftResult h (save h.toRelated (s.vg.gpr n + s.vg.gpr m) 8 (s.vg.gpr t))⟩
    simp only [execute, run, decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register,
      execute_aarch64_instrs_memory_single_general_register, reg_nat,
      show DecodeRegExtend 3 = pure .ExtendType_UXTX by rfl, pure_bind,
      X_read, normal, ← h.gpr, ← h.mem]
    simp [unscaledIndex, X_read, normal, extend]
    rfl

private theorem direct_register_word (t : Reg) (b : Rind.AArch64.Base) (m : Reg) :
    let n := BitVec.ofNat 5 b.index
    RindDecodes (.ldrReg t b m) (.ldrReg (reg t) n 0 3 (reg m) 1 3) := by
  have := reg_lt t
  have := reg_lt m
  have hb : b.index < 2^5 := by
    cases b with
    | sp => decide
    | reg n => exact Nat.lt_trans (reg_lt n) (by decide)
  simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm]
  apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 5) hb]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem direct_register_transfer (t : Reg) (b : Rind.AArch64.Base) (m : Reg) :
    RindRefines execute (.ldrReg t b m) := by
  apply (direct_register_word t b m).refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, State.load, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  cases b with
  | sp =>
    simp only [Rind.AArch64.Base.aligned, beq_self_eq_true, Bool.true_or] at ok
    obtain ⟨halign, val, ⟨_, hread⟩, hu⟩ := ok
    subst u
    rw [← hread]
    have aligned : s.vg.sp.toNat % 16 = 0 := by simpa [Rind.AArch64.Base.aligned] using halign
    let p := s.vg.sp + s.vg.gpr m
    refine ⟨_, ?_, liftResult h (recorded (h.write .x t (s.vg.mem.read p 8)) p)⟩
    simp only [execute, run, decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register,
      execute_aarch64_instrs_memory_single_general_register, reg_nat,
      show DecodeRegExtend 3 = pure .ExtendType_UXTX by rfl, pure_bind, ExtendReg,
      X_read, SP_read, X_set, normal, p, Rind.AArch64.Base.addr, ← h.gpr, ← h.sp, ← h.mem]
    have aligned_a : a.sp.toNat % 16 = 0 := by rw [h.sp]; exact aligned
    simp [StateT.run_bind, sp_ok aligned_a, Rind.AArch64.Base.index]
    simp only [StateT.run, CheckSPAlignment, SP_read, Option.bind_some, Function.comp_apply, h.sp,
      Mem_read, Machine.writeX, h.mem, hread, p, Rind.AArch64.Base.index]
    have same : readLE s.vg.mem (s.vg.sp + s.vg.gpr m) 8 = s.vg.mem.read (s.vg.sp + s.vg.gpr m) 8 := by rfl
    simp [unscaledIndex, aligned, h.sp, h.mem, h.gpr, Option.bind, Option.map]
    funext i
    by_cases hi : i = t.index <;> simp [hi, same, aligned, h.sp, h.mem, h.gpr, Option.bind, Option.map]
  | reg n =>
    simp only [Rind.AArch64.Base.aligned, Bool.true_or] at ok
    obtain ⟨halign, val, ⟨_, hread⟩, hu⟩ := ok
    subst u
    rw [← hread]
    let p := s.vg.gpr n + s.vg.gpr m
    refine ⟨_, ?_, liftResult h (recorded (h.write .x t (s.vg.mem.read p 8)) p)⟩
    simp only [execute, run, decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register,
      execute_aarch64_instrs_memory_single_general_register, reg_nat,
      show DecodeRegExtend 3 = pure .ExtendType_UXTX by rfl, pure_bind, ExtendReg,
      X_read, SP_read, X_set, normal, p, Rind.AArch64.Base.addr, ← h.gpr, ← h.sp, ← h.mem]
    have hn := reg_lt n
    have hn32 : n.index % 32 ≠ 31 := by omega
    have hne : n.index ≠ 31 := by omega
    have hindex : n.index % 32 = n.index := by omega
    have same : readLE s.vg.mem (a.x n.index + s.vg.gpr m) 8 =
        s.vg.mem.read (a.x n.index + s.vg.gpr m) 8 := by rfl
    simp [StateT.run_bind, hne, hn, Rind.AArch64.Base.index, Nat.mod_eq_of_lt hn]
    simp only [StateT.run, CheckSPAlignment, SP_read, Option.bind_some, Function.comp_apply,
      Mem_read, Machine.writeX, h.mem, hread, p, Rind.AArch64.Base.index, Nat.mod_eq_of_lt hn]
    simp [unscaledIndex, hne, hn32, hindex, hn, Nat.mod_eq_of_lt hn, same, h.mem, h.gpr,
      Option.bind, Option.map]
    have same' : readLE s.vg.mem (s.vg.gpr n + s.vg.gpr m) 8 =
        s.vg.mem.read (s.vg.gpr n + s.vg.gpr m) 8 := by rfl
    funext i
    by_cases hi : i = t.index <;> simp [hi, same']

end ArmPilot
