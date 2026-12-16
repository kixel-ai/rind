module
public import ArmPilot.Rind
public import ArmPilot.TransferWords
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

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
  have ext : ExtendReg m.index .ExtendType_UXTX 0 64 = X_read m.index 64 := by
    funext b
    simp only [ExtendReg, X_read, normal]
    change some (extend ((b.x m.index).setWidth 64 ++ 0#0) 64, b) = some ((b.x m.index).setWidth 64, b)
    simp [extend]
  simp only [execute, run, decode_ldrb_reg_aarch64_instrs_memory_single_general_register,
    execute_aarch64_instrs_memory_single_general_register, reg_nat,
    show DecodeRegExtend 3 = pure .ExtendType_UXTX by rfl, pure_bind,
    X_read, X_set, normal, p, ← h.gpr, ← h.mem]
  simp [ext, X_read, normal, extend]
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
  simp only [Rind.AArch64.exec, ite_eq_right hne, State.load, Option.map_eq_some_iff,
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

end ArmPilot
