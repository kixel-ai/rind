module
public import ArmPilot.Frame
public import ArmPilot.MixedWords
public import ArmPilot.MontWords
public import ArmPilot.FallbackWords
public import ArmPilot.Carry
public import ArmPilot.Simd

public section
namespace ArmPilot
open VG.AArch64

structure RindResult (s : Rind.AArch64.State) (a b : Machine) (xs : List VG.Addr) : Prop
    extends RindRelated s b, Effects a b xs a.pc

theorem RindDecodes.refines {i f} (word : RindDecodes i f) (seq : f.branch = false)
    (run : ∀ s a t, RindRelated s a → Rind.AArch64.exec i s = some t →
      ∃ b, execute f a = some b ∧ RindResult t a b (accesses i (Rind.AArch64.addrs i s))) :
    RindRefines execute i := by
  obtain ⟨w, enc, dec⟩ := word
  refine ⟨w, enc, ?_⟩
  intro s a t h _ ok
  obtain ⟨b, hb, r⟩ := run s a t h ok
  exact ⟨_, stepped dec seq hb, ⟨⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩, r.fp⟩,
    ⟨r.x18, r.vl, congrArg (· + 4) r.pc, r.trace⟩⟩

theorem liftResult {s : Rind.AArch64.State} {a b t xs} (h : RindRelated s a)
    (r : Result t a b xs) : RindResult { s with vg := t } a b xs :=
  ⟨⟨r.toRelated, r.x29.trans h.fp⟩, r.toEffects⟩

theorem writeFP {s a} (h : RindRelated s a) (x : BitVec 64) :
    RindResult { s with x29 := x } a (a.writeX 29 x) [] where
  gpr r := by
    have ne : r.index ≠ 29 := by cases r <;> decide
    simp [Machine.writeX, ne, h.gpr]
  sp := h.sp
  nzcv := h.nzcv
  dit := h.dit
  low := h.low
  mem := h.mem
  fp := by simp [Machine.writeX]
  x18 := rfl
  vl := rfl
  pc := rfl
  trace := by simp [Machine.writeX]

theorem movFp_refines : RindRefines execute .movFp := by
  have word : RindDecodes .movFp (.add 29 31 0 0 0 0 1) := ⟨0x910003fd, rfl, rfl⟩
  apply word.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, writeFP h s.vg.sp⟩
  change some (a.writeX 29 ((AddWithCarry (a.sp.setWidth 64) 0 0).1.setWidth 64)) = _
  rw [plus]
  simp [h.sp]

theorem ldrFp_refines : RindRefines execute .ldrFp := by
  have word : RindDecodes .ldrFp (.ldrPost 29 31 16 1 3) := ⟨0xf84107fd, rfl, rfl⟩
  apply word.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.ite_none_right_eq_some, Option.map_eq_some_iff,
    State.load, Option.some.injEq] at ok
  obtain ⟨aligned, _, ⟨_, rfl⟩, rfl⟩ := ok
  have run := load_post a 29 (by decide) (by rw [h.sp, aligned])
  rw [h.sp, h.mem] at run
  have r := writeFP h (s.vg.mem.read s.vg.sp 8)
  exact ⟨_, run, ⟨⟨⟨r.gpr, rfl, r.nzcv, r.dit, r.low, r.mem⟩, r.fp⟩,
    ⟨r.x18, r.vl, r.pc, rfl⟩⟩⟩

/-- A nonnegative imm9 below 256 sign-extends to itself. -/
theorem imm9_ofNat (k : Nat) (h : k < 256) : sign_extend (BitVec.ofNat 9 k) 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp [sign_extend, BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_ofNat]
  all_goals first | omega | (split <;> omega)

private theorem load_fp (a : Machine) (off : BitVec 9) (h : a.sp.toNat % 16 = 0) :
    execute (.ldrPost 29 31 off 1 3) a = some
      { a.writeX 29 (VG.Mem.read a.mem a.sp 8) with sp := a.sp + sign_extend off 64, trace := a.trace ++ [a.sp] } := by
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_set,
    show (29 : BitVec 5).toNat = 29 by decide, show (31 : BitVec 5).toNat = 31 by decide,
    bne_self_eq_false, Bool.and_false]
  simp [StateT.run_bind, sp_ok h]
  rfl

theorem loadFp_refines (k : Fin 16) : RindRefines execute (.loadFp k) := by
  apply (mont_frame 0 k).2.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.ite_none_right_eq_some, Option.map_eq_some_iff,
    State.load, Option.some.injEq] at ok
  obtain ⟨aligned, _, ⟨_, rfl⟩, rfl⟩ := ok
  have run := load_fp a (.ofNat 9 (16 * k.val)) (by rw [h.sp, aligned])
  rw [h.sp, h.mem, imm9_ofNat (16 * k.val) (by omega)] at run
  have r := writeFP h (s.vg.mem.read s.vg.sp 8)
  exact ⟨_, run, ⟨⟨⟨r.gpr, rfl, r.nzcv, r.dit, r.low, r.mem⟩, r.fp⟩,
    ⟨r.x18, r.vl, r.pc, rfl⟩⟩⟩

theorem compareFlags {s a w} (h : RindRelated s a) (x y : BitVec w) (c : Bool) :
    RindResult { s with vg := s.vg.flagsAdd x (~~~y) c } a
      { a with nzcv := (AddWithCarry x (~~~y) (BitVec.ofBool c)).2 } [] :=
  ⟨⟨⟨h.gpr, h.sp, nzcv_sum s.vg x (~~~y) c, h.dit, h.low, h.mem⟩, h.fp⟩,
    ⟨rfl, rfl, rfl, by simp⟩⟩

theorem cmpImm_refines (n : Reg) (imm : Nat) (hi : imm < 4096) :
    RindRefines execute (.cmpImm n imm) := by
  apply (flags_words n n imm hi).2.2.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, ite_eq_left hi, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, compareFlags h (s.vg.gpr n) (.ofNat 64 imm) true⟩
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, normal]
  change some { a with nzcv := (AddWithCarry ((a.x n.index).setWidth 64)
    (~~~(extend (BitVec.ofNat 12 imm) 64)) 1).2 } = _
  rw [h.gpr, BitVec.setWidth_eq, show extend (BitVec.ofNat 12 imm) 64 = BitVec.ofNat 64 imm from
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) hi]
  rfl

theorem cmpImmW_refines (n : Reg) (imm : Fin 4096) :
    RindRefines execute (.cmpImmW n imm) := by
  apply (test_words n imm 0).1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, compareFlags h (s.vg.read .w n) (.ofNat 32 imm.val) true⟩
  have ex : extend (BitVec.ofNat 12 imm.val) 32 = BitVec.ofNat 32 imm.val :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) imm.isLt
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, normal,
    State.read, ← h.gpr, ← ex]
  rfl

theorem cmpReg_refines (n m : Reg) : RindRefines execute (.cmpReg n m) := by
  apply (cmp_word n m).1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, compareFlags h (s.vg.gpr n) (s.vg.gpr m) true⟩
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, normal]
  change some { a with nzcv := (AddWithCarry ((a.x n.index).setWidth 64)
    (~~~(((a.x m.index).setWidth 64) <<< 0)) 1).2 } = _
  simp [h.gpr]

theorem shifted_add (d n m : Reg) (sh : Fin 64) :
    RindRefines execute (.addLsr d n m sh) ∧ RindRefines execute (.addLsl d n m sh) := by
  refine ⟨(addLsr_word d n m sh).refines rfl ?_, (shifted_words d n m 0 sh).2.2.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
    simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
  · change some (a.writeX d.index ((AddWithCarry ((a.x n.index).setWidth 64)
    (((a.x m.index).setWidth 64) >>> (BitVec.ofNat 6 sh.val).toNat) 0).1.setWidth 64)) = _
    rw [plus, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sh.isLt]
    simp [h.gpr]
  · change some (a.writeX d.index ((AddWithCarry ((a.x n.index).setWidth 64)
    (((a.x m.index).setWidth 64) <<< (BitVec.ofNat 6 sh.val).toNat) 0).1.setWidth 64)) = _
    rw [plus, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sh.isLt]
    simp [h.gpr]

theorem neg_refines (d m : Reg) : RindRefines execute (.neg d m) := by
  apply (cmp_word d m).2.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .x d (0 - s.vg.gpr m))⟩
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
  change some (a.writeX d.index ((AddWithCarry 0
    (~~~(((a.x m.index).setWidth 64) <<< 0)) 1).1.setWidth 64)) = _
  rw [minus]
  simp [h.gpr]

theorem flags_refine (d n : Reg) (imm : Nat) (hi : imm < 4096) :
    RindRefines execute (.addsImm d n imm) ∧ RindRefines execute (.subsImm d n imm) := by
  have ex : extend (BitVec.ofNat 12 imm) 64 = BitVec.ofNat 64 imm :=
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) hi
  constructor
  · apply (flags_words d n imm hi).1.refines rfl
    intro s a t h ok
    simp only [Rind.AArch64.exec, ite_eq_left hi, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, liftResult h (h.withCarry .x d (s.vg.gpr n) (.ofNat 64 imm) false)⟩
    simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
      execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, X_set, normal]
    let res := AddWithCarry ((a.x n.index).setWidth 64) (extend (BitVec.ofNat 12 imm) 64) 0
    change some ({ a with nzcv := res.2 }.writeX d.index (res.1.setWidth 64)) = _
    unfold res
    rw [h.gpr, BitVec.setWidth_eq (x := s.vg.gpr n), ex]
    rfl
  · apply (flags_words d n imm hi).2.1.refines rfl
    intro s a t h ok
    simp only [Rind.AArch64.exec, ite_eq_left hi, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, liftResult h (h.withCarry .x d (s.vg.gpr n) (~~~(.ofNat 64 imm)) true)⟩
    simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
      execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, X_set, normal]
    let res := AddWithCarry ((a.x n.index).setWidth 64) (~~~(extend (BitVec.ofNat 12 imm) 64)) 1
    change some ({ a with nzcv := res.2 }.writeX d.index (res.1.setWidth 64)) = _
    unfold res
    rw [h.gpr, BitVec.setWidth_eq (x := s.vg.gpr n), ex]
    rfl

theorem adcZr_refines (d n : Reg) : RindRefines execute (.adcZr d n) := by
  apply (adcZr_word d n).refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .x d (s.vg.gpr n + BitVec.ofNat 64 s.vg.c.toNat))⟩
  simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
    execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal]
  change some (a.writeX d.index ((AddWithCarry ((a.x n.index).setWidth 64) 0#64
    (a.nzcv.extractLsb' 1 1)).1.setWidth 64)) = _
  rw [h.gpr, h.carryBit, carry_sum, BitVec.add_zero]
  simp only [BitVec.setWidth_eq]

theorem eor8_refines (d n m : VReg) : RindRefines execute (.eor8 d n m) := by
  apply (eor8_word d n m).refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  let v := ((s.vg.v n ^^^ s.vg.v m).setWidth 64)
  have hv := liftResult h (h.setV d (v.setWidth 2048))
  rw [BitVec.setWidth_setWidth_of_le _ (by decide)] at hv
  refine ⟨_, ?_, hv⟩
  simp only [execute, run, decode_bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
    vec_nat]
  change some (a.writeZ d.index (((a.z m.index).setWidth 64 ^^^
    ((0#64 ^^^ (a.z n.index).setWidth 64) &&& BitVec.allOnes 64)).setWidth 2048)) = _
  rw [BitVec.zero_xor, BitVec.and_allOnes, BitVec.xor_comm]
  simp (disch := decide) only [v, ← h.low, BitVec.setWidth_xor, BitVec.setWidth_setWidth_of_le]

theorem adjust_sp (k : Fin 4096) : RindRefines execute (.subSp k) ∧ RindRefines execute (.addSp k) := by
  obtain ⟨sub, add⟩ := stack_words k
  refine ⟨sub.refines rfl ?_, add.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
  · have run := subtract_sp a k.val k.isLt
    rw [h.sp] at run
    exact ⟨_, run, ⟨⟨⟨h.gpr, rfl, h.nzcv, h.dit, h.low, h.mem⟩, h.fp⟩,
      ⟨rfl, rfl, rfl, by simp [accesses, Rind.AArch64.addrs]⟩⟩⟩
  · have run := add_sp a k.val k.isLt
    rw [h.sp] at run
    exact ⟨_, run, ⟨⟨⟨h.gpr, rfl, h.nzcv, h.dit, h.low, h.mem⟩, h.fp⟩,
      ⟨rfl, rfl, rfl, by simp [accesses, Rind.AArch64.addrs]⟩⟩⟩

end ArmPilot
