module
public import Rind.Drop.Explore
public import Rind.Aarch64.SailCall
public import RindIsa.AArch64.Zero
import VerifiedGarbage.Proof.Framework.Inline
import VerifiedGarbage.Proof.Framework.Mem
import ArmPilot.Branch
import ArmPilot.Link
import ArmPilot.Frame
import all ArmPilot.Scope
@[expose] public section

/-!
# Release drop glue on Arm's Sail model

A `Fun` is a function as the release ELF holds it: its words, and the
relocations a linker resolves. `step` runs one word on symbolic registers. It
reads the word with sail-arm's own decoder (`ArmPilot.dispatch`), so no other
decoder is trusted, and refuses every form it does not list. `sound` proves it
over sail-arm's `execute`.
-/

namespace Rind.Drop.AArch64
open VG ArmPilot ArmPilot.Routine

/-- A function of the release build: its name, its words and its relocations. -/
structure Fun where
  name : String
  words : List Nat
  relocs : List Rind.AArch64.Reloc := []
  deriving DecidableEq

def Fun.object (f : Fun) : Object := ⟨some (f.words, f.relocs)⟩

/-- `f` is linked at its symbol: its plain words are as emitted, and each call
or tail branch encodes its callee's address, without a linker veneer. -/
structure Linked (im : Image) (f : Fun) : Prop where
  plain : ∀ i w, site f.object i = some (w, none) → im.fetch (wordPc (im.symbols f.name) i) = some (.ofNat 32 w)
  jump : ∀ i name, site f.object i = some (0x14000000, some ⟨4*i, "R_AARCH64_JUMP26", name, 0⟩) →
    ∃ off : BitVec 26, im.fetch (wordPc (im.symbols f.name) i) = some (0b000101#6 ++ off) ∧
      wordPc (im.symbols f.name) i + (off ++ 0#2).signExtend 64 = im.symbols name
  call : ∀ i name, site f.object i = some (0x94000000, some ⟨4*i, "R_AARCH64_CALL26", name, 0⟩) →
    ∃ off : BitVec 26, im.fetch (wordPc (im.symbols f.name) i) = some (0b100101#6 ++ off) ∧
      wordPc (im.symbols f.name) i + (off ++ 0#2).signExtend 64 = im.symbols name

/-- One step of sail-arm on the word the image holds at the PC. -/
def trans (im : Image) (a : Machine) (post : Machine → Prop) : Prop :=
  ∃ w b, im.fetch a.pc = some w ∧ ArmPilot.step execute w a = some b ∧ post b

theorem runs {im : Image} {a : Machine} {post : Machine → Prop} (h : Eventually (trans im) post a) :
    ∃ pcs z, im.Runs a pcs z ∧ post z := by
  induction h with
  | done a h => exact ⟨[], a, rfl, h⟩
  | step a _ go _ ih =>
    obtain ⟨w, b, fetch, ok, mid⟩ := go
    obtain ⟨pcs, z, run, h⟩ := ih b mid
    refine ⟨a.pc :: pcs, z, ?_, h⟩
    simp only [Image.Runs, List.length_cons, Image.run, fetch, ok, Option.bind_some]
    rw [show im.run pcs.length b = some (pcs, z) from run]
    rfl

theorem eventually {im : Image} {pcs : List Addr} : ∀ {a z : Machine} {post : Machine → Prop},
    im.Runs a pcs z → post z → Eventually (trans im) post a := by
  induction pcs with
  | nil =>
    intro a z post run h
    obtain rfl := (Prod.mk.inj (Option.some.inj run)).2
    exact .done _ h
  | cons p pcs ih =>
    intro a z post run h
    simp only [Image.Runs, List.length_cons, Image.run, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at run
    obtain ⟨w, fetch, b, ok, ⟨xs, y⟩, rest, eq⟩ := run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := Prod.mk.inj eq
    exact .step _ (· = b) ⟨w, b, fetch, ok, rfl⟩ fun _ e => e ▸ ih rest h

/-- A branch's field is a signed count of words. -/
private theorem words (off : BitVec 26) : (-2^25 ≤ off.toInt ∧ off.toInt < 2^25) ∧
    (off.toInt % 2^26).toNat = off.toNat ∧ BitVec.ofInt 64 (4 * off.toInt) = (off ++ 0#2).signExtend 64 := by
  have lo := off.le_toInt
  have hi := off.toInt_lt
  have eq := off.toInt_eq_toNat_cond
  have lt := off.isLt
  refine ⟨by omega, by split at eq <;> omega, congrArg (BitVec.ofInt 64) ?_⟩
  have nat : (off ++ 0#2).toNat = 4 * off.toNat := by
    simp [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, nat]
  split <;> split <;> omega

/-- `B` moves the PC by its field. -/
theorem step_b (off : BitVec 26) (a : Machine) :
    ArmPilot.step execute (0b000101#6 ++ off) a =
      some { a with pc := a.pc + (off ++ 0#2).signExtend 64 } := by
  obtain ⟨fits, nat, bytes⟩ := words off
  obtain ⟨w, enc, go⟩ := ArmPilot.jump off.toInt fits
  have word : w = 0b000101#6 ++ off := by
    rw [Rind.AArch64.jumpWord, ite_eq_left fits, nat] at enc
    refine BitVec.eq_of_toNat_eq ?_
    rw [← Option.some.inj enc, BitVec.toNat_append]
    rfl
  rw [← word, go, ArmPilot.target, ite_eq_left rfl, bytes]

/-- `BL` does too, and links. -/
theorem step_bl (off : BitVec 26) (a : Machine) :
    ArmPilot.step execute (0b100101#6 ++ off) a =
      some { a.writeX 30 (a.pc + 4) with pc := a.pc + (off ++ 0#2).signExtend 64 } := by
  obtain ⟨fits, nat, bytes⟩ := words off
  obtain ⟨w, enc, go⟩ := (ArmPilot.direct off.toInt fits).2
  have word : w = 0b100101#6 ++ off := by
    rw [ArmPilot.callWord, ite_eq_left fits, nat] at enc
    refine BitVec.eq_of_toNat_eq ?_
    rw [← Option.some.inj enc, BitVec.toNat_append]
    rfl
  rw [← word, go, ArmPilot.linked, bytes]

/-- `MOVZ Wd, #imm`. -/
theorem step_movz {w : BitVec 32} {d : BitVec 5} {imm : BitVec 16} (dec : dispatch w = some (.movz d imm 0 2 0))
    (nz : d ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (imm.setWidth 64) with pc := a.pc + 4 } := by
  have h : (d.toNat == 31) = false := beq_eq_false_iff_ne.mpr fun h => nz (BitVec.eq_of_toNat_eq h)
  have run : execute (.movz d imm 0 2 0) a = some (a.writeX d.toNat (imm.setWidth 64)) := by
    simp only [execute, ArmPilot.run, decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide,
      execute_aarch64_instrs_integer_ins_ext_insert_movewide, X_set, h]
    refine Eq.trans (b := some (a.writeX d.toNat
      ((0#32 &&& ~~~(0xffff#32 <<< 0) ||| imm.setWidth 32 <<< 0).setWidth 64))) rfl ?_
    simp
  exact stepped dec rfl run

private theorem reg31 {d : BitVec 5} (nz : d ≠ 31) : (d.toNat == 31) = false :=
  beq_eq_false_iff_ne.mpr fun h => nz (BitVec.eq_of_toNat_eq h)

/-- `LDRB Wt, [Xn], #imm`. -/
theorem step_ldrb {w : BitVec 32} {t n : BitVec 5} {imm : BitVec 9} (dec : dispatch w = some (.ldrbPost t n imm 1 0))
    (nt : t ≠ 31) (nn : n ≠ 31) (ne : n ≠ t) (a : Machine) : ArmPilot.step execute w a =
      some { ({ a with trace := a.trace ++ [a.x n.toNat] }.writeX t.toNat ((a.mem (a.x n.toNat)).setWidth 64)).writeX
        n.toNat (a.x n.toNat + imm.signExtend 64) with pc := a.pc + 4 } := by
  have ne : (n.toNat == t.toNat) = false := beq_eq_false_iff_ne.mpr fun h => ne (BitVec.eq_of_toNat_eq h)
  have byte : ((readLE a.mem (a.x n.toNat) 1).setWidth 32).setWidth 64 = (a.mem (a.x n.toNat)).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have := (a.mem (a.x n.toNat)).isLt
    simp [readLE]
  refine stepped dec rfl ?_
  rw [← byte]
  simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, X_set, reg31 nt, reg31 nn, ne]
  rfl

/-- Subtracting as Arm does sets Z where the operands are equal. -/
private theorem zero_flag (x y : BitVec 32) :
    (AddWithCarry x (~~~y) 1).2.extractLsb' 2 1 = BitVec.ofBool (x == y) := by
  have sum : BitVec.ofNat 32 (x.toNat + (~~~y).toNat + (1 : BitVec 1).toNat) = x - y := by
    apply BitVec.eq_of_toNat_eq
    have := y.isLt
    simp only [BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub, show (1 : BitVec 1).toNat = 1 from rfl]
    omega
  have bit (n z c v : BitVec 1) : (((n ++ z) ++ c) ++ v).extractLsb' 2 1 = z := by
    revert n z c v; decide
  simp only [AddWithCarry, sum]
  refine (bit _ _ _ _).trans ?_
  rw [show (x - y == 0) = (x == y) by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, BitVec.sub_eq_iff_eq_add]
    simp]
  cases x == y <;> rfl

/-- Comparing a byte as a word is comparing the byte. -/
private theorem byte_eq (x : BitVec 8) (imm : BitVec 12) (h : imm.toNat < 256) :
    ((x.setWidth 64).setWidth 32 == imm.setWidth 32) = (x == imm.setWidth 8) := by
  have := x.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth]
  omega

/-- `CMP Wn, #imm`, of which only Z matters here. -/
theorem step_cmp {w : BitVec 32} {n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.subsImm 31 n imm 0 1 1 0))
    (nn : n ≠ 31) (a : Machine) : ∃ f : BitVec 4, f.extractLsb' 2 1 = BitVec.ofBool ((a.x n.toNat).setWidth 32 == imm.setWidth 32) ∧
      ArmPilot.step execute w a = some { a with nzcv := f, pc := a.pc + 4 } := by
  let f := (AddWithCarry ((a.x n.toNat).setWidth 32) (~~~(imm.setWidth 32)) 1).2
  refine ⟨f, zero_flag _ _, stepped (b := { a with nzcv := f }) dec rfl ?_⟩
  simp only [execute, ArmPilot.run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_read, reg31 nn]
  rfl

/-- `CSEL Xd, Xn, XZR, EQ`. -/
theorem step_csel {w : BitVec 32} {d n : BitVec 5} (dec : dispatch w = some (.csel d n 0 0 31 0 1))
    (nd : d ≠ 31) (nn : n ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (if a.nzcv.extractLsb' 2 1 = 1#1 then a.x n.toNat else 0) with pc := a.pc + 4 } := by
  refine stepped dec rfl ?_
  have holds : (ConditionHolds 0).run a = some (a.nzcv.extractLsb' 2 1 == 1#1, a) := rfl
  simp only [execute, ArmPilot.run, decode_csel_aarch64_instrs_integer_conditional_select,
    execute_aarch64_instrs_integer_conditional_select, X_read, X_set, reg31 nd, reg31 nn, StateT.run_bind, holds,
    Option.bind_eq_bind, Option.bind_some]
  by_cases z : a.nzcv.extractLsb' 2 1 = 1#1
  · simp only [z]
    rfl
  · simp only [beq_eq_false_iff_ne.mpr z, z]
    rfl

/-- `STP Xt, Xu, [SP, #off]!`. -/
theorem step_stp {w : BitVec 32} {t u : BitVec 5} {off : BitVec 7} (dec : dispatch w = some (.stpPre t 31 u off 0 2))
    (nt : t ≠ 31) (nu : u ≠ 31) {a : Machine} (al : a.sp.toNat % 16 = 0) {p : Addr} (at' : a.sp + off.signExtend 64 <<< 3 = p) :
    ArmPilot.step execute w a = some { a with
      sp := p, mem := (Mem.write a.mem p 8 (a.x t.toNat)).write (p + 8) 8 (a.x u.toNat)
      trace := (a.trace ++ [p]) ++ [p + 8], pc := a.pc + 4 } := by
  have run : execute (.stpPre t 31 u off 0 2) a = some { a with
      sp := p, mem := (Mem.write a.mem p 8 (a.x t.toNat)).write (p + 8) 8 (a.x u.toNat)
      trace := (a.trace ++ [p]) ++ [p + 8] } := by
    subst p
    simp only [execute, ArmPilot.run, decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx,
      execute_aarch64_instrs_memory_pair_general_post_idx, X_read, reg31 nt, reg31 nu]
    simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
    rfl
  exact stepped dec rfl run

/-- `LDP Xt, Xu, [SP], #off`. -/
theorem step_ldp {w : BitVec 32} {t u : BitVec 5} {off : BitVec 7} (dec : dispatch w = some (.ldpPost t 31 u off 1 2))
    (nt : t ≠ 31) (nu : u ≠ 31) (ne : t ≠ u) {a : Machine} (al : a.sp.toNat % 16 = 0) :
    ArmPilot.step execute w a = some { (a.writeX t.toNat (Mem.read a.mem a.sp 8)).writeX u.toNat (Mem.read a.mem (a.sp + 8) 8) with
      sp := a.sp + off.signExtend 64 <<< 3, trace := (a.trace ++ [a.sp]) ++ [a.sp + 8], pc := a.pc + 4 } := by
  have ne : (t.toNat == u.toNat) = false := beq_eq_false_iff_ne.mpr fun h => ne (BitVec.eq_of_toNat_eq h)
  have run : execute (.ldpPost t 31 u off 1 2) a = some
      { (a.writeX t.toNat (Mem.read a.mem a.sp 8)).writeX u.toNat (Mem.read a.mem (a.sp + 8) 8) with
        sp := a.sp + off.signExtend 64 <<< 3, trace := (a.trace ++ [a.sp]) ++ [a.sp + 8] } := by
    simp only [execute, ArmPilot.run, decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx,
      execute_aarch64_instrs_memory_pair_general_post_idx, X_set, reg31 nt, reg31 nu, ne]
    simp [-List.append_assoc, StateT.run_bind, sp_ok al, sign_extend]
    rfl
  exact stepped dec rfl run

/-- `STR Xt, [SP, #8*imm]`. -/
theorem step_str {w : BitVec 32} {t : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.str t 31 imm 0 3))
    (nt : t ≠ 31) {a : Machine} (al : a.sp.toNat % 16 = 0) {p : Addr} (at' : a.sp + imm.setWidth 64 <<< 3 = p) :
    ArmPilot.step execute w a = some { a with
      mem := Mem.write a.mem p 8 (a.x t.toNat), trace := a.trace ++ [p], pc := a.pc + 4 } := by
  have run : execute (.str t 31 imm 0 3) a = some { a with
      mem := Mem.write a.mem p 8 (a.x t.toNat), trace := a.trace ++ [p] } := by
    subst p
    simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, reg31 nt]
    simp [StateT.run_bind, sp_ok al]
    rfl
  exact stepped dec rfl run

/-- `LDR Xt, [SP, #8*imm]`. -/
theorem step_ldr {w : BitVec 32} {t : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.ldr t 31 imm 1 3))
    (nt : t ≠ 31) {a : Machine} (al : a.sp.toNat % 16 = 0) {p : Addr} (at' : a.sp + imm.setWidth 64 <<< 3 = p) :
    ArmPilot.step execute w a = some { a.writeX t.toNat (Mem.read a.mem p 8) with
      trace := a.trace ++ [p], pc := a.pc + 4 } := by
  have run : execute (.ldr t 31 imm 1 3) a = some { a.writeX t.toNat (Mem.read a.mem p 8) with
      trace := a.trace ++ [p] } := by
    subst p
    simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_set, reg31 nt]
    simp [StateT.run_bind, sp_ok al]
    rfl
  exact stepped dec rfl run

/-- `ADD Xd, Xn, #imm`, where register 31 is SP. -/
theorem step_add {w : BitVec 32} {d n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.add d n imm 0 0 0 1))
    (nd : d ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat ((if n = 31 then a.sp else a.x n.toNat) + imm.setWidth 64) with pc := a.pc + 4 } := by
  have run : execute (.add d n imm 0 0 0 1) a =
      some (a.writeX d.toNat ((if n = 31 then a.sp else a.x n.toNat) + imm.setWidth 64)) := by
    by_cases h : n = 31
    · subst h
      simp only [execute, ArmPilot.run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
        execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_set, reg31 nd]
      change some (a.writeX d.toNat ((AddWithCarry (a.sp.setWidth 64) (extend imm 64) 0).1.setWidth 64)) = _
      rw [plus, BitVec.setWidth_eq, BitVec.setWidth_eq]
      rfl
    · simp only [execute, ArmPilot.run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
        execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_set, X_read, reg31 nd, reg31 h, h]
      change some (a.writeX d.toNat ((AddWithCarry ((a.x n.toNat).setWidth 64) (extend imm 64) 0).1.setWidth 64)) = _
      rw [plus, BitVec.setWidth_eq, BitVec.setWidth_eq]
      rfl
  exact stepped dec rfl run

/-- `ADD Xd, Xn, Xm`, whose second operand is shifted by nothing. -/
theorem step_addReg {w : BitVec 32} {d n m : BitVec 5} (dec : dispatch w = some (.addReg d n 0 m 0 0 0 1))
    (nd : d ≠ 31) (nn : n ≠ 31) (nm : m ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (a.x n.toNat + a.x m.toNat) with pc := a.pc + 4 } := by
  have run : execute (.addReg d n 0 m 0 0 0 1) a = some (a.writeX d.toNat (a.x n.toNat + a.x m.toNat)) := by
    simp only [execute, ArmPilot.run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, X_set, reg31 nd]
    simp only [DecodeShift, ShiftReg, X_read, reg31 nn, reg31 nm]
    refine Eq.trans (b := some (a.writeX d.toNat
      ((AddWithCarry ((a.x n.toNat).setWidth 64) ((a.x m.toNat).setWidth 64 <<< 0) 0).1.setWidth 64))) rfl ?_
    rw [plus, BitVec.shiftLeft_zero, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]
  exact stepped dec rfl run

/-- `MOV Xd, Xm`, an `ORR` with XZR. -/
theorem step_mov {w : BitVec 32} {d m : BitVec 5} (dec : dispatch w = some (.orrR d 31 0 m 0 0 1 1))
    (nd : d ≠ 31) (nm : m ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a.writeX d.toNat (a.x m.toNat) with pc := a.pc + 4 } := by
  have run : execute (.orrR d 31 0 m 0 0 1 1) a = some (a.writeX d.toNat (a.x m.toNat)) := by
    simp only [execute, ArmPilot.run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, X_set, reg31 nd]
    simp only [DecodeShift, ShiftReg, X_read, reg31 nm]
    refine Eq.trans (b := some (a.writeX d.toNat ((0#64 ||| (a.x m.toNat).setWidth 64 <<< 0).setWidth 64))) rfl ?_
    simp
  exact stepped dec rfl run

/-- `LDRB Wt, [Xn, #imm]`. -/
theorem step_ldrbOff {w : BitVec 32} {t n : BitVec 5} {imm : BitVec 12} (dec : dispatch w = some (.ldrb t n imm 1 0))
    (nt : t ≠ 31) (nn : n ≠ 31) (a : Machine) :
    ArmPilot.step execute w a = some { a.writeX t.toNat ((a.mem (a.x n.toNat + imm.setWidth 64)).setWidth 64) with
      trace := a.trace ++ [a.x n.toNat + imm.setWidth 64], pc := a.pc + 4 } := by
  have run : execute (.ldrb t n imm 1 0) a = some { a.writeX t.toNat ((a.mem (a.x n.toNat + imm.setWidth 64)).setWidth 64) with
      trace := a.trace ++ [a.x n.toNat + imm.setWidth 64] } := by
    have byte (p : Addr) : ((readLE a.mem p 1).setWidth 32).setWidth 64 = (a.mem p).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      have := (a.mem p).isLt
      simp [readLE]
    rw [← byte]
    simp only [execute, ArmPilot.run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
      execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_read, X_set, reg31 nt, reg31 nn]
    refine Eq.trans (b := some { a.writeX t.toNat
      (((readLE a.mem (a.x n.toNat + imm.setWidth 64 <<< 0) 1).setWidth 32).setWidth 64) with
      trace := a.trace ++ [a.x n.toNat + imm.setWidth 64 <<< 0] }) ?_ (by rw [BitVec.shiftLeft_zero])
    rfl
  exact stepped dec rfl run

/-- `CBZ Wt, #off`. -/
theorem step_cbz {w : BitVec 32} {t : BitVec 5} {off : BitVec 19} (dec : dispatch w = some (.cbz t off 0 0))
    (nt : t ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a with pc := a.pc + if (a.x t.toNat).setWidth 32 = 0 then (off ++ 0#2).signExtend 64 else 4 } := by
  have go (z : Bool) : ((if z == true then do
        let pc ← PC_read ()
        BranchTo (pc + (off ++ 0#2).signExtend 64) .BranchType_DIR true
      else BranchNotTaken .BranchType_DIR true).run a).map Prod.snd =
      some { a with pc := a.pc + if z = true then (off ++ 0#2).signExtend 64 else 4 } := by cases z <;> rfl
  have run : execute (.cbz t off 0 0) a =
      some { a with pc := a.pc + if (a.x t.toNat).setWidth 32 = 0 then (off ++ 0#2).signExtend 64 else 4 } := by
    simp only [execute, ArmPilot.run, decode_cbnz_aarch64_instrs_branch_conditional_compare,
      execute_aarch64_instrs_branch_conditional_compare, X_read, reg31 nt]
    refine (go ((a.x t.toNat).setWidth 32 == 0)).trans ?_
    simp only [beq_iff_eq]
  simp only [ArmPilot.step, dec, Fields.branch, Option.bind_eq_bind, Option.bind_some, run]
  rfl

/-- `TBZ Wt, #bit, #off`. -/
theorem step_tbz {w : BitVec 32} {t bit : BitVec 5} {off : BitVec 14} (dec : dispatch w = some (.tbz t off bit 0 0))
    (nt : t ≠ 31) (a : Machine) : ArmPilot.step execute w a =
      some { a with pc := a.pc + if ((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 = 0 then
        (off ++ 0#2).signExtend 64 else 4 } := by
  have go (z : Bool) : ((if z = true then do
        let pc ← PC_read ()
        BranchTo (pc + (off ++ 0#2).signExtend 64) .BranchType_DIR true
      else BranchNotTaken .BranchType_DIR true).run a).map Prod.snd =
      some { a with pc := a.pc + if z = true then (off ++ 0#2).signExtend 64 else 4 } := by cases z <;> rfl
  have run : execute (.tbz t off bit 0 0) a =
      some { a with pc := a.pc + if ((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 = 0 then
        (off ++ 0#2).signExtend 64 else 4 } := by
    have pos : ((0 : BitVec 1) ++ bit).toNat = bit.toNat := by simp
    have fits : (bit.toNat < if ((0 : BitVec 1) == 1#1) = true then 64 else 32) = True := eq_true bit.isLt
    simp only [execute, ArmPilot.run, decode_tbz_aarch64_instrs_branch_conditional_test,
      execute_aarch64_instrs_branch_conditional_test, X_read, reg31 nt, pos, fits, ite_true]
    refine (go (((a.x t.toNat).setWidth 32).extractLsb' bit.toNat 1 == 0)).trans ?_
    simp only [beq_iff_eq]
  simp only [ArmPilot.step, dec, Fields.branch, Option.bind_eq_bind, Option.bind_some, run]
  rfl

/-- `RET`. -/
theorem step_ret {w : BitVec 32} (dec : dispatch w = some (.ret 0 30 0 0 2 0)) (a : Machine) :
    ArmPilot.step execute w a = some { a with pc := a.x 30 } := by
  simp only [ArmPilot.step, dec]
  rfl

section Wipe
open Rind.AArch64

/-- What the AAPCS64 has a callee keep. -/
abbrev Kept := (AArch64.Reg → BitVec 64) × BitVec 64 × BitVec 64 × (AArch64.VReg → BitVec 128)

def kept (s : Rind.AArch64.State) : Kept :=
  (fun r => if r ∈ AArch64.preserved then s.vg.gpr r else 0, s.x29, s.vg.sp,
    fun r => if r ∈ AArch64.preservedV then s.vg.v r else 0)

private theorem write_kept (s : VG.AArch64.State) (x : BitVec 64) (sz : AArch64.Size) (d : AArch64.Reg) (v : BitVec sz.bits)
    (h : d ∉ AArch64.preserved) : kept ⟨s.write sz d v, x⟩ = kept ⟨s, x⟩ := by
  refine congrArg (·, _) (funext fun r => ?_)
  dsimp only [VG.AArch64.State.write]
  by_cases e : r = d
  · subst e; simp [h]
  · simp [e]

private theorem store_kept {s t : VG.AArch64.State} {x a : BitVec 64} {n : Nat} {v : BitVec (8 * n)}
    (h : s.store a n v = some t) : kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
  unfold VG.AArch64.State.store at h
  split at h <;> cases h
  rfl

private theorem zero_kept {s t : Rind.AArch64.State} {l} (e : Exec isa Zero.prog s l t) : kept t = kept s := by
  refine e.keep kept (ok := fun i => (∀ s s', isa.exec i s = some s' → kept s' = kept s) ∧ ∀ s s', isa.pop i s s' = none)
    (fun h e => h.1 _ _ e) (fun h _ p _ => by rw [h.2] at p; cases p) ?_ (.inl rfl)
  intro i hi
  simp only [Zero.prog, Rind.Zero.program, Rind.Zero.Phase.prog, Rind.Zero.Phase.body, Zero.start, Zero.wide,
    Zero.word, Zero.byte, Zero.phase, instrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  have x0 : AArch64.Reg.x0 ∉ AArch64.preserved := by decide
  have x1 : AArch64.Reg.x1 ∉ AArch64.preserved := by decide
  have x2 : AArch64.Reg.x2 ∉ AArch64.preserved := by decide
  have flags (n : Nat) : ∀ s s', isa.exec (.cmpImm .x1 n) s = some s' → kept s' = kept s := by
    intro s s' h
    simp only [isa, Rind.AArch64.exec] at h
    split at h <;> cases h
    rfl
  have vg {i : VG.AArch64.Instr} (step : ∀ s t x, VG.AArch64.exec i s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩) :
      ∀ s s', isa.exec (.vg i) s = some s' → kept s' = kept s := by
    intro s s' h
    obtain ⟨t, h, eq⟩ := Option.map_eq_some_iff.mp (show (VG.AArch64.exec i s.vg).map (⟨·, s.x29⟩) = some s' from h)
    rw [← eq]
    exact step s.vg t s.x29 h
  have zero : ∀ s t x, VG.AArch64.exec (.vop (.movi0 .v0)) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec, AArch64.VOp.eval, Option.map_some, Option.some.injEq] at h
    subst t
    refine congrArg (fun v => ((_, _, _, v) : Kept)) (funext fun r => ?_)
    dsimp only [VG.AArch64.State.setV]
    cases r <;> rfl
  have eor : ∀ s t x, VG.AArch64.exec (.logic .eor .x .x2 .x2 .x2) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    cases h
    exact write_kept _ _ _ _ _ x2
  have add (n : Nat) : ∀ s t x, VG.AArch64.exec (.addImm .x .x0 .x0 n) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    split at h <;> cases h
    exact write_kept _ _ _ _ _ x0
  have sub (n : Nat) : ∀ s t x, VG.AArch64.exec (.subImm .x .x1 .x1 n) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    split at h <;> cases h
    exact write_kept _ _ _ _ _ x1
  have strq : ∀ s t x, VG.AArch64.exec (.strq .v0 .x0 0) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact store_kept h
  have str : ∀ s t x, VG.AArch64.exec (.str .x .x2 .x0 0) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact store_kept h
  have strb : ∀ s t x, VG.AArch64.exec (.strb .x2 .x0 0) s = some t → kept ⟨t, x⟩ = kept ⟨s, x⟩ := by
    intro s t x h
    simp only [VG.AArch64.exec] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact store_kept h
  simp only [or_assoc, false_or] at hi
  rcases hi with rfl | hi
  · exact ⟨vg zero, fun _ _ => rfl⟩
  rcases hi with rfl | hi
  · exact ⟨vg eor, fun _ _ => rfl⟩
  repeat' rcases hi with rfl | hi
  all_goals first
    | exact ⟨flags _, fun _ _ => rfl⟩
    | exact ⟨vg (add _), fun _ _ => rfl⟩
    | exact ⟨vg (sub _), fun _ _ => rfl⟩
    | exact ⟨vg strq, fun _ _ => rfl⟩
    | exact ⟨vg str, fun _ _ => rfl⟩
    | exact ⟨vg strb, fun _ _ => rfl⟩

/-- The machine's registers and memory as RindIsa sees them, with only the
wiped range writable. -/
private def stateOf (im : Image) (a : Machine) : Rind.AArch64.State where
  vg := { gpr := fun r => a.x r.index, sp := a.sp, nf := a.nzcv[3], zf := a.nzcv[2], c := a.nzcv[1],
          vf := a.nzcv[0], dit := a.dit, v := fun r => (a.z r.index).setWidth 128, mem := a.mem, rd := [],
          wr := [⟨a.x 0, (a.x 1).toNat⟩], syms := im.symbols }
  x29 := a.x 29

private theorem stateOf_related (im : Image) (a : Machine) : RindRelated (stateOf im a) a where
  gpr _ := rfl
  sp := rfl
  nzcv := by
    change a.nzcv = BitVec.ofBool a.nzcv[3] ++ BitVec.ofBool a.nzcv[2] ++ BitVec.ofBool a.nzcv[1] ++ BitVec.ofBool a.nzcv[0]
    generalize a.nzcv = v
    revert v; decide
  dit := rfl
  low _ := rfl
  mem := rfl
  fp := rfl

/-- What a routine returning to `a`'s link leaves as the AAPCS64 says. -/
structure Returned (a z : Machine) : Prop where
  pc : z.pc = a.x 30
  sp : z.sp = a.sp
  saved : ∀ r, 19 ≤ r → r ≤ 30 → z.x r = a.x r
  savedV : ∀ r, 8 ≤ r → r < 16 → (z.z r).setWidth 64 = (a.z r).setWidth 64

/-- The release `zero_bytes`, at its symbol, wipes `x1` bytes at `x0` and returns. -/
theorem zero_bytes {im : Image} {a : Machine} (load : LoadedCode im Zero.prog a.pc) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧ z.mem = Rind.Zero.wipe a.mem (a.x 0) (a.x 1).toNat := by
  have rel := stateOf_related im a
  obtain ⟨t, l, run, mem, _⟩ := Zero.correct (stateOf im a) rfl
  have same := zero_kept run
  simp only [kept, Prod.mk.injEq] at same
  obtain ⟨gpr, fp, sp, v⟩ := same
  have gpr (r : AArch64.Reg) (h : r ∈ AArch64.preserved) : t.vg.gpr r = (stateOf im a).vg.gpr r := by
    simpa only [ite_eq_left h] using congrFun gpr r
  have link := gpr .x30 (by decide)
  obtain ⟨pcs, z, path, rz, pc⟩ :=
    sailRun (by decide +kernel) (by decide +kernel) (by decide +kernel) run link load rel rfl
  refine ⟨pcs, z, path, ⟨pc, rz.sp.trans sp, fun r lo hi => ?_, fun r lo hi => ?_⟩, rz.mem.trans mem⟩
  · have x (q : AArch64.Reg) (h : q ∈ AArch64.preserved) (e : q.index = r) : z.x r = a.x r := by
      rw [← e]; exact (rz.gpr q).trans (gpr q h)
    have : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact x .x19 (by decide) rfl
    · exact x .x20 (by decide) rfl
    · exact x .x21 (by decide) rfl
    · exact x .x22 (by decide) rfl
    · exact x .x23 (by decide) rfl
    · exact x .x24 (by decide) rfl
    · exact x .x25 (by decide) rfl
    · exact x .x26 (by decide) rfl
    · exact x .x27 (by decide) rfl
    · exact x .x28 (by decide) rfl
    · exact rz.fp.trans fp
    · exact x .x30 (by decide) rfl
  · have y (q : AArch64.VReg) (h : q ∈ AArch64.preservedV) (e : q.index = r) :
        (z.z r).setWidth 64 = (a.z r).setWidth 64 := by
      have low := congrFun v q
      simp only [ite_eq_left h] at low
      have low := congrArg (BitVec.setWidth 64) ((rz.low q).trans low)
      rw [e] at low
      simpa only [stateOf, e, BitVec.setWidth_setWidth_of_le _ (show 64 ≤ 128 by decide)] using low
    have : r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact y .v8 (by decide) rfl
    · exact y .v9 (by decide) rfl
    · exact y .v10 (by decide) rfl
    · exact y .v11 (by decide) rfl
    · exact y .v12 (by decide) rfl
    · exact y .v13 (by decide) rfl
    · exact y .v14 (by decide) rfl
    · exact y .v15 (by decide) rfl
end Wipe

/-! ## Symbolic execution -/

/-- What a register or a stack slot holds: a register's value on entry, a
constant, the value's byte at `off` on entry, that byte's address, the address
of a word of a function, or anything. -/
inductive Val where
  | init (r : Nat)
  | const (n : BitVec 64)
  | byte (off : Nat)
  | field (off : Nat)
  | link (f : Fun) (i : Nat)
  | junk
  deriving DecidableEq

/-- Where in the value this points. -/
def Val.offset : Val → Option Nat
  | .init r => if r = 0 then some 0 else none
  | .field off => some off
  | _ => none

/-- What a function whose `x0` holds this returns. -/
def Val.ret : Val → Ret
  | .const n => if n = 0 then .null else .any
  | .field off => .field off
  | _ => .any

/-- A point on a path: the next word of a function, what the registers hold,
the quadwords from the stack pointer up to the entry's, the ones stored below
that, latest first, the byte of the value that Z compares and with what, and
what the path found of the value and did to it. -/
structure Sym where
  fn : Fun
  at' : Nat := 0
  regs : Nat → Val := .init
  depth : Nat := 0
  slots : List (Nat × Val) := []
  flags : Option (Nat × BitVec 8) := none
  facts : List Fact := []
  effects : List Effect := []

/-- No path here waits for another. -/
instance : Same Sym := ⟨fun _ _ => false, nofun⟩

def Sym.set (s : Sym) (r : Nat) (v : Val) : Sym := { s with regs := fun q => if q = r then v else s.regs q }

/-- `x19`-`x30`, the link included, hold what they did on entry. -/
def Sym.keeps (s : Sym) : Bool := (List.range' 19 12).all fun r => s.regs r = .init r

/-- The release build's name for the wipe, whose program `Zero.correct` is about. -/
def zeroName : String := "rind::low::aarch64::cpu::zero_bytes"

/-- The wipe, which the AAPCS64 lets change every register but `x19`-`x30`. -/
def Sym.wipe (size : Nat) (s : Sym) : Option Sym :=
  match (s.regs 0).offset, s.regs 1 with
  | some off, .const n =>
    if off + n.toNat ≤ size then
      some { s with
        regs := fun r => if 19 ≤ r ∧ r ≤ 30 then s.regs r else .junk
        flags := none, effects := s.effects ++ [.wipe [] off (.const n.toNat)] }
    else none
  | _, _ => none

/-- Return to where the link says: a caller on the path, or the entry's own. -/
def Sym.back (s : Sym) : Option (Next Sym) :=
  match s.regs 30 with
  | .link f i => some (.go [{ s with fn := f, at' := i }])
  | _ => if s.keeps ∧ s.depth = 0 then some (.done ⟨s.facts, s.effects, (s.regs 0).ret⟩) else none

/-- A branch to a symbol: the wipe runs whole, and any other function from its entry. -/
def Sym.to (code : List Fun) (size : Nat) (s : Sym) (name : String) : Option (Next Sym) :=
  if name = zeroName then (s.wipe size).bind Sym.back
  else (code.find? (·.name == name)).map fun f => .go [{ s with fn := f, at' := 0 }]

/-- The byte `off` past where `xn` points: where that is in the value, and what the byte holds. -/
def Sym.load (size : Nat) (s : Sym) (n off : Nat) : Option (Nat × Val) := do
  let base ← (s.regs n).offset
  let zero ← wiped size (base + off) s.effects
  return (base, if zero then .const 0 else .byte (base + off))

/-- One word on symbolic registers, or one wipe, for a value of `size` bytes
and `room` bytes of stack. -/
def step (code : List Fun) (size room : Nat) (s : Sym) : Option (Next Sym) :=
  let on (s : Sym) : Option (Next Sym) := some (.go [{ s with at' := s.at' + 1 }])
  match site s.fn.object s.at' with
  | some (w, none) =>
    match dispatch (.ofNat 32 w) with
    | some (.movz d imm 0 2 0) => if d = 31 then none else on (s.set d.toNat (.const (imm.setWidth 64)))
    -- mov xd, xm
    | some (.orrR d 31 0 m 0 0 1 1) => if d = 31 ∨ m = 31 then none else on (s.set d.toNat (s.regs m.toNat))
    -- add xd, xn, #imm, where register 31 is sp
    | some (.add d n imm 0 0 0 1) =>
      if d = 31 then none
      else on (s.set d.toNat (match if n = 31 then none else (s.regs n.toNat).offset with
        | some off => .field (off + imm.toNat)
        | none => .junk))
    -- add xd, xn, xm
    | some (.addReg d n 0 m 0 0 0 1) =>
      match (s.regs n.toNat).offset, s.regs m.toNat with
      | some off, .const k => if d = 31 ∨ n = 31 ∨ m = 31 then none else on (s.set d.toNat (.field (off + k.toNat)))
      | _, _ => none
    -- stp xt, xu, [sp, #off]!
    | some (.stpPre t 31 u off 0 2) =>
      let depth := s.depth + (128 - off.toNat)
      if t = 31 ∨ u = 31 ∨ off.msb = false ∨ 126 < off.toNat ∨ s.depth % 2 = 1 ∨ room < 8 * depth then none
      else on { s with depth, slots := (depth - 1, s.regs u.toNat) :: (depth, s.regs t.toNat) :: s.slots }
    -- ldp xt, xu, [sp], #off
    | some (.ldpPost t 31 u off 1 2) =>
      match s.slots.lookup s.depth, s.slots.lookup (s.depth - 1) with
      | some v, some v' =>
        if t = 31 ∨ u = 31 ∨ t = u ∨ off.msb = true ∨ s.depth % 2 = 1 ∨ s.depth < 2 ∨ s.depth < off.toNat then none
        else on { (s.set t.toNat v).set u.toNat v' with depth := s.depth - off.toNat }
      | _, _ => none
    -- str xt, [sp, #8*imm]
    | some (.str t 31 imm 0 3) =>
      if t = 31 ∨ s.depth % 2 = 1 ∨ s.depth ≤ imm.toNat then none
      else on { s with slots := (s.depth - imm.toNat, s.regs t.toNat) :: s.slots }
    -- ldr xt, [sp, #8*imm]
    | some (.ldr t 31 imm 1 3) =>
      match s.slots.lookup (s.depth - imm.toNat) with
      | some v => if t = 31 ∨ s.depth % 2 = 1 ∨ s.depth ≤ imm.toNat then none else on (s.set t.toNat v)
      | none => none
    -- ldrb wt, [xn], #imm
    | some (.ldrbPost t n imm 1 0) =>
      match s.load size n.toNat 0 with
      | some (off, v) =>
        if t = 31 ∨ n = 31 ∨ n = t ∨ imm.msb = true then none
        else on ((s.set t.toNat v).set n.toNat (.field (off + imm.toNat)))
      | none => none
    -- ldrb wt, [xn, #imm]
    | some (.ldrb t n imm 1 0) =>
      match s.load size n.toNat imm.toNat with
      | some (_, v) => if t = 31 ∨ n = 31 then none else on (s.set t.toNat v)
      | none => none
    -- cmp wn, #imm
    | some (.subsImm 31 n imm 0 1 1 0) =>
      match s.regs n.toNat with
      | .byte off => if n = 31 ∨ 256 ≤ imm.toNat then none else on { s with flags := some (off, imm.setWidth 8) }
      | _ => none
    -- csel xd, xn, xzr, eq
    | some (.csel d n 0 0 31 0 1) =>
      match s.flags with
      | some (off, k) =>
        let after (z : Bool) : Sym :=
          { s.set d.toNat (if z then s.regs n.toNat else .const 0) with at' := s.at' + 1, facts := ⟨off, k, z⟩ :: s.facts }
        if d = 31 ∨ n = 31 then none else some (.go [after true, after false])
      | none => none
    -- cbz wt, #off, where the register's value is known
    | some (.cbz t off 0 0) =>
      match s.regs t.toNat with
      | .const n =>
        if t = 31 ∨ off.msb = true then none
        else some (.go [{ s with at' := s.at' + if n.setWidth 32 = 0 then off.toNat else 1 }])
      | _ => none
    -- tbz wt, #bit, #off, where the register's value is known
    | some (.tbz t off bit 0 0) =>
      match s.regs t.toNat with
      | .const n =>
        if t = 31 ∨ off.msb = true then none
        else some (.go [{ s with at' := s.at' + if (n.setWidth 32).extractLsb' bit.toNat 1 = 0 then off.toNat else 1 }])
      | _ => none
    | some (.ret 0 30 0 0 2 0) => s.back
    | _ => none
  | some (w, some r) =>
    if w = 0x14000000 ∧ r = ⟨4 * s.at', "R_AARCH64_JUMP26", r.sym, 0⟩ then s.to code size r.sym
    else if w = 0x94000000 ∧ r = ⟨4 * s.at', "R_AARCH64_CALL26", r.sym, 0⟩ then
      (s.set 30 (.link s.fn (s.at' + 1))).to code size r.sym
    else none
  | none => none

/-! ## Soundness -/

/-- Every function of `code`, and the wipe, linked in the image. -/
structure Loaded (im : Image) (code : List Fun) : Prop where
  funs : ∀ f ∈ code, Linked im f
  zero : LoadedCode im Rind.AArch64.Zero.prog (im.symbols zeroName)

/-- What a function that uses `room` bytes of stack needs of its caller: an
aligned stack pointer, and its `size`-byte value apart from that stack. -/
structure Ready (a : Machine) (size room : Nat) : Prop where
  aligned : 0 < room → a.sp.toNat % 16 = 0
  apart : ∀ x, (x - a.x 0).toNat < size → ¬ Below a.sp room x

theorem Ready.leaf {a : Machine} {size : Nat} : Ready a size 0 := ⟨nofun, fun _ _ => Nat.not_lt_zero _⟩

/-- What `x` is if `v` says what it holds, on a path from `a`. -/
def Val.Holds (im : Image) (code : List Fun) (a : Machine) : Val → BitVec 64 → Prop
  | .init r, x => x = a.x r
  | .const n, x => x = n
  | .byte off, x => x = (a.mem (a.x 0 + BitVec.ofNat 64 off)).setWidth 64
  | .field off, x => x = a.x 0 + BitVec.ofNat 64 off
  | .link f i, x => f ∈ code ∧ x = wordPc (im.symbols f.name) i
  | .junk, _ => True

variable {im : Image} {code : List Fun} {a b : Machine} {size room : Nat} {s : Sym}

theorem Val.Holds.offset {x : BitVec 64} {off : Nat} : ∀ {v : Val}, v.Holds im code a x → v.offset = some off →
    x = a.x 0 + BitVec.ofNat 64 off
  | .init r, h, e => by
    simp only [Val.offset] at e
    split at e <;> cases e
    next z => subst z; exact h.trans (BitVec.add_zero _).symm
  | .field _, h, e => by cases e; exact h

theorem Val.Holds.ret {x : BitVec 64} : ∀ {v : Val}, v.Holds im code a x → v.ret.Holds (a.x 0) x
  | .const n, h => by
    change (if n = 0 then Ret.null else Ret.any).Holds _ x
    split
    · next z => exact h.trans z
    · trivial
  | .field _, h => h
  | .init _, _ | .byte _, _ | .link .., _ | .junk, _ => trivial

/-- The `n`th quadword below the entry's stack pointer. -/
def slot (a : Machine) (n : Nat) : Addr := a.sp - BitVec.ofNat 64 (8 * n)

theorem slot_down (a : Machine) (n k : Nat) : slot a n + -BitVec.ofNat 64 (8 * k) = slot a (n + k) := by
  rw [slot, slot, ← BitVec.sub_eq_add_neg, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.mul_add]

theorem slot_up (a : Machine) {n k : Nat} (h : k ≤ n) : slot a n + BitVec.ofNat 64 (8 * k) = slot a (n - k) := by
  have := slot_down a (n - k) k
  rw [Nat.sub_add_cancel h] at this
  rw [← this, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]

theorem slot_below (fits : room < 2 ^ 64) {n : Nat} (lo : 1 ≤ n) (hi : 8 * n ≤ room) {x : Addr}
    (h : (x - slot a n).toNat < 8) : Below a.sp room x := by
  have := a.sp.isLt
  have := x.isLt
  simp only [Below, slot, BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
  omega

theorem slot_sep (fits : room < 2 ^ 64) {n k : Nat} (hn : 1 ≤ n ∧ 8 * n ≤ room) (hk : 1 ≤ k ∧ 8 * k ≤ room)
    (ne : n ≠ k) : Mem.Sep (slot a n) 8 (slot a k) 8 := by
  intro x h h'
  have := a.sp.isLt
  have := x.isLt
  simp only [slot, BitVec.toNat_sub, BitVec.toNat_ofNat] at h h'
  omega

/-- The machine `b` holds what `s` says, having run from `a`. -/
structure Rel (im : Image) (code : List Fun) (a : Machine) (size room : Nat) (s : Sym) (b : Machine) : Prop where
  x : ∀ r, (s.regs r).Holds im code a (b.x r)
  sp : b.sp = slot a s.depth
  depth : 8 * s.depth ≤ room
  z : ∀ r, 8 ≤ r → r < 16 → (b.z r).setWidth 64 = (a.z r).setWidth 64
  slots : ∀ n v, s.slots.lookup n = some v →
    (1 ≤ n ∧ 8 * n ≤ room) ∧ v.Holds im code a (Mem.read b.mem (slot a n) 8)
  mem : ∀ x, ¬ Below a.sp room x → b.mem x = run (fun _ _ => 0) (a.x 0) a.mem s.effects x
  bounded : ∀ e ∈ s.effects, selfBounded size e = true
  flags : ∀ off k, s.flags = some (off, k) →
    b.nzcv.extractLsb' 2 1 = BitVec.ofBool (a.mem (a.x 0 + BitVec.ofNat 64 off) == k)
  facts : ∀ f ∈ s.facts, f.on (a.mem (a.x 0 + BitVec.ofNat 64 f.off)) = true

/-- And it is at the point `s`. -/
structure Describes (im : Image) (code : List Fun) (a : Machine) (size room : Nat) (s : Sym) (b : Machine) : Prop
    extends Rel im code a size room s b where
  fn : s.fn ∈ code
  pc : b.pc = wordPc (im.symbols s.fn.name) s.at'

/-- A path's effects are all it did to memory but for its stack: it returned as
the path says, and what it found of the value holds. -/
structure Ends (a : Machine) (room : Nat) (e : End) (b : Machine) : Prop where
  returned : Returned a b
  mem : ∀ x, ¬ Below a.sp room x → b.mem x = run (fun _ _ => 0) (a.x 0) a.mem e.effects x
  facts : ∀ f ∈ e.facts, f.on (a.mem (a.x 0 + BitVec.ofNat 64 f.off)) = true
  ret : e.ret.Holds (a.x 0) (b.x 0)

/-- Writing a register. -/
theorem Rel.set (r : Rel im code a size room s b) (d : Nat) {v : Val} {n : BitVec 64} (h : v.Holds im code a n) (q : Nat) :
    ((s.set d v).regs q).Holds im code a ((b.writeX d n).x q) := by
  simp only [Machine.writeX, Sym.set]
  split
  · exact h
  · exact r.x q

/-- Storing a quadword below the entry's stack pointer. -/
theorem Rel.store (r : Rel im code a size room s b) (fits : room < 2 ^ 64) {n : Nat} (at' : 1 ≤ n ∧ 8 * n ≤ room)
    {v : Val} {x : BitVec 64} (h : v.Holds im code a x) :
    Rel im code a size room { s with slots := (n, v) :: s.slots } { b with mem := Mem.write b.mem (slot a n) 8 x } :=
  { r with
    slots := fun k u e => by
      simp only [List.lookup_cons] at e
      split at e
      · next same =>
        cases e
        obtain rfl := eq_of_beq same
        refine ⟨at', ?_⟩
        have back : Mem.read (Mem.write b.mem (slot a k) 8 x) (slot a k) 8 = x := Mem.readW_writeW_self64 ..
        rwa [back]
      · next ne =>
        obtain ⟨le, holds⟩ := r.slots k u e
        refine ⟨le, ?_⟩
        rw [Mem.read_write_sep (slot_sep fits le at' (ne_of_beq_false ne)) (by decide)]
        exact holds
    mem := fun x hx => (Mem.write_apply fun h => hx (slot_below fits at'.1 at'.2 h)).trans (r.mem x hx) }

/-- A byte of the value. -/
theorem Rel.load (r : Rel im code a size room s b) (ready : Ready a size room) {n off base : Nat} {v : Val}
    (h : s.load size n off = some (base, v)) : b.x n = a.x 0 + BitVec.ofNat 64 base ∧
      v.Holds im code a ((b.mem (b.x n + BitVec.ofNat 64 off)).setWidth 64) := by
  simp only [Sym.load, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_, ptr, zero, known, rfl, rfl⟩ := h
  have at' := (r.x n).offset ptr
  obtain ⟨lt, is⟩ := run_wiped r.bounded known (fun _ _ => 0) (a.x 0) a.mem
  refine ⟨at', ?_⟩
  rw [at', BitVec.add_assoc, ← BitVec.ofNat_add, r.mem _ (ready.apart _ ?_), is]
  · cases zero <;> rfl
  · rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) lt

/-- Returning from the wipe leaves what `Sym.wipe` says. -/
theorem Rel.wipe (r : Rel im code a size room s b) (ready : Ready a size room) (fits : room < 2 ^ 64) {t : Sym}
    (h : s.wipe size = some t) {z : Machine} (ret : Returned b z)
    (mem : z.mem = Rind.Zero.wipe b.mem (b.x 0) (b.x 1).toNat) : t.regs 30 = s.regs 30 ∧ Rel im code a size room t z := by
  unfold Sym.wipe at h
  split at h <;> try contradiction
  next off n ptr len =>
  split at h <;> cases h
  next le =>
  have ptr := (r.x 0).offset ptr
  have len : b.x 1 = n := by have := r.x 1; rwa [len] at this
  rw [ptr, len] at mem
  have old {x : Addr} (h : Below a.sp room x) : z.mem x = b.mem x := by
    rw [mem]
    exact ite_eq_right fun c => ready.apart x (in_value le c) h
  refine ⟨rfl, { r with x := fun q => ?_, sp := ret.sp.trans r.sp, z := ?_, slots := ?_, mem := ?_, bounded := ?_, flags := nofun }⟩
  · dsimp only
    split
    · next h => rw [ret.saved q h.1 h.2]; exact r.x q
    · trivial
  · exact fun q lo hi => (ret.savedV q lo hi).trans (r.z q lo hi)
  · intro k v e
    obtain ⟨le, holds⟩ := r.slots k v e
    refine ⟨le, ?_⟩
    rw [show Mem.read z.mem (slot a k) 8 = Mem.read b.mem (slot a k) 8 from
      Mem.read_congr fun i hi => old (slot_below fits le.1 le.2 (by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le ..) hi))]
    exact holds
  · intro x hx
    rw [mem, run_wipe]
    simp only [Rind.Zero.wipe]
    split
    · rfl
    · exact r.mem x hx
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact r.bounded e he
    · cases List.mem_singleton.mp he
      exact decide_eq_true le

theorem Rel.back (r : Rel im code a size room s b) (link : (s.regs 30).Holds im code a b.pc) {next : Next Sym}
    (h : s.back = some next) : next.Covers (Describes im code a size room) (Ends a room) b := by
  unfold Sym.back at h
  split at h
  · next f i at' =>
    cases h
    rw [at'] at link
    exact ⟨_, .head _, { r with fn := link.1, pc := link.2 }⟩
  · split at h <;> cases h
    next ok =>
    have keeps (q : Nat) (lo : 19 ≤ q) (hi : q ≤ 30) : s.regs q = .init q :=
      of_decide_eq_true (List.all_eq_true.mp ok.1 q (List.mem_range'_1.mpr ⟨lo, by omega⟩))
    refine ⟨⟨?_, ?_, fun q lo hi => ?_, r.z⟩, r.mem, r.facts, (r.x 0).ret⟩
    · rwa [keeps 30 (by decide) (by decide)] at link
    · rw [r.sp, ok.2]; exact BitVec.sub_zero _
    · have := r.x q
      rwa [keeps q lo hi] at this

/-- Entering a symbol. -/
theorem Rel.to (r : Rel im code a size room s b) (load : Loaded im code) (ready : Ready a size room)
    (fits : room < 2 ^ 64) {name : String} (pc : b.pc = im.symbols name) {next : Next Sym}
    (h : s.to code size name = some next) :
    Eventually (trans im) (next.Covers (Describes im code a size room) (Ends a room)) b := by
  unfold Sym.to at h
  split at h
  · next zero =>
    obtain ⟨t, wipe, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨pcs, z, run, ret, mem⟩ := zero_bytes (im := im) (a := b) (by rw [pc, zero]; exact load.zero)
    obtain ⟨link, r'⟩ := r.wipe ready fits wipe ret mem
    refine eventually run (r'.back ?_ h)
    rw [link, ret.pc]
    exact r.x 30
  · obtain ⟨f, found, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    have name' : f.name = name := by simpa using List.find?_some found
    exact .done _ ⟨_, .head _, { r with fn := List.mem_of_find?_eq_some found, pc := by rw [pc, ← name']; rfl }⟩

/-- One word that goes on to the next. -/
private theorem next {w : BitVec 32} {t : Sym} {c : Machine} (fetch : im.fetch b.pc = some w)
    (run : ArmPilot.step execute w b = some c) (d : Describes im code a size room t c) :
    Eventually (trans im) ((Next.go [t]).Covers (Describes im code a size room) (Ends a room)) b :=
  .step _ (· = c) ⟨w, c, fetch, run, rfl⟩ fun _ e => .done _ ⟨t, .head _, e ▸ d⟩

private theorem back7 : ∀ off : BitVec 7, off.msb = true → off.signExtend 64 <<< 3 = -BitVec.ofNat 64 (8 * (128 - off.toNat)) := by
  decide +kernel

private theorem up7 : ∀ off : BitVec 7, off.msb = false → off.signExtend 64 <<< 3 = BitVec.ofNat 64 (8 * off.toNat) := by
  decide +kernel

private theorem up12 (imm : BitVec 12) : imm.setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * imm.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := imm.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem offsets {n : Nat} (p : Addr) (off : Nat) (imm : BitVec n) :
    p + BitVec.ofNat 64 off + imm.setWidth 64 = p + BitVec.ofNat 64 (off + imm.toNat) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat]

/-- A branch forward by `off` words. -/
private theorem forward {n : Nat} (off : BitVec n) (pos : off.msb = false) (p : Addr) (i : Nat) :
    wordPc p i + (off ++ 0#2).signExtend 64 = wordPc p (i + off.toNat) := by
  have pos : (off ++ 0#2).msb = false := by simp [BitVec.msb_append, pos]
  have field : (off ++ 0#2).setWidth 64 = BitVec.ofNat 64 (4 * off.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false pos, field]
  generalize off.toNat = k
  induction k with
  | zero => exact BitVec.add_zero _
  | succ k ih =>
    change _ = wordPc p (i + k) + 4
    rw [← ih, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem sound (load : Loaded im code) (ready : Ready a size room) (fits : room < 2 ^ 64) :
    Sound (trans im) (step code size room) (Describes im code a size room) (Ends a room) := by
  intro s b nx d e
  have link := load.funs _ d.fn
  have r := d.toRel
  have deep (even : s.depth % 2 ≠ 1) (some : 1 ≤ s.depth ∨ 0 < room) : b.sp.toNat % 16 = 0 := by
    have := ready.aligned (by have := r.depth; omega)
    have := a.sp.isLt
    rw [r.sp, slot, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have pc4 : b.pc + 4 = wordPc (im.symbols s.fn.name) (s.at' + 1) := by rw [d.pc]; rfl
  unfold step at e
  dsimp only at e
  split at e <;> try contradiction
  · next w here =>
    have fetch : im.fetch b.pc = some (.ofNat 32 w) := by rw [d.pc]; exact link.plain _ _ here
    split at e <;> try contradiction
    · -- movz
      next dd imm dec =>
      split at e <;> cases e
      next nz => exact next fetch (step_movz dec nz b) { r with fn := d.fn, pc := pc4, x := r.set _ rfl }
    · -- mov
      next dd m dec =>
      split at e <;> cases e
      next ok =>
      rw [not_or] at ok
      exact next fetch (step_mov dec ok.1 ok.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ (r.x _) }
    · -- add
      next dd n imm dec =>
      split at e <;> cases e
      next nz =>
      refine next fetch (step_add dec nz b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      split
      · next off ptr =>
        split at ptr <;> try contradiction
        next ne =>
        rw [ite_eq_right ne, (r.x _).offset ptr]
        exact offsets _ _ _
      · trivial
    · -- add, of registers
      next dd n m dec =>
      split at e <;> try contradiction
      next off k ptr held =>
      split at e <;> cases e
      next ok =>
      simp only [not_or] at ok
      have is := r.x m.toNat
      rw [held] at is
      refine next fetch (step_addReg dec ok.1 ok.2.1 ok.2.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      rw [(r.x _).offset ptr, show b.x m.toNat = k from is]
      refine Eq.trans ?_ (offsets _ _ k)
      rw [BitVec.setWidth_eq]
    · -- stp
      next t u off dec =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Bool.not_eq_false, Nat.not_lt] at ok
      obtain ⟨nt, nu, neg, two, even, deep'⟩ := ok
      have al := deep even (.inr (by omega))
      have at' : b.sp + off.signExtend 64 <<< 3 = slot a (s.depth + (128 - off.toNat)) := by
        rw [back7 _ neg, r.sp, slot_down]
      have up : slot a (s.depth + (128 - off.toNat)) + 8 = slot a (s.depth + (128 - off.toNat) - 1) :=
        slot_up a (k := 1) (by omega)
      have store := (r.store fits (n := s.depth + (128 - off.toNat)) ⟨by omega, deep'⟩ (r.x t.toNat)).store fits
        (n := s.depth + (128 - off.toNat) - 1) ⟨by omega, by omega⟩ (r.x u.toNat)
      refine next fetch (step_stp dec nt nu al at') ?_
      rw [up]
      exact { store with fn := d.fn, pc := pc4, sp := rfl, depth := deep' }
    · -- ldp
      next t u off dec =>
      split at e <;> try contradiction
      next v v' hv hv' =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Bool.not_eq_true, Nat.not_lt] at ok
      obtain ⟨nt, nu, ne, pos, even, two, le⟩ := ok
      have up : b.sp + 8 = slot a (s.depth - 1) := by rw [r.sp]; exact slot_up a (k := 1) (by omega)
      refine next fetch (step_ldp dec nt nu ne (deep even (.inl (by omega)))) ?_
      have x := Rel.set (s := s.set t.toNat v) (b := b.writeX t.toNat (Mem.read b.mem b.sp 8))
        { r with x := r.set _ (by rw [r.sp]; exact (r.slots _ _ hv).2) } u.toNat (n := Mem.read b.mem (b.sp + 8) 8) (v := v')
        (by rw [up]; exact (r.slots _ _ hv').2)
      exact { r with
        fn := d.fn, pc := pc4, x
        sp := by change b.sp + _ = _; rw [up7 _ pos, r.sp, slot_up a le]
        depth := by have := r.depth; dsimp only; omega }
    · -- str
      next t imm dec =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Nat.not_le] at ok
      have at' : b.sp + imm.setWidth 64 <<< 3 = slot a (s.depth - imm.toNat) := by
        rw [up12, r.sp, slot_up a (by omega)]
      have dep := r.depth
      have store := r.store fits (n := s.depth - imm.toNat) ⟨by omega, by omega⟩ (r.x t.toNat)
      exact next fetch (step_str dec ok.1 (deep ok.2.1 (.inl (by omega))) at') { store with fn := d.fn, pc := pc4 }
    · -- ldr
      next t imm dec =>
      split at e <;> try contradiction
      next v hv =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Nat.not_le] at ok
      have at' : b.sp + imm.setWidth 64 <<< 3 = slot a (s.depth - imm.toNat) := by
        rw [up12, r.sp, slot_up a (by omega)]
      exact next fetch (step_ldr dec ok.1 (deep ok.2.1 (.inl (by omega))) at')
        { r with fn := d.fn, pc := pc4, x := r.set _ (r.slots _ _ hv).2 }
    · -- ldrb, then add
      next t n imm dec =>
      split at e <;> try contradiction
      next off v held =>
      split at e <;> cases e
      next ok =>
      simp only [not_or, Bool.not_eq_true] at ok
      obtain ⟨nt, nn, ne, pos⟩ := ok
      obtain ⟨ptr, byte⟩ := r.load ready held
      refine next fetch (step_ldrb dec nt nn ne b) ?_
      have x := Rel.set (s := s.set t.toNat v) (b := b.writeX t.toNat ((b.mem (b.x n.toNat)).setWidth 64))
        { r with x := r.set _ (by rwa [show b.x n.toNat + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at byte) }
        n.toNat (n := b.x n.toNat + imm.signExtend 64) (v := .field (off + imm.toNat)) (by
          rw [ptr, BitVec.signExtend_eq_setWidth_of_msb_false pos]
          exact offsets _ _ _)
      exact { r with fn := d.fn, pc := pc4, x }
    · -- ldrb
      next t n imm dec =>
      split at e <;> try contradiction
      next off v held =>
      split at e <;> cases e
      next ok =>
      rw [not_or] at ok
      obtain ⟨_, byte⟩ := r.load ready held
      refine next fetch (step_ldrbOff dec ok.1 ok.2 b) { r with fn := d.fn, pc := pc4, x := r.set _ ?_ }
      rwa [show BitVec.ofNat 64 imm.toNat = imm.setWidth 64 from BitVec.eq_of_toNat_eq (by simp)] at byte
    · -- cmp
      next n imm dec =>
      split at e <;> try contradiction
      next off held =>
      split at e <;> cases e
      next ok =>
      rw [not_or, Nat.not_le] at ok
      obtain ⟨f, z, go⟩ := step_cmp dec ok.1 b
      refine next fetch go { r with fn := d.fn, pc := pc4, flags := ?_ }
      rintro _ _ ⟨⟩
      have is := r.x n.toNat
      rw [held] at is
      rw [z, show b.x n.toNat = _ from is]
      exact congrArg BitVec.ofBool (byte_eq _ _ ok.2)
    · -- csel
      next dd n dec =>
      split at e <;> try contradiction
      next off k flags =>
      split at e <;> cases e
      next ok =>
      rw [not_or] at ok
      refine .step _ _ ⟨_, _, fetch, step_csel dec ok.1 ok.2 b, rfl⟩ ?_
      rintro _ rfl
      rw [r.flags _ _ flags]
      have fact (z : Bool) (h : (a.mem (a.x 0 + BitVec.ofNat 64 off) == k) = z) :
          ∀ f ∈ (⟨off, k, z⟩ : Fact) :: s.facts, f.on (a.mem (a.x 0 + BitVec.ofNat 64 f.off)) = true := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · simp [Fact.on, h]
        · exact r.facts f hf
      cases z : a.mem (a.x 0 + BitVec.ofNat 64 off) == k
      · exact .done _ ⟨_, .tail _ (.head _), { r with fn := d.fn, pc := pc4, x := r.set _ rfl, facts := fact _ z }⟩
      · exact .done _ ⟨_, .head _, { r with fn := d.fn, pc := pc4, x := r.set _ (r.x _), facts := fact _ z }⟩
    · -- cbz
      next t off dec =>
      split at e <;> try contradiction
      next n held =>
      split at e <;> cases e
      next ok =>
      rw [not_or, Bool.not_eq_true] at ok
      have is := r.x t.toNat
      rw [held] at is
      refine next fetch (step_cbz dec ok.1 b) { r with fn := d.fn, pc := ?_ }
      dsimp only
      rw [show b.x t.toNat = n from is, d.pc]
      split
      · exact forward _ ok.2 _ _
      · rfl
    · -- tbz
      next t off bit dec =>
      split at e <;> try contradiction
      next n held =>
      split at e <;> cases e
      next ok =>
      rw [not_or, Bool.not_eq_true] at ok
      have is := r.x t.toNat
      rw [held] at is
      refine next fetch (step_tbz dec ok.1 b) { r with fn := d.fn, pc := ?_ }
      dsimp only
      rw [show b.x t.toNat = n from is, d.pc]
      split
      · exact forward _ ok.2 _ _
      · rfl
    · -- ret
      next dec =>
      refine .step _ _ ⟨_, _, fetch, step_ret dec b, rfl⟩ ?_
      rintro _ rfl
      exact .done _ (Rel.back (b := { b with pc := b.x 30 }) { r with } (r.x 30) e)
  · next w rel here =>
    split at e
    · next h =>
      obtain ⟨rfl, eq⟩ := h
      obtain ⟨off, fetch, dest⟩ := link.jump _ _ (eq ▸ here)
      refine .step _ _ ⟨_, _, by rw [d.pc]; exact fetch, step_b off b, rfl⟩ ?_
      rintro _ rfl
      exact Rel.to (b := { b with pc := b.pc + (off ++ 0#2).signExtend 64 }) { r with } load ready fits
        (by rw [← dest, ← d.pc]) e
    split at e <;> try contradiction
    next h =>
    obtain ⟨rfl, eq⟩ := h
    obtain ⟨off, fetch, dest⟩ := link.call _ _ (eq ▸ here)
    refine .step _ _ ⟨_, _, by rw [d.pc]; exact fetch, step_bl off b, rfl⟩ ?_
    rintro _ rfl
    exact Rel.to (b := { b.writeX 30 (b.pc + 4) with pc := b.pc + (off ++ 0#2).signExtend 64 })
      { r with x := r.set 30 (v := .link s.fn (s.at' + 1)) ⟨d.fn, pc4⟩ } load ready fits (by rw [← dest, ← d.pc]) e

/-- A function's entry is where its first path starts. -/
theorem Describes.start {f : Fun} (hf : f ∈ code) (pc : a.pc = im.symbols f.name) :
    Describes im code a size room { fn := f } a where
  fn := hf
  pc := pc
  x _ := rfl
  sp := (BitVec.sub_zero _).symm
  depth := Nat.zero_le _
  z _ _ _ := rfl
  slots := nofun
  mem _ _ := rfl
  bounded := nofun
  flags := nofun
  facts := nofun

/-- From its entry in a loaded image, a function whose paths are its
certificate's returns to its caller with its whole value wiped, all other
memory but its stack unchanged, and the registers its caller expects. -/
theorem wipes (load : Loaded im code) {f : Fun} (hf : f ∈ code) {fuel : Nat} {g : Glue} (cert : g.ok)
    (whole : g.wipes = .whole) (found : paths (step code g.size room) fuel { fn := f } = some g.paths)
    (fits : room < 2 ^ 64) (ready : Ready a g.size room) (pc : a.pc = im.symbols f.name) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧
      ∀ x, ¬ Below a.sp room x → z.mem x = Rind.Zero.wipe a.mem (a.x 0) g.size x := by
  obtain ⟨pcs, z, path, e, mem, ends⟩ := runs ((sound load ready fits).wipes found (.start hf pc))
  refine ⟨pcs, z, path, ends.returned, fun x hx => (ends.mem x hx).trans ?_⟩
  rw [correct g cert (by rw [whole]; decide) _ mem, Glue.span, whole]

/-- From its entry in a loaded image, an accessor whose paths find the variant
`v` returns to its caller with the address of `v`'s payload if the value is of
that variant, or null if not, and all memory unchanged. -/
theorem finds_at (load : Loaded im code) {f : Fun} (hf : f ∈ code) {fuel : Nat} {e : Enum} {v : Variant}
    (found : (explore (step code e.size 0) fuel { fn := f }).any (v.found e) = true) (pc : a.pc = im.symbols f.name) :
    ∃ pcs z, im.Runs a pcs z ∧ Returned a z ∧ z.mem = a.mem ∧ z.x 0 = v.payload e a.mem (a.x 0) := by
  obtain ⟨pcs, z, path, all, ok, d, mem, ends⟩ := runs ((sound load .leaf (by decide)).finds found (.start hf pc))
  obtain ⟨none, is⟩ := Variant.found_payload ok mem ends.facts ends.ret
  refine ⟨pcs, z, path, ends.returned, funext fun x => (ends.mem x (Nat.not_lt_zero _)).trans ?_, is⟩
  rw [none]
  rfl

end Rind.Drop.AArch64
