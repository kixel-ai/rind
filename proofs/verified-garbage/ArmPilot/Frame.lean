module
public import ArmPilot.Scalar
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG VG.AArch64

/-- An environment step between instructions, after SP moves up. A byte
can keep its old value or be replaced. This is not a CPU data access. -/
def interfere (b : Machine) (base : Addr) (bytes : Nat) (replacement : Nat → Option Byte) : Machine :=
  { b with mem := fun p =>
      let i := (p - base).toNat
      if i < bytes then (replacement i).getD (b.mem p) else b.mem p }

/-- Each doubleword uses one eight-byte mask and one replacement value. -/
def released (u : Nat → BitVec 64) (i : Nat) : Option Byte :=
  if (u (2 * (i / 8))).extractLsb' (8 * (i % 8)) 8 = 0 then none
  else some ((u (2 * (i / 8) + 1)).extractLsb' (8 * (i % 8)) 8)

theorem release_mem (b : Machine) (base : Addr) (bytes : Nat) (u : Nat → BitVec 64) :
    (interfere b base bytes (released u)).mem = lose b.mem base bytes u := by
  funext p
  simp only [interfere, released, lose]
  split <;> first | rfl | split <;> rfl

/-- A subsequent push overwrites only the low doubleword. In the upper
half even a byte that keeps its value still depends on the previous frame. -/
theorem reuse (b : Machine) (base p : Addr) (u : Nat → BitVec 64) (v : BitVec 64)
    (hi : 8 ≤ (p - base).toNat ∧ (p - base).toNat < 16) :
    (lose b.mem base 16 u).write base 8 v p =
      (released u (p - base).toNat).getD (b.mem p) := by
  rw [← release_mem]
  simp only [Mem.write, interfere, ite_eq_left hi.2, ite_eq_right (Nat.not_lt.mpr hi.1)]

private theorem push_word (r : Reg) : Decodes (.push r) (.strPre (reg r) 31 496 0 3) := by
  have := reg_lt r
  simp only [Decodes, Instr.encode, Enc.r31, Option.some.injEq, List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide

private theorem pop_word (r : Reg) : Decodes (.pop r) (.ldrPost (reg r) 31 16 1 3) := by
  have := reg_lt r
  simp only [Decodes, Instr.encode, Enc.r31, Option.some.injEq, List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide

private theorem alloc_word (n : Nat) (h : n < 4096) :
    Decodes (.alloc n) (.subImm 31 31 (.ofNat 12 n) 0 0 1 1) := by
  simp only [Decodes, Instr.encode, Enc.addSubImm, Enc.sf, Enc.r31, ite_eq_left h,
    Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, widen (k := 12) h]
    simp [dispatch, ite_eq_iff]
    bv_decide

private theorem free_word (n : Nat) (h : n < 4096) :
    Decodes (.free n) (.add 31 31 (.ofNat 12 n) 0 0 0 1) := by
  simp only [Decodes, Instr.encode, Enc.addSubImm, Enc.sf, Enc.r31, ite_eq_left h,
    Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, widen (k := 12) h]
    simp [dispatch, ite_eq_iff]
    bv_decide

theorem sp_ok {a : Machine} (h : a.sp.toNat % 16 = 0) :
    (CheckSPAlignment ()).run a = some ((), a) := by simp [CheckSPAlignment, StateT.run, h]

private theorem store_pre (a : Machine) (r : Reg) (off : BitVec 9) (h : a.sp.toNat % 16 = 0) :
    execute (.strPre (reg r) 31 off 0 3) a = some { a with
      sp := a.sp + sign_extend off 64, mem := Mem.write a.mem (a.sp + sign_extend off 64) 8 (a.x r.index),
      trace := a.trace ++ [a.sp + sign_extend off 64] } := by
  simp only [execute, run, decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, normal,
    show (31 : BitVec 5).toNat = 31 by decide, bne_self_eq_false, Bool.and_false]
  simp [StateT.run_bind, sp_ok h]
  rfl

theorem load_post (a : Machine) (d : BitVec 5) (hd : (d.toNat == 31) = false)
    (h : a.sp.toNat % 16 = 0) :
    execute (.ldrPost d 31 16 1 3) a = some
      { a.writeX d.toNat (Mem.read a.mem a.sp 8) with sp := a.sp + 16, trace := a.trace ++ [a.sp] } := by
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, X_set, hd,
    show (31 : BitVec 5).toNat = 31 by decide, bne_self_eq_false, Bool.and_false]
  simp [StateT.run_bind, sp_ok h, sign_extend]
  rfl

/-- Only the model carries the permission stack. Keep its shape and the
remaining unknowns explicit so that push and pop can be composed. -/
def Enters (i : Instr) (bytes : Nat) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧
    ∀ s a t, Related s a → a.sp.toNat % 16 = 0 → push i s = some t →
      ∃ b, step execute w a = some b ∧ After t a b (addrs i s) ∧
        b.sp.toNat % 16 = 0 ∧ t.wr = ⟨t.sp, bytes⟩ :: s.wr ∧ t.rd = s.rd ∧ t.unknowns = s.unknowns

def Leaves (i : Instr) (bytes : Nat) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧
    ∀ saved s a t, Related s a → a.sp.toNat % 16 = 0 → pop i saved s = some t →
      ∃ b, step execute w a = some b ∧ b.mem = a.mem ∧
        After t a (interfere b a.sp bytes (released s.unknowns)) (addrs i s) ∧
        b.sp.toNat % 16 = 0 ∧ t.wr = s.wr.tail ∧ t.rd = s.rd ∧ t.unknowns = fun k => s.unknowns (k + bytes / 4)

theorem push_refines (r : Reg) : Enters (.push r) 16 := by
  obtain ⟨w, enc, dec⟩ := push_word r
  refine ⟨w, enc, ?_⟩
  intro s a t h aligned ok
  simp only [push, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨valid, rfl⟩ := ok
  rw [h.sp] at aligned
  have sp : (s.sp - 16).toNat % 16 = 0 := by
    simp only [BitVec.toNat_sub, show (16 : BitVec 64).toNat = 16 by decide]
    omega
  have run := store_pre a r 496 (by rw [h.sp, aligned])
  rw [show sign_extend (496 : BitVec 9) 64 = -16 by decide, ← BitVec.sub_eq_add_neg,
    h.sp, h.mem, h.gpr] at run
  exact ⟨_, stepped dec rfl run,
    ⟨⟨h.gpr, rfl, h.nzcv, h.dit, h.low, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩, sp, rfl, rfl, rfl⟩

theorem pop_refines (r : Reg) : Leaves (.pop r) 16 := by
  obtain ⟨w, enc, dec⟩ := pop_word r
  refine ⟨w, enc, ?_⟩
  intro saved s a t h aligned ok
  simp only [pop, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨valid, rfl⟩ := ok
  rw [h.sp] at aligned
  have sp : (s.sp + 16).toNat % 16 = 0 := by
    simp only [BitVec.toNat_add, show (16 : BitVec 64).toNat = 16 by decide]
    omega
  have run := load_post a (reg r) (by rw [reg_nat, normal]) (by rw [h.sp, aligned])
  rw [reg_nat, h.sp, h.mem] at run
  have hv := h.write .x r (s.mem.read s.sp 8)
  have loaded : (s.mem.read s.sp 8).setWidth 64 = s.mem.read s.sp 8 := BitVec.setWidth_eq ..
  rw [loaded] at hv
  refine ⟨_, stepped dec rfl run, rfl,
    ⟨⟨hv.gpr, rfl, hv.nzcv, hv.dit, hv.low, ?_⟩, ⟨hv.x18, rfl, rfl, rfl⟩, hv.x29⟩, sp, rfl, rfl, rfl⟩
  rw [release_mem, h.sp]
  exact congrArg (fun m => lose m s.sp 16 s.unknowns) h.mem

theorem subtract_sp (a : Machine) (n : Nat) (hn : n < 4096) : execute (.subImm 31 31 (.ofNat 12 n) 0 0 1 1) a =
    some { a with sp := a.sp - BitVec.ofNat 64 n } := by
  change some { a with sp := (AddWithCarry (a.sp.setWidth 64)
    (~~~(extend (BitVec.ofNat 12 n) 64)) 1).1.setWidth 64 } = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, minus,
    show extend (BitVec.ofNat 12 n) 64 = BitVec.ofNat 64 n from
      BitVec.setWidth_ofNat_of_le_of_lt (by decide) hn]

theorem add_sp (a : Machine) (n : Nat) (hn : n < 4096) : execute (.add 31 31 (.ofNat 12 n) 0 0 0 1) a =
    some { a with sp := a.sp + BitVec.ofNat 64 n } := by
  change some { a with sp := (AddWithCarry (a.sp.setWidth 64)
    (extend (BitVec.ofNat 12 n) 64) 0).1.setWidth 64 } = _
  rw [plus, BitVec.setWidth_eq, BitVec.setWidth_eq,
    show extend (BitVec.ofNat 12 n) 64 = BitVec.ofNat 64 n from
      BitVec.setWidth_ofNat_of_le_of_lt (by decide) hn]

theorem alloc_refines (n : Nat) (hn : n < 4096) : Enters (.alloc n) n := by
  obtain ⟨w, enc, dec⟩ := alloc_word n hn
  refine ⟨w, enc, ?_⟩
  intro s a t h aligned ok
  simp only [push, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨valid, rfl⟩ := ok
  rw [h.sp] at aligned
  have sp : (s.sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have run := subtract_sp a n hn
  rw [h.sp] at run
  exact ⟨_, stepped dec rfl run,
    ⟨⟨h.gpr, rfl, h.nzcv, h.dit, h.low, h.mem⟩, ⟨rfl, rfl, rfl, by simp [addrs]⟩, rfl⟩, sp, rfl, rfl, rfl⟩

theorem free_refines (n : Nat) (hn : n < 4096) : Leaves (.free n) n := by
  obtain ⟨w, enc, dec⟩ := free_word n hn
  refine ⟨w, enc, ?_⟩
  intro saved s a t h aligned ok
  simp only [pop, Option.ite_none_right_eq_some, Option.some.injEq] at ok
  obtain ⟨valid, rfl⟩ := ok
  rw [h.sp] at aligned
  have sp : (s.sp + BitVec.ofNat 64 n).toNat % 16 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have run := add_sp a n hn
  rw [h.sp] at run
  refine ⟨_, stepped dec rfl run, rfl,
    ⟨⟨h.gpr, rfl, h.nzcv, h.dit, h.low, ?_⟩, ⟨rfl, rfl, rfl, by simp [addrs, interfere]⟩, rfl⟩, sp, rfl, rfl, rfl⟩
  rw [release_mem, h.sp]
  exact congrArg (fun m => lose m s.sp n s.unknowns) h.mem

theorem ldrSp_refines (r : Reg) (off : Nat) (hl : off % 8 = 0 ∧ off / 8 < 4096) :
    Refines execute (.ldrSp r off) := by
  apply (sp_words r off hl).1.refines rfl
  intro s a t h ready ok
  have align : a.sp.toNat % 16 = 0 := ready
  simp only [exec, Option.ite_none_right_eq_some, State.load, Option.map_eq_some_iff,
    Option.some.injEq] at ok
  obtain ⟨_, _, ⟨_, rfl⟩, rfl⟩ := ok
  let p := s.sp + BitVec.ofNat 64 off
  have hv := h.write .x r ((s.mem.read p 8).setWidth 64)
  refine ⟨{ a.writeX r.index (((s.mem.read p 8).setWidth 64).setWidth 64) with
            trace := a.trace ++ [p] }, ?_,
    ⟨⟨hv.gpr, hv.sp, hv.nzcv, hv.dit, hv.low, hv.mem⟩, ⟨hv.x18, hv.vl, hv.pc, rfl⟩, hv.x29⟩⟩
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_set, normal]
  have displacement : extend (BitVec.ofNat 12 (off / 8)) 64 <<< 3 = BitVec.ofNat 64 off :=
    offset .x off hl
  simp [StateT.run_bind, sp_ok align]
  simp only [StateT.run, SP_read, Option.bind_some, Function.comp_apply, h.sp, displacement, Mem_read, Machine.writeX, h.mem]
  rfl

theorem strSp_refines (r : Reg) (off : Nat) (hl : off % 8 = 0 ∧ off / 8 < 4096) :
    Refines execute (.strSp r off) := by
  apply (sp_words r off hl).2.refines rfl
  intro s a t h ready ok
  have align : a.sp.toNat % 16 = 0 := ready
  simp only [exec, Option.ite_none_right_eq_some, State.store, Option.some.injEq] at ok
  obtain ⟨_, _, rfl⟩ := ok
  let p := s.sp + BitVec.ofNat 64 off
  let v := (s.read .x r).setWidth 64
  refine ⟨{ a with mem := s.mem.write p 8 v, trace := a.trace ++ [p] }, ?_,
    ⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_read, normal]
  have displacement : extend (BitVec.ofNat 12 (off / 8)) 64 <<< 3 = BitVec.ofNat 64 off :=
    offset .x off hl
  simp [StateT.run_bind, sp_ok align]
  simp only [StateT.run, SP_read, Option.bind_some, Function.comp_apply, h.sp, displacement,
    Mem_set, h.mem, h.gpr, v, State.read, Size.bits, BitVec.setWidth_eq]
  rfl

end ArmPilot
