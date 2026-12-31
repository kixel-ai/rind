module
public import Rind.Aarch64.Sha1NohwSteps
public import ArmPilot.Frame
public import ArmPilot.Scalar
@[expose] public section

/-!
ArmPilot effects of the scalar SHA-1 routine's transfers, frame and counter
instructions. Each immediate stays symbolic here; the callers fix the
encoded displacement once (`bv_decide`), as `ArmPilot.Pair` does.
-/

namespace rind.aarch64.sha1Nohw
open ArmPilot VG

theorem line_cons {f : Fields} {fs : List Fields} {s u : Machine} (e : execute f s = some u)
    (br : f.branch = false) (pc : u.pc = s.pc) :
    line (f :: fs) s = line fs { u with pc := s.pc + 4 } := by
  simp [line, e, br, pc]

/-- Base x0, as the state loads and stores use. -/
def wordAt (s : Machine) (imm : BitVec 7) : Addr := s.x 0 + (sign_extend imm 64 <<< 2)

theorem mem_set (a : Addr) (n : Nat) (v : BitVec (8*n)) :
    Mem_set a n v = fun s => some ((), { s with trace := s.trace ++ [a], mem := Mem.write s.mem a n v }) := rfl

theorem ne31 (t : R) : t.val ≠ 31 := by omega

macro "transfer" : tactic => `(tactic| (
  simp [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_pair_general_post_idx, X_read, X_set, Mem_read, mem_set, StateT.run, bind,
    StateT.bind, pure, StateT.pure, regVal, regOk, ne31, wordAt, put, w]))

theorem run_ldpW (s : Machine) (t t2 : R) (imm : BitVec 7) (ne : t ≠ t2) :
    execute (.ldp (reg t) 0 (reg t2) imm 1 0) s = some { put (put s t (Mem.read s.mem (wordAt s imm) 4)) t2
      (Mem.read s.mem (wordAt s imm + 4) 4) with trace := s.trace ++ [wordAt s imm, wordAt s imm + 4] } := by
  have ne' : t.val ≠ t2.val := fun h => ne (Fin.ext h)
  simp [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    execute_aarch64_instrs_memory_pair_general_post_idx, X_read, X_set, Mem_read, StateT.run, bind,
    StateT.bind, pure, StateT.pure, regVal, regOk, ne', wordAt, put]
  rfl

theorem run_stpW (s : Machine) (t t2 : R) (imm : BitVec 7) :
    execute (.stp (reg t) 0 (reg t2) imm 0 0) s = some { s with
      mem := Mem.write (Mem.write s.mem (wordAt s imm) 4 (w s t)) (wordAt s imm + 4) 4 (w s t2),
      trace := s.trace ++ [wordAt s imm, wordAt s imm + 4] } := by
  transfer

theorem run_ldrW (s : Machine) (t : R) (imm : BitVec 12) :
    execute (.ldr (reg t) 0 imm 1 2) s = some { put s t (Mem.read s.mem (s.x 0 + (extend imm 64 <<< 2)) 4) with
      trace := s.trace ++ [s.x 0 + (extend imm 64 <<< 2)] } := by
  transfer
  rfl

theorem run_strW (s : Machine) (t : R) (imm : BitVec 12) :
    execute (.str (reg t) 0 imm 0 2) s = some { s with
      mem := Mem.write s.mem (s.x 0 + (extend imm 64 <<< 2)) 4 (w s t),
      trace := s.trace ++ [s.x 0 + (extend imm 64 <<< 2)] } := by
  transfer

/-- Base SP, as the frame transfers use. -/
def frameAt (s : Machine) (imm : BitVec 7) : Addr := s.sp + (sign_extend imm 64 <<< 3)

macro "frame" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp [execute, run, decode_ldp_gen_aarch64_instrs_memory_pair_general_offset,
    decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx,
    decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx,
    execute_aarch64_instrs_memory_pair_general_post_idx, X_read, X_set, Mem_read, mem_set, StateT.run, bind,
    StateT.bind, pure, StateT.pure, regVal, regOk, ne31, frameAt, CheckSPAlignment, SP_read, SP_set, $xs,*]))

theorem run_stpPre (s : Machine) (al : s.sp.toNat % 16 = 0) (imm : BitVec 7) :
    execute (.stpPre 29 31 30 imm 0 2) s = some { s with
      sp := frameAt s imm,
      mem := Mem.write (Mem.write s.mem (frameAt s imm) 8 (s.x 29)) (frameAt s imm + 8) 8 (s.x 30),
      trace := s.trace ++ [frameAt s imm, frameAt s imm + 8] } := by
  frame [al]

theorem run_stpX (s : Machine) (al : s.sp.toNat % 16 = 0) (t t2 : R) (imm : BitVec 7) :
    execute (.stp (reg t) 31 (reg t2) imm 0 2) s = some { s with
      mem := Mem.write (Mem.write s.mem (frameAt s imm) 8 (s.x t)) (frameAt s imm + 8) 8 (s.x t2),
      trace := s.trace ++ [frameAt s imm, frameAt s imm + 8] } := by
  frame [al]

theorem run_ldpX (s : Machine) (al : s.sp.toNat % 16 = 0) (t t2 : R) (imm : BitVec 7) (ne : t ≠ t2) :
    execute (.ldp (reg t) 31 (reg t2) imm 1 2) s = some { (s.writeX t (Mem.read s.mem (frameAt s imm) 8)).writeX
      t2 (Mem.read s.mem (frameAt s imm + 8) 8) with trace := s.trace ++ [frameAt s imm, frameAt s imm + 8] } := by
  have ne' : t.val ≠ t2.val := fun h => ne (Fin.ext h)
  frame [al, ne']
  rfl

theorem run_ldrPostX (s : Machine) (t n : R) (imm : BitVec 9) (ne : t ≠ n) :
    execute (.ldrPost (reg t) (reg n) imm 1 3) s = some { (s.writeX t (Mem.read s.mem (s.x n) 8)).writeX n
      (s.x n + sign_extend imm 64) with trace := s.trace ++ [s.x n] } := by
  have ne' : n.val ≠ t.val := fun h => ne (Fin.ext h).symm
  frame [ne']
  rfl

theorem run_ldrPostSp (s : Machine) (al : s.sp.toNat % 16 = 0) (imm : BitVec 9) :
    execute (.ldrPost 29 31 imm 1 3) s = some { s.writeX 29 (Mem.read s.mem s.sp 8) with
      sp := s.sp + sign_extend imm 64, trace := s.trace ++ [s.sp] } := by
  frame [al]
  and_intros <;> rfl

theorem run_movFp (s : Machine) : execute (.add 29 31 0 0 0 0 1) s = some (s.writeX 29 s.sp) := by
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_set]
  change some (s.writeX 29 ((AddWithCarry s.sp (extend (0#12) 64) 0).1.setWidth 64)) = _
  rw [plus]
  simp [extend]

theorem run_dec (s : Machine) : execute (.subImm 2 2 1 0 0 1 1) s = some (s.writeX 2 (s.x 2 - 1)) := by
  simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, X_read, X_set]
  change some (s.writeX 2 ((AddWithCarry ((s.x 2).setWidth 64) (~~~(extend (1#12) 64)) 1).1.setWidth 64)) = _
  rw [minus]
  simp [extend]

theorem run_movz (s : Machine) (v : BitVec 16) :
    execute (.movz 28 v 0 2 0) s = some (put s 28 (v.setWidth 32)) := by
  change some (put s 28 ((0#32 &&& ~~~(0xffff#32 <<< 0)) ||| (v.setWidth 32 <<< 0))) = _
  congr 2
  bv_decide

theorem run_movk (s : Machine) (v : BitVec 16) :
    execute (.movk 28 v 1 3 0) s =
      some (put s 28 ((w s 28 &&& ~~~(0xffff#32 <<< 16)) ||| (v.setWidth 32 <<< 16))) := rfl

end rind.aarch64.sha1Nohw
