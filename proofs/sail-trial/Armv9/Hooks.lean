-- SPDX-License-Identifier: BSD-3-Clause-Clear
-- Copyright (c) 2023 Arm Limited (or its affiliates), Thomas Bauereiss,
-- Brian Campbell, Alasdair Armstrong, Alastair Reid, Peter Sewell
-- See admin/sail/LICENSE. The fields of `Uncalled` and `Hooks` are Sail's headings, written by
-- proofs/sail-trial/trial. The rest is ours.
module
public import Armv9.Defs
@[expose] public section

/-! What Sail's text calls but does not define: the support library at this model's types, and the
functions `extract.py` stops at, with Sail's own headings, as the fields of two classes. -/

namespace Armv9
open Sail
variable [Outside]

abbrev readReg (r : Register) : SailM (RegisterType r) := PreSail.readReg r
abbrev writeReg (r : Register) (v : RegisterType r) : SailM Unit := PreSail.writeReg r v
abbrev sailThrow {α : Type} (e : exception) : SailM α := PreSail.sailThrow e
abbrev sail_assert (p : Bool) (s : String) : SailM Unit := PreSail.sail_assert p s
abbrev undefined_bool (_ : Unit) : SailM Bool := PreSail.undefined_bool ()
abbrev undefined_int (_ : Unit) : SailM Int := PreSail.undefined_int ()
abbrev undefined_range (low high : Int) : SailM Int := PreSail.undefined_range low high
abbrev undefined_bitvector (n : Nat) : SailM (BitVec n) := PreSail.undefined_bitvector n
abbrev internal_pick {α : Type} (l : List α) : SailM α := PreSail.internal_pick l

def SailME.run {α : Type} (m : SailME α α) : SailM α := PreSail.PreSailME.run m
def SailME.throw {α β : Type} (e : α) : SailME α β := PreSail.PreSailME.throw e

abbrev sign_extend {w : Nat} (x : BitVec w) (w' : Nat) := Sail.BitVec.signExtend x w'

/-- Only for the text of an error. -/
def dec_str (x : Int) := x.repr

/-- Skip these: no instruction word the slice accepts calls them. The theorems hold whatever they
are, `Trial/Model.lean`'s included, where each stops the run with an error. -/
class Uncalled extends Outside where
  Prefetch (address : (BitVec 64)) (prfop : (BitVec 5)) : SailM Unit
  ConstrainUnpredictable (which : Unpredictable) : SailM Constraint
  LoadCheckGCSRecord (vaddress : (BitVec 64)) (gcsinst_type : GCSInstruction) : SailM (BitVec 64)
  SetCurrentGCSPointer (ptr : (BitVec 64)) : SailM Unit
  GetCurrentGCSPointer (_ : Unit) : SailM (BitVec 64)
  AddGCSRecord (vaddress : (BitVec 64)) : SailM Unit
  AuthIA (x : (BitVec 64)) (y : (BitVec 64)) (is_combined : Bool) : SailM (BitVec 64)
  AuthIB (x : (BitVec 64)) (y : (BitVec 64)) (is_combined : Bool) : SailM (BitVec 64)
  FPMinNum (op1_in : (BitVec k_N)) (op2_in : (BitVec k_N)) (fpcr : (BitVec 64)) : SailM (BitVec k_N)
  FPCR_read (_ : Unit) : SailM (BitVec 64)
  FPMaxNum (op1_in : (BitVec k_N)) (op2_in : (BitVec k_N)) (fpcr : (BitVec 64)) : SailM (BitVec k_N)
  FPMin__1 (op1 : (BitVec k_N)) (op2 : (BitVec k_N)) (fpcr_in : (BitVec 64)) (altfp : Bool) : SailM (BitVec k_N)
  FPMax__1 (op1 : (BitVec k_N)) (op2 : (BitVec k_N)) (fpcr_in : (BitVec 64)) (altfp : Bool) : SailM (BitVec k_N)
  FPAdd (op1 : (BitVec k_N)) (op2 : (BitVec k_N)) (fpcr : (BitVec 64)) : SailM (BitVec k_N)
  Hint_Yield (_ : Unit) : Unit
  Hint_DGH (_ : Unit) : Unit
  Hint_WFE (localtimeout : Int) (wfxtype : WFxType) : SailM Unit
  Hint_WFI (localtimeout : Int) (wfxtype : WFxType) : SailM Unit
  SendEvent (_ : Unit) : Unit
  SendEventLocal (_ : Unit) : SailM Unit
  FailTransaction (cause : TMFailure) (retry : Bool) : SailM Unit
  SynchronizeErrors (_ : Unit) : Unit
  AArch64_ESBOperation (_ : Unit) : SailM Unit
  AArch64_vESBOperation (_ : Unit) : SailM Unit
  TakeUnmaskedSErrorInterrupts (_ : Unit) : SailM Unit
  ProfilingSynchronizationBarrier (_ : Unit) : Unit
  TraceSynchronizationBarrier (_ : Unit) : Unit
  GCSSynchronizationBarrier (_ : Unit) : Unit
  AArch64_ChkFeat (feat_select : (BitVec 64)) : SailM (BitVec 64)
  ConsumptionOfSpeculativeDataBarrier (_ : Unit) : Unit
  Hint_CLRBHB (_ : Unit) : Unit
  SetBTypeNext (x : (BitVec 2)) : SailM Unit
  HaveDGHExt (_ : Unit) : SailM Bool
  HaveRASExt (_ : Unit) : SailM Bool
  HaveSelfHostedTrace (_ : Unit) : SailM Bool
  HaveFeatCLRBHB (_ : Unit) : SailM Bool
  SetBTypeCompatible (x : Bool) : SailM Unit
  BTypeCompatible_BTI (hintcode : (BitVec 2)) : SailM Bool
  AArch64_AdvSIMDFPAccessTrap (target_el : (BitVec 2)) : SailM Unit
  SVEAccessTrap (target_el : (BitVec 2)) : SailM Unit
  SMEAccessTrap (etype : SMEExceptionType) (target_el_in : (BitVec 2)) : SailM Unit
  AArch64_SPAlignmentFault (_ : Unit) : SailM Unit
  CheckSMEEnabled (_ : Unit) : SailM Unit
  CheckStreamingSVEEnabled (_ : Unit) : SailM Unit
  IsSMEEnabled (el : (BitVec 2)) : SailM Bool

export Uncalled (Prefetch ConstrainUnpredictable LoadCheckGCSRecord SetCurrentGCSPointer GetCurrentGCSPointer AddGCSRecord AuthIA AuthIB FPMinNum FPCR_read FPMaxNum FPMin__1 FPMax__1 FPAdd Hint_Yield Hint_DGH Hint_WFE Hint_WFI SendEvent SendEventLocal FailTransaction SynchronizeErrors AArch64_ESBOperation AArch64_vESBOperation TakeUnmaskedSErrorInterrupts ProfilingSynchronizationBarrier TraceSynchronizationBarrier GCSSynchronizationBarrier AArch64_ChkFeat ConsumptionOfSpeculativeDataBarrier Hint_CLRBHB SetBTypeNext HaveDGHExt HaveRASExt HaveSelfHostedTrace HaveFeatCLRBHB SetBTypeCompatible BTypeCompatible_BTI AArch64_AdvSIMDFPAccessTrap SVEAccessTrap SMEAccessTrap AArch64_SPAlignmentFault CheckSMEEnabled CheckStreamingSVEEnabled IsSMEEnabled)

/-- The functions `El0`, in `Trial/Relation.lean`, says something about. -/
class Hooks extends Uncalled where
  Mem_read (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) : SailM (BitVec (size * 8))
  Mem_set (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (value_in_name : (BitVec (size * 8))) : SailM Unit
  Mem_read__1 (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (ispair : Bool) : SailM (BitVec (size * 8))
  Mem_set__1 (address : (BitVec 64)) (size : Nat) (accdesc : AccessDescriptor) (ispair : Bool) (value_in_name : (BitVec (size * 8))) : SailM Unit
  NewAccDesc (acctype : AccessType) : SailM AccessDescriptor
  BRBEBranch (br_type : BranchType) (cond : Bool) (target_address : (BitVec 64)) : SailM Unit
  SPEBranch (target : (BitVec k_N)) (branch_type : BranchType) (conditional : Bool) (taken_flag : Bool) : SailM Unit

export Hooks (Mem_read Mem_set Mem_read__1 Mem_set__1 NewAccDesc BRBEBranch SPEBranch)

end Armv9
