-- SPDX-License-Identifier: BSD-3-Clause-Clear
-- Copyright (c) 2023 Arm Limited (or its affiliates), Thomas Bauereiss,
-- Brian Campbell, Alasdair Armstrong, Alastair Reid, Peter Sewell
-- See admin/sail/LICENSE. Written by proofs/sail-trial/trial: do not edit.
module
public import Armv9.Exec0
public import Armv9.Exec1
public import Armv9.Exec2
public import Armv9.Exec3
public import Armv9.Exec4
public import Armv9.Exec5
public import Armv9.Exec6
public import Armv9.Exec7
@[expose] public section

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail

namespace Armv9.Functions

open exception
open WFxType
open VBitOp
open VARange
open Unpredictable
open TMFailure
open SystemHintOp
open ShiftType
open SecurityState
open SMEExceptionType
open Register
open ReduceOp
open PARTIDspaceType
open OpType
open MoveWideOp
open MemOp
open MemAtomicOp
open LogicalOp
open ImmediateOp
open GCSInstruction
open Feature
open ExtendType
open CountOp
open Constraint
open CacheType
open CacheOpScope
open CacheOp
open BranchType
open ArchVersion
open AccessType

variable [Hooks]

/-- Type quantifiers: pc : Int -/
def __DecodeA64_Reserved (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  sailThrow ((Error_Undefined ()))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_SME (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  sailThrow ((Error_Undefined ()))

/-- Type quantifiers: x_0 : Int -/
def __DecodeA64_Unallocated1 (x_0 : Int) (x_1 : (BitVec 32)) : SailM Unit := do
  sailThrow ((Error_Undefined ()))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_SVE (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if (((((Sail.BitVec.extractLsb __opcode 31 24) == (0x04#8 : (BitVec 8))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6))))) && ((← readReg SEE) <b 1772)) : Bool)
  then
    (do
      writeReg SEE 1772
      let tszh := (BitVec.slice __opcode 22 2)
      let tszl := (BitVec.slice __opcode 19 2)
      let imm3 := (BitVec.slice __opcode 16 3)
      let Zm := (BitVec.slice __opcode 5 5)
      let Zdn := (BitVec.slice __opcode 0 5)
      (decode_XAR_Z_ZZI__ tszh tszl imm3 Zm Zdn))
  else sailThrow ((Error_Undefined ()))

/-- Type quantifiers: x_0 : Int -/
def __DecodeA64_Unallocated2 (x_0 : Int) (x_1 : (BitVec 32)) : SailM Unit := do
  sailThrow ((Error_Undefined ()))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_DataProcImm (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0x22#8 : (BitVec 8))) && ((← readReg SEE) <b 18)) : Bool)
  then
    (do
      writeReg SEE 18
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let imm12 := (BitVec.slice __opcode 10 12)
      let sh := (BitVec.slice __opcode 22 1)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op sf))
  else
    (do
      if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0x62#8 : (BitVec 8))) && ((← readReg SEE) <b 19)) : Bool)
      then
        (do
          writeReg SEE 19
          let Rd := (BitVec.slice __opcode 0 5)
          let Rn := (BitVec.slice __opcode 5 5)
          let imm12 := (BitVec.slice __opcode 10 12)
          let sh := (BitVec.slice __opcode 22 1)
          let S := (BitVec.slice __opcode 29 1)
          let op := (BitVec.slice __opcode 30 1)
          let sf := (BitVec.slice __opcode 31 1)
          (decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op sf))
      else
        (do
          if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0xA2#8 : (BitVec 8))) && ((← readReg SEE) <b 20)) : Bool)
          then
            (do
              writeReg SEE 20
              let Rd := (BitVec.slice __opcode 0 5)
              let Rn := (BitVec.slice __opcode 5 5)
              let imm12 := (BitVec.slice __opcode 10 12)
              let sh := (BitVec.slice __opcode 22 1)
              let S := (BitVec.slice __opcode 29 1)
              let op := (BitVec.slice __opcode 30 1)
              let sf := (BitVec.slice __opcode 31 1)
              (decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op sf))
          else
            (do
              if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0xE2#8 : (BitVec 8))) && ((← readReg SEE) <b 21)) : Bool)
              then
                (do
                  writeReg SEE 21
                  let Rd := (BitVec.slice __opcode 0 5)
                  let Rn := (BitVec.slice __opcode 5 5)
                  let imm12 := (BitVec.slice __opcode 10 12)
                  let sh := (BitVec.slice __opcode 22 1)
                  let S := (BitVec.slice __opcode 29 1)
                  let op := (BitVec.slice __opcode 30 1)
                  let sf := (BitVec.slice __opcode 31 1)
                  (decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate Rd Rn imm12 sh S op sf))
              else
                (do
                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 28 24) == (0b10000#5 : (BitVec 5)))) && ((← readReg SEE) <b 34)) : Bool)
                  then
                    (do
                      writeReg SEE 34
                      let Rd := (BitVec.slice __opcode 0 5)
                      let immhi := (BitVec.slice __opcode 5 19)
                      let immlo := (BitVec.slice __opcode 29 2)
                      let op := (BitVec.slice __opcode 31 1)
                      (decode_adr_aarch64_instrs_integer_arithmetic_address_pc_rel Rd immhi immlo op))
                  else
                    (do
                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 28 24) == (0b10000#5 : (BitVec 5)))) && ((← readReg SEE) <b 35)) : Bool)
                      then
                        (do
                          writeReg SEE 35
                          let Rd := (BitVec.slice __opcode 0 5)
                          let immhi := (BitVec.slice __opcode 5 19)
                          let immlo := (BitVec.slice __opcode 29 2)
                          let op := (BitVec.slice __opcode 31 1)
                          (decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel Rd immhi immlo op))
                      else
                        (do
                          if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0x24#8 : (BitVec 8))) && ((← readReg SEE) <b 40)) : Bool)
                          then
                            (do
                              writeReg SEE 40
                              let Rd := (BitVec.slice __opcode 0 5)
                              let Rn := (BitVec.slice __opcode 5 5)
                              let imms := (BitVec.slice __opcode 10 6)
                              let immr := (BitVec.slice __opcode 16 6)
                              let N := (BitVec.slice __opcode 22 1)
                              let opc := (BitVec.slice __opcode 29 2)
                              let sf := (BitVec.slice __opcode 31 1)
                              (decode_and_log_imm_aarch64_instrs_integer_logical_immediate Rd Rn imms immr N opc sf))
                          else
                            (do
                              if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0xE4#8 : (BitVec 8))) && ((← readReg SEE) <b 41)) : Bool)
                              then
                                (do
                                  writeReg SEE 41
                                  let Rd := (BitVec.slice __opcode 0 5)
                                  let Rn := (BitVec.slice __opcode 5 5)
                                  let imms := (BitVec.slice __opcode 10 6)
                                  let immr := (BitVec.slice __opcode 16 6)
                                  let N := (BitVec.slice __opcode 22 1)
                                  let opc := (BitVec.slice __opcode 29 2)
                                  let sf := (BitVec.slice __opcode 31 1)
                                  (decode_ands_log_imm_aarch64_instrs_integer_logical_immediate Rd Rn imms immr N opc sf))
                              else
                                (do
                                  if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0xA4#8 : (BitVec 8))) && ((← readReg SEE) <b 42)) : Bool)
                                  then
                                    (do
                                      writeReg SEE 42
                                      let Rd := (BitVec.slice __opcode 0 5)
                                      let Rn := (BitVec.slice __opcode 5 5)
                                      let imms := (BitVec.slice __opcode 10 6)
                                      let immr := (BitVec.slice __opcode 16 6)
                                      let N := (BitVec.slice __opcode 22 1)
                                      let opc := (BitVec.slice __opcode 29 2)
                                      let sf := (BitVec.slice __opcode 31 1)
                                      (decode_eor_log_imm_aarch64_instrs_integer_logical_immediate Rd Rn imms immr N opc sf))
                                  else
                                    (do
                                      if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0x64#8 : (BitVec 8))) && ((← readReg SEE) <b 43)) : Bool)
                                      then
                                        (do
                                          writeReg SEE 43
                                          let Rd := (BitVec.slice __opcode 0 5)
                                          let Rn := (BitVec.slice __opcode 5 5)
                                          let imms := (BitVec.slice __opcode 10 6)
                                          let immr := (BitVec.slice __opcode 16 6)
                                          let N := (BitVec.slice __opcode 22 1)
                                          let opc := (BitVec.slice __opcode 29 2)
                                          let sf := (BitVec.slice __opcode 31 1)
                                          (decode_orr_log_imm_aarch64_instrs_integer_logical_immediate Rd Rn imms immr N opc sf))
                                      else
                                        (do
                                          if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0xA6#8 : (BitVec 8))) && ((← readReg SEE) <b 78)) : Bool)
                                          then
                                            (do
                                              writeReg SEE 78
                                              let Rd := (BitVec.slice __opcode 0 5)
                                              let Rn := (BitVec.slice __opcode 5 5)
                                              let imms := (BitVec.slice __opcode 10 6)
                                              let immr := (BitVec.slice __opcode 16 6)
                                              let N := (BitVec.slice __opcode 22 1)
                                              let opc := (BitVec.slice __opcode 29 2)
                                              let sf := (BitVec.slice __opcode 31 1)
                                              (decode_ubfm_aarch64_instrs_integer_bitfield Rd Rn imms immr N opc sf))
                                          else
                                            (do
                                              if (((((Sail.BitVec.extractLsb __opcode 30 23) == (0x27#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 206)) : Bool)
                                              then
                                                (do
                                                  writeReg SEE 206
                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                  let imms := (BitVec.slice __opcode 10 6)
                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                  let N := (BitVec.slice __opcode 22 1)
                                                  let sf := (BitVec.slice __opcode 31 1)
                                                  (decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate Rd Rn imms Rm N sf))
                                              else
                                                (do
                                                  if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0xE5#8 : (BitVec 8))) && ((← readReg SEE) <b 696)) : Bool)
                                                  then
                                                    (do
                                                      writeReg SEE 696
                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                      let imm16 := (BitVec.slice __opcode 5 16)
                                                      let hw := (BitVec.slice __opcode 21 2)
                                                      let opc := (BitVec.slice __opcode 29 2)
                                                      let sf := (BitVec.slice __opcode 31 1)
                                                      (decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide Rd imm16 hw opc sf))
                                                  else
                                                    (do
                                                      if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0x25#8 : (BitVec 8))) && ((← readReg SEE) <b 697)) : Bool)
                                                      then
                                                        (do
                                                          writeReg SEE 697
                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                          let imm16 := (BitVec.slice __opcode 5 16)
                                                          let hw := (BitVec.slice __opcode 21 2)
                                                          let opc := (BitVec.slice __opcode 29 2)
                                                          let sf := (BitVec.slice __opcode 31 1)
                                                          (decode_movn_aarch64_instrs_integer_ins_ext_insert_movewide Rd imm16 hw opc sf))
                                                      else
                                                        (do
                                                          if ((((Sail.BitVec.extractLsb __opcode 30 23) == (0xA5#8 : (BitVec 8))) && ((← readReg SEE) <b 698)) : Bool)
                                                          then
                                                            (do
                                                              writeReg SEE 698
                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                              let imm16 := (BitVec.slice __opcode 5 16)
                                                              let hw := (BitVec.slice __opcode 21 2)
                                                              let opc := (BitVec.slice __opcode 29 2)
                                                              let sf := (BitVec.slice __opcode 31 1)
                                                              (decode_movz_aarch64_instrs_integer_ins_ext_insert_movewide Rd imm16 hw opc sf))
                                                          else sailThrow ((Error_Undefined ()))))))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_BranchExcSys (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if ((((Sail.BitVec.extractLsb __opcode 31 26) == (0b000101#6 : (BitVec 6))) && ((← readReg SEE) <b 67)) : Bool)
  then
    (do
      writeReg SEE 67
      let imm26 := (BitVec.slice __opcode 0 26)
      let op := (BitVec.slice __opcode 31 1)
      (decode_b_uncond_aarch64_instrs_branch_unconditional_immediate imm26 op))
  else
    (do
      if ((((Sail.BitVec.extractLsb __opcode 31 26) == (0b100101#6 : (BitVec 6))) && ((← readReg SEE) <b 68)) : Bool)
      then
        (do
          writeReg SEE 68
          let imm26 := (BitVec.slice __opcode 0 26)
          let op := (BitVec.slice __opcode 31 1)
          (decode_bl_aarch64_instrs_branch_unconditional_immediate imm26 op))
      else
        (do
          if (((((Sail.BitVec.extractLsb __opcode 31 24) == (0x54#8 : (BitVec 8))) && ((Sail.BitVec.extractLsb __opcode 4 4) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 69)) : Bool)
          then
            (do
              writeReg SEE 69
              let cond := (BitVec.slice __opcode 0 4)
              let imm19 := (BitVec.slice __opcode 5 19)
              (decode_b_cond_aarch64_instrs_branch_conditional_cond cond imm19))
          else
            (do
              if (((((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101011000111111000000#22 : (BitVec 22))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00000#5 : (BitVec 5)))) && ((← readReg SEE) <b 90)) : Bool)
              then
                (do
                  writeReg SEE 90
                  let Rm := (BitVec.slice __opcode 0 5)
                  let Rn := (BitVec.slice __opcode 5 5)
                  let M := (BitVec.slice __opcode 10 1)
                  let A := (BitVec.slice __opcode 11 1)
                  let op := (BitVec.slice __opcode 21 2)
                  let Z := (BitVec.slice __opcode 24 1)
                  (decode_blr_aarch64_instrs_branch_unconditional_register Rm Rn M A op Z))
              else
                (do
                  if (((((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101011000011111000000#22 : (BitVec 22))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00000#5 : (BitVec 5)))) && ((← readReg SEE) <b 92)) : Bool)
                  then
                    (do
                      writeReg SEE 92
                      let Rm := (BitVec.slice __opcode 0 5)
                      let Rn := (BitVec.slice __opcode 5 5)
                      let M := (BitVec.slice __opcode 10 1)
                      let A := (BitVec.slice __opcode 11 1)
                      let op := (BitVec.slice __opcode 21 2)
                      let Z := (BitVec.slice __opcode 24 1)
                      (decode_br_aarch64_instrs_branch_unconditional_register Rm Rn M A op Z))
                  else
                    (do
                      if (((((Sail.BitVec.extractLsb __opcode 31 10) == (0b1101011001011111000000#22 : (BitVec 22))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b00000#5 : (BitVec 5)))) && ((← readReg SEE) <b 94)) : Bool)
                      then
                        (do
                          writeReg SEE 94
                          let Rm := (BitVec.slice __opcode 0 5)
                          let Rn := (BitVec.slice __opcode 5 5)
                          let M := (BitVec.slice __opcode 10 1)
                          let A := (BitVec.slice __opcode 11 1)
                          let op := (BitVec.slice __opcode 21 2)
                          let Z := (BitVec.slice __opcode 24 1)
                          (decode_ret_aarch64_instrs_branch_unconditional_register Rm Rn M A op Z))
                      else
                        (do
                          if (((((Sail.BitVec.extractLsb __opcode 31 12) == (0xD5032#20 : (BitVec 20))) && ((Sail.BitVec.extractLsb __opcode 4 0) == (0b11111#5 : (BitVec 5)))) && ((← readReg SEE) <b 104)) : Bool)
                          then
                            (do
                              writeReg SEE 104
                              let op2 := (BitVec.slice __opcode 5 3)
                              let CRm := (BitVec.slice __opcode 8 4)
                              (decode_hint_aarch64_instrs_system_hints op2 CRm))
                          else
                            (do
                              if ((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0110101#7 : (BitVec 7))) && ((← readReg SEE) <b 117)) : Bool)
                              then
                                (do
                                  writeReg SEE 117
                                  let Rt := (BitVec.slice __opcode 0 5)
                                  let imm19 := (BitVec.slice __opcode 5 19)
                                  let op := (BitVec.slice __opcode 24 1)
                                  let sf := (BitVec.slice __opcode 31 1)
                                  (decode_cbnz_aarch64_instrs_branch_conditional_compare Rt imm19 op sf))
                              else
                                (do
                                  if ((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0110100#7 : (BitVec 7))) && ((← readReg SEE) <b 118)) : Bool)
                                  then
                                    (do
                                      writeReg SEE 118
                                      let Rt := (BitVec.slice __opcode 0 5)
                                      let imm19 := (BitVec.slice __opcode 5 19)
                                      let op := (BitVec.slice __opcode 24 1)
                                      let sf := (BitVec.slice __opcode 31 1)
                                      (decode_cbz_aarch64_instrs_branch_conditional_compare Rt imm19 op sf))
                                  else
                                    (do
                                      if ((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0110111#7 : (BitVec 7))) && ((← readReg SEE) <b 1009)) : Bool)
                                      then
                                        (do
                                          writeReg SEE 1009
                                          let Rt := (BitVec.slice __opcode 0 5)
                                          let imm14 := (BitVec.slice __opcode 5 14)
                                          let b40 := (BitVec.slice __opcode 19 5)
                                          let op := (BitVec.slice __opcode 24 1)
                                          let b5 := (BitVec.slice __opcode 31 1)
                                          (decode_tbnz_aarch64_instrs_branch_conditional_test Rt imm14 b40 op b5))
                                      else
                                        (do
                                          if ((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0110110#7 : (BitVec 7))) && ((← readReg SEE) <b 1010)) : Bool)
                                          then
                                            (do
                                              writeReg SEE 1010
                                              let Rt := (BitVec.slice __opcode 0 5)
                                              let imm14 := (BitVec.slice __opcode 5 14)
                                              let b40 := (BitVec.slice __opcode 19 5)
                                              let op := (BitVec.slice __opcode 24 1)
                                              let b5 := (BitVec.slice __opcode 31 1)
                                              (decode_tbz_aarch64_instrs_branch_conditional_test Rt imm14 b40 op b5))
                                          else sailThrow ((Error_Undefined ()))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_LoadStore (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110101000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb __opcode 13 13) == (0#1 : (BitVec 1))))) && ((← readReg SEE) <b 484)) : Bool)
  then
    (do
      writeReg SEE 484
      let Rt := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let size := (BitVec.slice __opcode 10 2)
      let S := (BitVec.slice __opcode 12 1)
      let opcode := (BitVec.slice __opcode 13 3)
      let o2 := (BitVec.slice __opcode 16 1)
      let R := (BitVec.slice __opcode 21 1)
      let L := (BitVec.slice __opcode 22 1)
      let Q := (BitVec.slice __opcode 30 1)
      (decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb Rt Rn size S opcode o2 R L Q))
  else
    (do
      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110101100000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb __opcode 13 13) == (1#1 : (BitVec 1))))) && ((← readReg SEE) <b 496)) : Bool)
      then
        (do
          writeReg SEE 496
          let Rt := (BitVec.slice __opcode 0 5)
          let Rn := (BitVec.slice __opcode 5 5)
          let size := (BitVec.slice __opcode 10 2)
          let S := (BitVec.slice __opcode 12 1)
          let opcode := (BitVec.slice __opcode 13 3)
          let o2 := (BitVec.slice __opcode 16 1)
          let R := (BitVec.slice __opcode 21 1)
          let L := (BitVec.slice __opcode 22 1)
          let Q := (BitVec.slice __opcode 30 1)
          (decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb Rt Rn size S opcode o2 R L Q))
      else
        (do
          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001101111#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 13) == (1#1 : (BitVec 1))))) && ((← readReg SEE) <b 497)) : Bool)
          then
            (do
              writeReg SEE 497
              let Rt := (BitVec.slice __opcode 0 5)
              let Rn := (BitVec.slice __opcode 5 5)
              let size := (BitVec.slice __opcode 10 2)
              let S := (BitVec.slice __opcode 12 1)
              let opcode := (BitVec.slice __opcode 13 3)
              let Rm := (BitVec.slice __opcode 16 5)
              let R := (BitVec.slice __opcode 21 1)
              let L := (BitVec.slice __opcode 22 1)
              let Q := (BitVec.slice __opcode 30 1)
              (decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc Rt Rn size S opcode Rm R L Q))
          else
            (do
              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110100000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb __opcode 13 13) == (0#1 : (BitVec 1))))) && ((← readReg SEE) <b 500)) : Bool)
              then
                (do
                  writeReg SEE 500
                  let Rt := (BitVec.slice __opcode 0 5)
                  let Rn := (BitVec.slice __opcode 5 5)
                  let size := (BitVec.slice __opcode 10 2)
                  let S := (BitVec.slice __opcode 12 1)
                  let opcode := (BitVec.slice __opcode 13 3)
                  let o2 := (BitVec.slice __opcode 16 1)
                  let R := (BitVec.slice __opcode 21 1)
                  let L := (BitVec.slice __opcode 22 1)
                  let Q := (BitVec.slice __opcode 30 1)
                  (decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb Rt Rn size S opcode o2 R L Q))
              else
                (do
                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110001000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb __opcode 13 13) == (1#1 : (BitVec 1))))) && ((← readReg SEE) <b 508)) : Bool)
                  then
                    (do
                      writeReg SEE 508
                      let Rt := (BitVec.slice __opcode 0 5)
                      let Rn := (BitVec.slice __opcode 5 5)
                      let size := (BitVec.slice __opcode 10 2)
                      let opcode := (BitVec.slice __opcode 12 4)
                      let L := (BitVec.slice __opcode 22 1)
                      let Q := (BitVec.slice __opcode 30 1)
                      (decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb Rt Rn size opcode L Q))
                  else
                    (do
                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 13) == (1#1 : (BitVec 1))))) && ((← readReg SEE) <b 509)) : Bool)
                      then
                        (do
                          writeReg SEE 509
                          let Rt := (BitVec.slice __opcode 0 5)
                          let Rn := (BitVec.slice __opcode 5 5)
                          let size := (BitVec.slice __opcode 10 2)
                          let opcode := (BitVec.slice __opcode 12 4)
                          let Rm := (BitVec.slice __opcode 16 5)
                          let L := (BitVec.slice __opcode 22 1)
                          let Q := (BitVec.slice __opcode 30 1)
                          (decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc Rt Rn size opcode Rm L Q))
                      else
                        (do
                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100110#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 12) == (0x8#4 : (BitVec 4))))) && ((← readReg SEE) <b 511)) : Bool)
                          then
                            (do
                              writeReg SEE 511
                              let Rt := (BitVec.slice __opcode 0 5)
                              let Rn := (BitVec.slice __opcode 5 5)
                              let size := (BitVec.slice __opcode 10 2)
                              let opcode := (BitVec.slice __opcode 12 4)
                              let Rm := (BitVec.slice __opcode 16 5)
                              let L := (BitVec.slice __opcode 22 1)
                              let Q := (BitVec.slice __opcode 30 1)
                              (decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc Rt Rn size opcode Rm L Q))
                          else
                            (do
                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 16) == (0b00110000000000#14 : (BitVec 14))) && ((Sail.BitVec.extractLsb __opcode 13 13) == (1#1 : (BitVec 1))))) && ((← readReg SEE) <b 516)) : Bool)
                              then
                                (do
                                  writeReg SEE 516
                                  let Rt := (BitVec.slice __opcode 0 5)
                                  let Rn := (BitVec.slice __opcode 5 5)
                                  let size := (BitVec.slice __opcode 10 2)
                                  let opcode := (BitVec.slice __opcode 12 4)
                                  let L := (BitVec.slice __opcode 22 1)
                                  let Q := (BitVec.slice __opcode 30 1)
                                  (decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb Rt Rn size opcode L Q))
                              else
                                (do
                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001100100#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 13 13) == (1#1 : (BitVec 1))))) && ((← readReg SEE) <b 517)) : Bool)
                                  then
                                    (do
                                      writeReg SEE 517
                                      let Rt := (BitVec.slice __opcode 0 5)
                                      let Rn := (BitVec.slice __opcode 5 5)
                                      let size := (BitVec.slice __opcode 10 2)
                                      let opcode := (BitVec.slice __opcode 12 4)
                                      let Rm := (BitVec.slice __opcode 16 5)
                                      let L := (BitVec.slice __opcode 22 1)
                                      let Q := (BitVec.slice __opcode 30 1)
                                      (decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc Rt Rn size opcode Rm L Q))
                                  else
                                    (do
                                      if ((((Sail.BitVec.extractLsb __opcode 29 22) == (0xB3#8 : (BitVec 8))) && ((← readReg SEE) <b 603)) : Bool)
                                      then
                                        (do
                                          writeReg SEE 603
                                          let Rt := (BitVec.slice __opcode 0 5)
                                          let Rn := (BitVec.slice __opcode 5 5)
                                          let Rt2 := (BitVec.slice __opcode 10 5)
                                          let imm7 := (BitVec.slice __opcode 15 7)
                                          let L := (BitVec.slice __opcode 22 1)
                                          let opc := (BitVec.slice __opcode 30 2)
                                          (decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx Rt Rn Rt2 imm7 L opc))
                                      else
                                        (do
                                          if ((((Sail.BitVec.extractLsb __opcode 29 22) == (0xB5#8 : (BitVec 8))) && ((← readReg SEE) <b 605)) : Bool)
                                          then
                                            (do
                                              writeReg SEE 605
                                              let Rt := (BitVec.slice __opcode 0 5)
                                              let Rn := (BitVec.slice __opcode 5 5)
                                              let Rt2 := (BitVec.slice __opcode 10 5)
                                              let imm7 := (BitVec.slice __opcode 15 7)
                                              let L := (BitVec.slice __opcode 22 1)
                                              let opc := (BitVec.slice __opcode 30 2)
                                              (decode_ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset Rt Rn Rt2 imm7 L opc))
                                          else
                                            (do
                                              if ((((Sail.BitVec.extractLsb __opcode 29 22) == (0xB2#8 : (BitVec 8))) && ((← readReg SEE) <b 606)) : Bool)
                                              then
                                                (do
                                                  writeReg SEE 606
                                                  let Rt := (BitVec.slice __opcode 0 5)
                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                  let Rt2 := (BitVec.slice __opcode 10 5)
                                                  let imm7 := (BitVec.slice __opcode 15 7)
                                                  let L := (BitVec.slice __opcode 22 1)
                                                  let opc := (BitVec.slice __opcode 30 2)
                                                  (decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx Rt Rn Rt2 imm7 L opc))
                                              else
                                                (do
                                                  if ((((Sail.BitVec.extractLsb __opcode 29 22) == (0xB6#8 : (BitVec 8))) && ((← readReg SEE) <b 607)) : Bool)
                                                  then
                                                    (do
                                                      writeReg SEE 607
                                                      let Rt := (BitVec.slice __opcode 0 5)
                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                      let Rt2 := (BitVec.slice __opcode 10 5)
                                                      let imm7 := (BitVec.slice __opcode 15 7)
                                                      let L := (BitVec.slice __opcode 22 1)
                                                      let opc := (BitVec.slice __opcode 30 2)
                                                      (decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx Rt Rn Rt2 imm7 L opc))
                                                  else
                                                    (do
                                                      if ((((Sail.BitVec.extractLsb __opcode 29 22) == (0xB4#8 : (BitVec 8))) && ((← readReg SEE) <b 608)) : Bool)
                                                      then
                                                        (do
                                                          writeReg SEE 608
                                                          let Rt := (BitVec.slice __opcode 0 5)
                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                          let Rt2 := (BitVec.slice __opcode 10 5)
                                                          let imm7 := (BitVec.slice __opcode 15 7)
                                                          let L := (BitVec.slice __opcode 22 1)
                                                          let opc := (BitVec.slice __opcode 30 2)
                                                          (decode_stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset Rt Rn Rt2 imm7 L opc))
                                                      else
                                                        (do
                                                          if ((((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100011#9 : (BitVec 9))) && ((← readReg SEE) <b 609)) : Bool)
                                                          then
                                                            (do
                                                              writeReg SEE 609
                                                              let Rt := (BitVec.slice __opcode 0 5)
                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                              let Rt2 := (BitVec.slice __opcode 10 5)
                                                              let imm7 := (BitVec.slice __opcode 15 7)
                                                              let L := (BitVec.slice __opcode 22 1)
                                                              let opc := (BitVec.slice __opcode 30 2)
                                                              (decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx Rt Rn Rt2 imm7 L opc))
                                                          else
                                                            (do
                                                              if ((((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100101#9 : (BitVec 9))) && ((← readReg SEE) <b 611)) : Bool)
                                                              then
                                                                (do
                                                                  writeReg SEE 611
                                                                  let Rt := (BitVec.slice __opcode 0 5)
                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                  let Rt2 := (BitVec.slice __opcode 10 5)
                                                                  let imm7 := (BitVec.slice __opcode 15 7)
                                                                  let L := (BitVec.slice __opcode 22 1)
                                                                  let opc := (BitVec.slice __opcode 30 2)
                                                                  (decode_ldp_gen_aarch64_instrs_memory_pair_general_offset Rt Rn Rt2 imm7 L opc))
                                                              else
                                                                (do
                                                                  if ((((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100010#9 : (BitVec 9))) && ((← readReg SEE) <b 615)) : Bool)
                                                                  then
                                                                    (do
                                                                      writeReg SEE 615
                                                                      let Rt := (BitVec.slice __opcode 0 5)
                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                      let Rt2 := (BitVec.slice __opcode 10 5)
                                                                      let imm7 := (BitVec.slice __opcode 15 7)
                                                                      let L := (BitVec.slice __opcode 22 1)
                                                                      let opc := (BitVec.slice __opcode 30 2)
                                                                      (decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx Rt Rn Rt2 imm7 L opc))
                                                                  else
                                                                    (do
                                                                      if ((((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100110#9 : (BitVec 9))) && ((← readReg SEE) <b 616)) : Bool)
                                                                      then
                                                                        (do
                                                                          writeReg SEE 616
                                                                          let Rt := (BitVec.slice __opcode 0 5)
                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                          let Rt2 := (BitVec.slice __opcode 10 5)
                                                                          let imm7 := (BitVec.slice __opcode 15 7)
                                                                          let L := (BitVec.slice __opcode 22 1)
                                                                          let opc := (BitVec.slice __opcode 30 2)
                                                                          (decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx Rt Rn Rt2 imm7 L opc))
                                                                      else
                                                                        (do
                                                                          if ((((Sail.BitVec.extractLsb __opcode 30 22) == (0b010100100#9 : (BitVec 9))) && ((← readReg SEE) <b 617)) : Bool)
                                                                          then
                                                                            (do
                                                                              writeReg SEE 617
                                                                              let Rt := (BitVec.slice __opcode 0 5)
                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                              let Rt2 := (BitVec.slice __opcode 10 5)
                                                                              let imm7 := (BitVec.slice __opcode 15 7)
                                                                              let L := (BitVec.slice __opcode 22 1)
                                                                              let opc := (BitVec.slice __opcode 30 2)
                                                                              (decode_stp_gen_aarch64_instrs_memory_pair_general_offset Rt Rn Rt2 imm7 L opc))
                                                                          else
                                                                            (do
                                                                              if (((((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) && ((← readReg SEE) <b 618)) : Bool)
                                                                              then
                                                                                (do
                                                                                  writeReg SEE 618
                                                                                  let Rt := (BitVec.slice __opcode 0 5)
                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                  let imm9 := (BitVec.slice __opcode 12 9)
                                                                                  let opc := (BitVec.slice __opcode 22 2)
                                                                                  let size := (BitVec.slice __opcode 30 2)
                                                                                  (decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx Rt Rn imm9 opc size))
                                                                              else
                                                                                (do
                                                                                  if (((((Sail.BitVec.extractLsb __opcode 29 24) == (0b111101#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 22 22) == (1#1 : (BitVec 1)))) && ((← readReg SEE) <b 620)) : Bool)
                                                                                  then
                                                                                    (do
                                                                                      writeReg SEE 620
                                                                                      let Rt := (BitVec.slice __opcode 0 5)
                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                      let imm12 := (BitVec.slice __opcode 10 12)
                                                                                      let opc := (BitVec.slice __opcode 22 2)
                                                                                      let size := (BitVec.slice __opcode 30 2)
                                                                                      (decode_ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned Rt Rn imm12 opc size))
                                                                                  else
                                                                                    (do
                                                                                      if (((((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) && ((← readReg SEE) <b 621)) : Bool)
                                                                                      then
                                                                                        (do
                                                                                          writeReg SEE 621
                                                                                          let Rt := (BitVec.slice __opcode 0 5)
                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                          let imm9 := (BitVec.slice __opcode 12 9)
                                                                                          let opc := (BitVec.slice __opcode 22 2)
                                                                                          let size := (BitVec.slice __opcode 30 2)
                                                                                          (decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx Rt Rn imm9 opc size))
                                                                                      else
                                                                                        (do
                                                                                          if (((((Sail.BitVec.extractLsb __opcode 29 24) == (0b111101#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 22 22) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 623)) : Bool)
                                                                                          then
                                                                                            (do
                                                                                              writeReg SEE 623
                                                                                              let Rt := (BitVec.slice __opcode 0 5)
                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                              let imm12 := (BitVec.slice __opcode 10 12)
                                                                                              let opc := (BitVec.slice __opcode 22 2)
                                                                                              let size := (BitVec.slice __opcode 30 2)
                                                                                              (decode_str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned Rt Rn imm12 opc size))
                                                                                          else
                                                                                            (do
                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) && ((← readReg SEE) <b 628)) : Bool)
                                                                                              then
                                                                                                (do
                                                                                                  writeReg SEE 628
                                                                                                  let Rt := (BitVec.slice __opcode 0 5)
                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                  let imm9 := (BitVec.slice __opcode 12 9)
                                                                                                  let opc := (BitVec.slice __opcode 22 2)
                                                                                                  let size := (BitVec.slice __opcode 30 2)
                                                                                                  (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx Rt Rn imm9 opc size))
                                                                                              else
                                                                                                (do
                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) && ((← readReg SEE) <b 629)) : Bool)
                                                                                                  then
                                                                                                    (do
                                                                                                      writeReg SEE 629
                                                                                                      let Rt := (BitVec.slice __opcode 0 5)
                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                      let imm9 := (BitVec.slice __opcode 12 9)
                                                                                                      let opc := (BitVec.slice __opcode 22 2)
                                                                                                      let size := (BitVec.slice __opcode 30 2)
                                                                                                      (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx Rt Rn imm9 opc size))
                                                                                                  else
                                                                                                    (do
                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 22) == (0xE5#8 : (BitVec 8)))) && ((← readReg SEE) <b 630)) : Bool)
                                                                                                      then
                                                                                                        (do
                                                                                                          writeReg SEE 630
                                                                                                          let Rt := (BitVec.slice __opcode 0 5)
                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                          let imm12 := (BitVec.slice __opcode 10 12)
                                                                                                          let opc := (BitVec.slice __opcode 22 2)
                                                                                                          let size := (BitVec.slice __opcode 30 2)
                                                                                                          (decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm12 opc size))
                                                                                                      else
                                                                                                        (do
                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2)))) && ((← readReg SEE) <b 631)) : Bool)
                                                                                                          then
                                                                                                            (do
                                                                                                              writeReg SEE 631
                                                                                                              let Rt := (BitVec.slice __opcode 0 5)
                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                              let imm9 := (BitVec.slice __opcode 12 9)
                                                                                                              let opc := (BitVec.slice __opcode 22 2)
                                                                                                              let size := (BitVec.slice __opcode 30 2)
                                                                                                              (decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx Rt Rn imm9 opc size))
                                                                                                          else
                                                                                                            (do
                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000010#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2)))) && ((← readReg SEE) <b 632)) : Bool)
                                                                                                              then
                                                                                                                (do
                                                                                                                  writeReg SEE 632
                                                                                                                  let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                  let imm9 := (BitVec.slice __opcode 12 9)
                                                                                                                  let opc := (BitVec.slice __opcode 22 2)
                                                                                                                  let size := (BitVec.slice __opcode 30 2)
                                                                                                                  (decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx Rt Rn imm9 opc size))
                                                                                                              else
                                                                                                                (do
                                                                                                                  if ((((Sail.BitVec.extractLsb __opcode 31 22) == (0b0011100101#10 : (BitVec 10))) && ((← readReg SEE) <b 633)) : Bool)
                                                                                                                  then
                                                                                                                    (do
                                                                                                                      writeReg SEE 633
                                                                                                                      let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                      let imm12 := (BitVec.slice __opcode 10 12)
                                                                                                                      let opc := (BitVec.slice __opcode 22 2)
                                                                                                                      let size := (BitVec.slice __opcode 30 2)
                                                                                                                      (decode_ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm12 opc size))
                                                                                                                  else
                                                                                                                    (do
                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) && ((← readReg SEE) <b 646)) : Bool)
                                                                                                                      then
                                                                                                                        (do
                                                                                                                          writeReg SEE 646
                                                                                                                          let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                          let imm9 := (BitVec.slice __opcode 12 9)
                                                                                                                          let opc := (BitVec.slice __opcode 22 2)
                                                                                                                          let size := (BitVec.slice __opcode 30 2)
                                                                                                                          (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx Rt Rn imm9 opc size))
                                                                                                                      else
                                                                                                                        (do
                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b11#2 : (BitVec 2))))) && ((← readReg SEE) <b 647)) : Bool)
                                                                                                                          then
                                                                                                                            (do
                                                                                                                              writeReg SEE 647
                                                                                                                              let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                              let imm9 := (BitVec.slice __opcode 12 9)
                                                                                                                              let opc := (BitVec.slice __opcode 22 2)
                                                                                                                              let size := (BitVec.slice __opcode 30 2)
                                                                                                                              (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx Rt Rn imm9 opc size))
                                                                                                                          else
                                                                                                                            (do
                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 22) == (0xE4#8 : (BitVec 8)))) && ((← readReg SEE) <b 648)) : Bool)
                                                                                                                              then
                                                                                                                                (do
                                                                                                                                  writeReg SEE 648
                                                                                                                                  let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                  let imm12 := (BitVec.slice __opcode 10 12)
                                                                                                                                  let opc := (BitVec.slice __opcode 22 2)
                                                                                                                                  let size := (BitVec.slice __opcode 30 2)
                                                                                                                                  (decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm12 opc size))
                                                                                                                              else
                                                                                                                                (do
                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2)))) && ((← readReg SEE) <b 649)) : Bool)
                                                                                                                                  then
                                                                                                                                    (do
                                                                                                                                      writeReg SEE 649
                                                                                                                                      let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                      let imm9 := (BitVec.slice __opcode 12 9)
                                                                                                                                      let opc := (BitVec.slice __opcode 22 2)
                                                                                                                                      let size := (BitVec.slice __opcode 30 2)
                                                                                                                                      (decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx Rt Rn imm9 opc size))
                                                                                                                                  else
                                                                                                                                    (do
                                                                                                                                      if ((((Sail.BitVec.extractLsb __opcode 31 22) == (0b0011100100#10 : (BitVec 10))) && ((← readReg SEE) <b 651)) : Bool)
                                                                                                                                      then
                                                                                                                                        (do
                                                                                                                                          writeReg SEE 651
                                                                                                                                          let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                          let imm12 := (BitVec.slice __opcode 10 12)
                                                                                                                                          let opc := (BitVec.slice __opcode 22 2)
                                                                                                                                          let size := (BitVec.slice __opcode 30 2)
                                                                                                                                          (decode_strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned Rt Rn imm12 opc size))
                                                                                                                                      else
                                                                                                                                        (do
                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000011#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) && ((← readReg SEE) <b 655)) : Bool)
                                                                                                                                          then
                                                                                                                                            (do
                                                                                                                                              writeReg SEE 655
                                                                                                                                              let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                              let S := (BitVec.slice __opcode 12 1)
                                                                                                                                              let option_name := (BitVec.slice __opcode 13 3)
                                                                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                              let opc := (BitVec.slice __opcode 22 2)
                                                                                                                                              let size := (BitVec.slice __opcode 30 2)
                                                                                                                                              (decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register Rt Rn S option_name Rm opc size))
                                                                                                                                          else
                                                                                                                                            (do
                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b00111000011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2)))) && ((← readReg SEE) <b 656)) : Bool)
                                                                                                                                              then
                                                                                                                                                (do
                                                                                                                                                  writeReg SEE 656
                                                                                                                                                  let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                  let S := (BitVec.slice __opcode 12 1)
                                                                                                                                                  let option_name := (BitVec.slice __opcode 13 3)
                                                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                  let opc := (BitVec.slice __opcode 22 2)
                                                                                                                                                  let size := (BitVec.slice __opcode 30 2)
                                                                                                                                                  (decode_ldrb_reg_aarch64_instrs_memory_single_general_register Rt Rn S option_name Rm opc size))
                                                                                                                                              else
                                                                                                                                                (do
                                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) && ((← readReg SEE) <b 662)) : Bool)
                                                                                                                                                  then
                                                                                                                                                    (do
                                                                                                                                                      writeReg SEE 662
                                                                                                                                                      let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                      let S := (BitVec.slice __opcode 12 1)
                                                                                                                                                      let option_name := (BitVec.slice __opcode 13 3)
                                                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                      let opc := (BitVec.slice __opcode 22 2)
                                                                                                                                                      let size := (BitVec.slice __opcode 30 2)
                                                                                                                                                      (decode_str_reg_gen_aarch64_instrs_memory_single_general_register Rt Rn S option_name Rm opc size))
                                                                                                                                                  else
                                                                                                                                                    (do
                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 29 24) == (0b111100#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 22 21) == (0b01#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))))) && ((← readReg SEE) <b 666)) : Bool)
                                                                                                                                                      then
                                                                                                                                                        (do
                                                                                                                                                          writeReg SEE 666
                                                                                                                                                          let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                          let S := (BitVec.slice __opcode 12 1)
                                                                                                                                                          let option_name := (BitVec.slice __opcode 13 3)
                                                                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                          let opc := (BitVec.slice __opcode 22 2)
                                                                                                                                                          let size := (BitVec.slice __opcode 30 2)
                                                                                                                                                          (decode_str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register Rt Rn S option_name Rm opc size))
                                                                                                                                                      else
                                                                                                                                                        (do
                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000010#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) && ((← readReg SEE) <b 680)) : Bool)
                                                                                                                                                          then
                                                                                                                                                            (do
                                                                                                                                                              writeReg SEE 680
                                                                                                                                                              let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                              let imm9 := (BitVec.slice __opcode 12 9)
                                                                                                                                                              let opc := (BitVec.slice __opcode 22 2)
                                                                                                                                                              let size := (BitVec.slice __opcode 30 2)
                                                                                                                                                              (decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal Rt Rn imm9 opc size))
                                                                                                                                                          else
                                                                                                                                                            (do
                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (1#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b111000000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))))) && ((← readReg SEE) <b 687)) : Bool)
                                                                                                                                                              then
                                                                                                                                                                (do
                                                                                                                                                                  writeReg SEE 687
                                                                                                                                                                  let Rt := (BitVec.slice __opcode 0 5)
                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                  let imm9 := (BitVec.slice __opcode 12 9)
                                                                                                                                                                  let opc := (BitVec.slice __opcode 22 2)
                                                                                                                                                                  let size := (BitVec.slice __opcode 30 2)
                                                                                                                                                                  (decode_stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal Rt Rn imm9 opc size))
                                                                                                                                                              else sailThrow ((Error_Undefined ())))))))))))))))))))))))))))))))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_DataProcReg (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6)))) && ((← readReg SEE) <b 6)) : Bool)
  then
    (do
      writeReg SEE 6
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let Rm := (BitVec.slice __opcode 16 5)
      let S := (BitVec.slice __opcode 29 1)
      let op := (BitVec.slice __opcode 30 1)
      let sf := (BitVec.slice __opcode 31 1)
      (decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry Rd Rn Rm S op sf))
  else
    (do
      if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b0111010000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6)))) && ((← readReg SEE) <b 7)) : Bool)
      then
        (do
          writeReg SEE 7
          let Rd := (BitVec.slice __opcode 0 5)
          let Rn := (BitVec.slice __opcode 5 5)
          let Rm := (BitVec.slice __opcode 16 5)
          let S := (BitVec.slice __opcode 29 1)
          let op := (BitVec.slice __opcode 30 1)
          let sf := (BitVec.slice __opcode 31 1)
          (decode_adcs_aarch64_instrs_integer_arithmetic_add_sub_carry Rd Rn Rm S op sf))
      else
        (do
          if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b1011010000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6)))) && ((← readReg SEE) <b 8)) : Bool)
          then
            (do
              writeReg SEE 8
              let Rd := (BitVec.slice __opcode 0 5)
              let Rn := (BitVec.slice __opcode 5 5)
              let Rm := (BitVec.slice __opcode 16 5)
              let S := (BitVec.slice __opcode 29 1)
              let op := (BitVec.slice __opcode 30 1)
              let sf := (BitVec.slice __opcode 31 1)
              (decode_sbc_aarch64_instrs_integer_arithmetic_add_sub_carry Rd Rn Rm S op sf))
          else
            (do
              if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b1111010000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6)))) && ((← readReg SEE) <b 9)) : Bool)
              then
                (do
                  writeReg SEE 9
                  let Rd := (BitVec.slice __opcode 0 5)
                  let Rn := (BitVec.slice __opcode 5 5)
                  let Rm := (BitVec.slice __opcode 16 5)
                  let S := (BitVec.slice __opcode 29 1)
                  let op := (BitVec.slice __opcode 30 1)
                  let sf := (BitVec.slice __opcode 31 1)
                  (decode_sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry Rd Rn Rm S op sf))
              else
                (do
                  if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0001011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 14)) : Bool)
                  then
                    (do
                      writeReg SEE 14
                      let Rd := (BitVec.slice __opcode 0 5)
                      let Rn := (BitVec.slice __opcode 5 5)
                      let imm6 := (BitVec.slice __opcode 10 6)
                      let Rm := (BitVec.slice __opcode 16 5)
                      let shift := (BitVec.slice __opcode 22 2)
                      let S := (BitVec.slice __opcode 29 1)
                      let op := (BitVec.slice __opcode 30 1)
                      let sf := (BitVec.slice __opcode 31 1)
                      (decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm shift S op sf))
                  else
                    (do
                      if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0101011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 15)) : Bool)
                      then
                        (do
                          writeReg SEE 15
                          let Rd := (BitVec.slice __opcode 0 5)
                          let Rn := (BitVec.slice __opcode 5 5)
                          let imm6 := (BitVec.slice __opcode 10 6)
                          let Rm := (BitVec.slice __opcode 16 5)
                          let shift := (BitVec.slice __opcode 22 2)
                          let S := (BitVec.slice __opcode 29 1)
                          let op := (BitVec.slice __opcode 30 1)
                          let sf := (BitVec.slice __opcode 31 1)
                          (decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm shift S op sf))
                      else
                        (do
                          if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b1001011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 16)) : Bool)
                          then
                            (do
                              writeReg SEE 16
                              let Rd := (BitVec.slice __opcode 0 5)
                              let Rn := (BitVec.slice __opcode 5 5)
                              let imm6 := (BitVec.slice __opcode 10 6)
                              let Rm := (BitVec.slice __opcode 16 5)
                              let shift := (BitVec.slice __opcode 22 2)
                              let S := (BitVec.slice __opcode 29 1)
                              let op := (BitVec.slice __opcode 30 1)
                              let sf := (BitVec.slice __opcode 31 1)
                              (decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm shift S op sf))
                          else
                            (do
                              if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b1101011#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 17)) : Bool)
                              then
                                (do
                                  writeReg SEE 17
                                  let Rd := (BitVec.slice __opcode 0 5)
                                  let Rn := (BitVec.slice __opcode 5 5)
                                  let imm6 := (BitVec.slice __opcode 10 6)
                                  let Rm := (BitVec.slice __opcode 16 5)
                                  let shift := (BitVec.slice __opcode 22 2)
                                  let S := (BitVec.slice __opcode 29 1)
                                  let op := (BitVec.slice __opcode 30 1)
                                  let sf := (BitVec.slice __opcode 31 1)
                                  (decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm shift S op sf))
                              else
                                (do
                                  if ((((Sail.BitVec.extractLsb __opcode 30 21) == (0b0001011001#10 : (BitVec 10))) && ((← readReg SEE) <b 22)) : Bool)
                                  then
                                    (do
                                      writeReg SEE 22
                                      let Rd := (BitVec.slice __opcode 0 5)
                                      let Rn := (BitVec.slice __opcode 5 5)
                                      let imm3 := (BitVec.slice __opcode 10 3)
                                      let option_name := (BitVec.slice __opcode 13 3)
                                      let Rm := (BitVec.slice __opcode 16 5)
                                      let S := (BitVec.slice __opcode 29 1)
                                      let op := (BitVec.slice __opcode 30 1)
                                      let sf := (BitVec.slice __opcode 31 1)
                                      (decode_add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg Rd Rn imm3 option_name Rm S op sf))
                                  else
                                    (do
                                      if ((((Sail.BitVec.extractLsb __opcode 30 21) == (0b1001011001#10 : (BitVec 10))) && ((← readReg SEE) <b 24)) : Bool)
                                      then
                                        (do
                                          writeReg SEE 24
                                          let Rd := (BitVec.slice __opcode 0 5)
                                          let Rn := (BitVec.slice __opcode 5 5)
                                          let imm3 := (BitVec.slice __opcode 10 3)
                                          let option_name := (BitVec.slice __opcode 13 3)
                                          let Rm := (BitVec.slice __opcode 16 5)
                                          let S := (BitVec.slice __opcode 29 1)
                                          let op := (BitVec.slice __opcode 30 1)
                                          let sf := (BitVec.slice __opcode 31 1)
                                          (decode_sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg Rd Rn imm3 option_name Rm S op sf))
                                      else
                                        (do
                                          if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0001010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 48)) : Bool)
                                          then
                                            (do
                                              writeReg SEE 48
                                              let Rd := (BitVec.slice __opcode 0 5)
                                              let Rn := (BitVec.slice __opcode 5 5)
                                              let imm6 := (BitVec.slice __opcode 10 6)
                                              let Rm := (BitVec.slice __opcode 16 5)
                                              let N := (BitVec.slice __opcode 21 1)
                                              let shift := (BitVec.slice __opcode 22 2)
                                              let opc := (BitVec.slice __opcode 29 2)
                                              let sf := (BitVec.slice __opcode 31 1)
                                              (decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
                                          else
                                            (do
                                              if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b1101010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 49)) : Bool)
                                              then
                                                (do
                                                  writeReg SEE 49
                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                  let imm6 := (BitVec.slice __opcode 10 6)
                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                  let N := (BitVec.slice __opcode 21 1)
                                                  let shift := (BitVec.slice __opcode 22 2)
                                                  let opc := (BitVec.slice __opcode 29 2)
                                                  let sf := (BitVec.slice __opcode 31 1)
                                                  (decode_ands_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
                                              else
                                                (do
                                                  if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0001010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1)))) && ((← readReg SEE) <b 50)) : Bool)
                                                  then
                                                    (do
                                                      writeReg SEE 50
                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                      let imm6 := (BitVec.slice __opcode 10 6)
                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                      let N := (BitVec.slice __opcode 21 1)
                                                      let shift := (BitVec.slice __opcode 22 2)
                                                      let opc := (BitVec.slice __opcode 29 2)
                                                      let sf := (BitVec.slice __opcode 31 1)
                                                      (decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
                                                  else
                                                    (do
                                                      if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b1001010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 53)) : Bool)
                                                      then
                                                        (do
                                                          writeReg SEE 53
                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                          let imm6 := (BitVec.slice __opcode 10 6)
                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                          let N := (BitVec.slice __opcode 21 1)
                                                          let shift := (BitVec.slice __opcode 22 2)
                                                          let opc := (BitVec.slice __opcode 29 2)
                                                          let sf := (BitVec.slice __opcode 31 1)
                                                          (decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
                                                      else
                                                        (do
                                                          if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0101010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1)))) && ((← readReg SEE) <b 54)) : Bool)
                                                          then
                                                            (do
                                                              writeReg SEE 54
                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                              let imm6 := (BitVec.slice __opcode 10 6)
                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                              let N := (BitVec.slice __opcode 21 1)
                                                              let shift := (BitVec.slice __opcode 22 2)
                                                              let opc := (BitVec.slice __opcode 29 2)
                                                              let sf := (BitVec.slice __opcode 31 1)
                                                              (decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
                                                          else
                                                            (do
                                                              if (((((Sail.BitVec.extractLsb __opcode 30 24) == (0b0101010#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 55)) : Bool)
                                                              then
                                                                (do
                                                                  writeReg SEE 55
                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                  let imm6 := (BitVec.slice __opcode 10 6)
                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                  let N := (BitVec.slice __opcode 21 1)
                                                                  let shift := (BitVec.slice __opcode 22 2)
                                                                  let opc := (BitVec.slice __opcode 29 2)
                                                                  let sf := (BitVec.slice __opcode 31 1)
                                                                  (decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg Rd Rn imm6 Rm N shift opc sf))
                                                              else
                                                                (do
                                                                  if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001000#6 : (BitVec 6)))) && ((← readReg SEE) <b 57)) : Bool)
                                                                  then
                                                                    (do
                                                                      writeReg SEE 57
                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                      let op2 := (BitVec.slice __opcode 10 2)
                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                      let sf := (BitVec.slice __opcode 31 1)
                                                                      (decode_lslv_aarch64_instrs_integer_shift_variable Rd Rn op2 Rm sf))
                                                                  else
                                                                    (do
                                                                      if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010110#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001001#6 : (BitVec 6)))) && ((← readReg SEE) <b 58)) : Bool)
                                                                      then
                                                                        (do
                                                                          writeReg SEE 58
                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                          let op2 := (BitVec.slice __opcode 10 2)
                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                          let sf := (BitVec.slice __opcode 31 1)
                                                                          (decode_lsrv_aarch64_instrs_integer_shift_variable Rd Rn op2 Rm sf))
                                                                      else
                                                                        (do
                                                                          if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b1111010010#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 4 4) == (0#1 : (BitVec 1))))) && ((← readReg SEE) <b 120)) : Bool)
                                                                          then
                                                                            (do
                                                                              writeReg SEE 120
                                                                              let nzcv := (BitVec.slice __opcode 0 4)
                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                              let cond := (BitVec.slice __opcode 12 4)
                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                              let op := (BitVec.slice __opcode 30 1)
                                                                              let sf := (BitVec.slice __opcode 31 1)
                                                                              (decode_ccmp_reg_aarch64_instrs_integer_conditional_compare_register nzcv Rn cond Rm op sf))
                                                                          else
                                                                            (do
                                                                              if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b1111010010#10 : (BitVec 10))) && (((Sail.BitVec.extractLsb __opcode 11 10) == (0b10#2 : (BitVec 2))) && ((Sail.BitVec.extractLsb __opcode 4 4) == (0#1 : (BitVec 1))))) && ((← readReg SEE) <b 122)) : Bool)
                                                                              then
                                                                                (do
                                                                                  writeReg SEE 122
                                                                                  let nzcv := (BitVec.slice __opcode 0 4)
                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                  let cond := (BitVec.slice __opcode 12 4)
                                                                                  let imm5 := (BitVec.slice __opcode 16 5)
                                                                                  let op := (BitVec.slice __opcode 30 1)
                                                                                  let sf := (BitVec.slice __opcode 31 1)
                                                                                  (decode_ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate nzcv Rn cond imm5 op sf))
                                                                              else
                                                                                (do
                                                                                  if ((((Sail.BitVec.extractLsb __opcode 30 10) == (0b101101011000000000100#21 : (BitVec 21))) && ((← readReg SEE) <b 128)) : Bool)
                                                                                  then
                                                                                    (do
                                                                                      writeReg SEE 128
                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                      let op := (BitVec.slice __opcode 10 1)
                                                                                      let sf := (BitVec.slice __opcode 31 1)
                                                                                      (decode_clz_int_aarch64_instrs_integer_arithmetic_cnt Rd Rn op sf))
                                                                                  else
                                                                                    (do
                                                                                      if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010100#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2)))) && ((← readReg SEE) <b 187)) : Bool)
                                                                                      then
                                                                                        (do
                                                                                          writeReg SEE 187
                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                          let o2 := (BitVec.slice __opcode 10 1)
                                                                                          let cond := (BitVec.slice __opcode 12 4)
                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                          let op := (BitVec.slice __opcode 30 1)
                                                                                          let sf := (BitVec.slice __opcode 31 1)
                                                                                          (decode_csel_aarch64_instrs_integer_conditional_select Rd Rn o2 cond Rm op sf))
                                                                                      else
                                                                                        (do
                                                                                          if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011010100#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2)))) && ((← readReg SEE) <b 188)) : Bool)
                                                                                          then
                                                                                            (do
                                                                                              writeReg SEE 188
                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                              let o2 := (BitVec.slice __opcode 10 1)
                                                                                              let cond := (BitVec.slice __opcode 12 4)
                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                              let op := (BitVec.slice __opcode 30 1)
                                                                                              let sf := (BitVec.slice __opcode 31 1)
                                                                                              (decode_csinc_aarch64_instrs_integer_conditional_select Rd Rn o2 cond Rm op sf))
                                                                                          else
                                                                                            (do
                                                                                              if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b1011010100#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b00#2 : (BitVec 2)))) && ((← readReg SEE) <b 189)) : Bool)
                                                                                              then
                                                                                                (do
                                                                                                  writeReg SEE 189
                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                  let o2 := (BitVec.slice __opcode 10 1)
                                                                                                  let cond := (BitVec.slice __opcode 12 4)
                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                  let op := (BitVec.slice __opcode 30 1)
                                                                                                  let sf := (BitVec.slice __opcode 31 1)
                                                                                                  (decode_csinv_aarch64_instrs_integer_conditional_select Rd Rn o2 cond Rm op sf))
                                                                                              else
                                                                                                (do
                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b1011010100#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2)))) && ((← readReg SEE) <b 190)) : Bool)
                                                                                                  then
                                                                                                    (do
                                                                                                      writeReg SEE 190
                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                      let o2 := (BitVec.slice __opcode 10 1)
                                                                                                      let cond := (BitVec.slice __opcode 12 4)
                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                      let op := (BitVec.slice __opcode 30 1)
                                                                                                      let sf := (BitVec.slice __opcode 31 1)
                                                                                                      (decode_csneg_aarch64_instrs_integer_conditional_select Rd Rn o2 cond Rm op sf))
                                                                                                  else
                                                                                                    (do
                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 30 21) == (0b0011011000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 690)) : Bool)
                                                                                                      then
                                                                                                        (do
                                                                                                          writeReg SEE 690
                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                          let Ra := (BitVec.slice __opcode 10 5)
                                                                                                          let o0 := (BitVec.slice __opcode 15 1)
                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                          let sf := (BitVec.slice __opcode 31 1)
                                                                                                          (decode_madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub Rd Rn Ra o0 Rm sf))
                                                                                                      else
                                                                                                        (do
                                                                                                          if ((((Sail.BitVec.extractLsb __opcode 30 11) == (0xB5801#20 : (BitVec 20))) && ((← readReg SEE) <b 736)) : Bool)
                                                                                                          then
                                                                                                            (do
                                                                                                              writeReg SEE 736
                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                              let opc := (BitVec.slice __opcode 10 2)
                                                                                                              let sf := (BitVec.slice __opcode 31 1)
                                                                                                              (decode_rev_aarch64_instrs_integer_arithmetic_rev Rd Rn opc sf))
                                                                                                          else
                                                                                                            (do
                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011011101#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 830)) : Bool)
                                                                                                              then
                                                                                                                (do
                                                                                                                  writeReg SEE 830
                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                  let Ra := (BitVec.slice __opcode 10 5)
                                                                                                                  let o0 := (BitVec.slice __opcode 15 1)
                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                  let U := (BitVec.slice __opcode 23 1)
                                                                                                                  (decode_umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 Rd Rn Ra o0 Rm U))
                                                                                                              else
                                                                                                                (do
                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b10011011110#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011111#6 : (BitVec 6)))) && ((← readReg SEE) <b 862)) : Bool)
                                                                                                                  then
                                                                                                                    (do
                                                                                                                      writeReg SEE 862
                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                      let Ra := (BitVec.slice __opcode 10 5)
                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                      let U := (BitVec.slice __opcode 23 1)
                                                                                                                      if (((((((BitVec.join1 [(BitVec.access __opcode 10)]) != 1#1) || ((BitVec.join1 [(BitVec.access __opcode 11)]) != 1#1)) || ((BitVec.join1 [(BitVec.access __opcode 12)]) != 1#1)) || ((BitVec.join1 [(BitVec.access __opcode 13)]) != 1#1)) || ((BitVec.join1 [(BitVec.access __opcode 14)]) != 1#1)) : Bool)
                                                                                                                      then sailThrow ((Error_ConstrainedUnpredictable ()))
                                                                                                                      else (decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi Rd Rn Ra Rm U))
                                                                                                                  else sailThrow ((Error_Undefined ()))))))))))))))))))))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64_DataProcFPSIMD (pc : Int) (__opcode : (BitVec 32)) : SailM Unit := do
  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))))) && ((← readReg SEE) <b 11)) : Bool)
  then
    (do
      writeReg SEE 11
      let Rd := (BitVec.slice __opcode 0 5)
      let Rn := (BitVec.slice __opcode 5 5)
      let Rm := (BitVec.slice __opcode 16 5)
      let size := (BitVec.slice __opcode 22 2)
      let U := (BitVec.slice __opcode 29 1)
      let Q := (BitVec.slice __opcode 30 1)
      (decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd Rd Rn Rm size U Q))
  else
    (do
      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))))) && ((← readReg SEE) <b 13)) : Bool)
      then
        (do
          writeReg SEE 13
          let Rd := (BitVec.slice __opcode 0 5)
          let Rn := (BitVec.slice __opcode 5 5)
          let Rm := (BitVec.slice __opcode 16 5)
          let size := (BitVec.slice __opcode 22 2)
          let U := (BitVec.slice __opcode 29 1)
          let Q := (BitVec.slice __opcode 30 1)
          (decode_sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd Rd Rn Rm size U Q))
      else
        (do
          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011000#6 : (BitVec 6)))))) && ((← readReg SEE) <b 30)) : Bool)
          then
            (do
              writeReg SEE 30
              let Rd := (BitVec.slice __opcode 0 5)
              let Rn := (BitVec.slice __opcode 5 5)
              let o1 := (BitVec.slice __opcode 13 1)
              let Rm := (BitVec.slice __opcode 16 5)
              let size := (BitVec.slice __opcode 22 2)
              let U := (BitVec.slice __opcode 29 1)
              let Q := (BitVec.slice __opcode 30 1)
              (decode_subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow Rd Rn o1 Rm size U Q))
          else
            (do
              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC6E#12 : (BitVec 12))))) && ((← readReg SEE) <b 33)) : Bool)
              then
                (do
                  writeReg SEE 33
                  let Rd := (BitVec.slice __opcode 0 5)
                  let Rn := (BitVec.slice __opcode 5 5)
                  let size := (BitVec.slice __opcode 22 2)
                  let Q := (BitVec.slice __opcode 30 1)
                  (decode_addv_advsimd_aarch64_instrs_vector_reduce_add_simd Rd Rn size Q))
              else
                (do
                  if ((((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100111000101000010110#22 : (BitVec 22))) && ((← readReg SEE) <b 36)) : Bool)
                  then
                    (do
                      writeReg SEE 36
                      let Rd := (BitVec.slice __opcode 0 5)
                      let Rn := (BitVec.slice __opcode 5 5)
                      let D := (BitVec.slice __opcode 12 1)
                      (decode_aesd_advsimd_aarch64_instrs_vector_crypto_aes_round Rd Rn D))
                  else
                    (do
                      if ((((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100111000101000010010#22 : (BitVec 22))) && ((← readReg SEE) <b 37)) : Bool)
                      then
                        (do
                          writeReg SEE 37
                          let Rd := (BitVec.slice __opcode 0 5)
                          let Rn := (BitVec.slice __opcode 5 5)
                          let D := (BitVec.slice __opcode 12 1)
                          (decode_aese_advsimd_aarch64_instrs_vector_crypto_aes_round Rd Rn D))
                      else
                        (do
                          if ((((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100111000101000011110#22 : (BitVec 22))) && ((← readReg SEE) <b 38)) : Bool)
                          then
                            (do
                              writeReg SEE 38
                              let Rd := (BitVec.slice __opcode 0 5)
                              let Rn := (BitVec.slice __opcode 5 5)
                              let D := (BitVec.slice __opcode 12 1)
                              (decode_aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix Rd Rn D))
                          else
                            (do
                              if ((((Sail.BitVec.extractLsb __opcode 31 10) == (0b0100111000101000011010#22 : (BitVec 22))) && ((← readReg SEE) <b 39)) : Bool)
                              then
                                (do
                                  writeReg SEE 39
                                  let Rd := (BitVec.slice __opcode 0 5)
                                  let Rn := (BitVec.slice __opcode 5 5)
                                  let D := (BitVec.slice __opcode 12 1)
                                  (decode_aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix Rd Rn D))
                              else
                                (do
                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) && ((← readReg SEE) <b 44)) : Bool)
                                  then
                                    (do
                                      writeReg SEE 44
                                      let Rd := (BitVec.slice __opcode 0 5)
                                      let Rn := (BitVec.slice __opcode 5 5)
                                      let Rm := (BitVec.slice __opcode 16 5)
                                      let size := (BitVec.slice __opcode 22 2)
                                      let Q := (BitVec.slice __opcode 30 1)
                                      (decode_and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr Rd Rn Rm size Q))
                                  else
                                    (do
                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110011#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) && ((← readReg SEE) <b 45)) : Bool)
                                      then
                                        (do
                                          writeReg SEE 45
                                          let Rd := (BitVec.slice __opcode 0 5)
                                          let Rn := (BitVec.slice __opcode 5 5)
                                          let Rm := (BitVec.slice __opcode 16 5)
                                          let size := (BitVec.slice __opcode 22 2)
                                          let Q := (BitVec.slice __opcode 30 1)
                                          (decode_bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr Rd Rn Rm size Q))
                                      else
                                        (do
                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110111#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) && ((← readReg SEE) <b 46)) : Bool)
                                          then
                                            (do
                                              writeReg SEE 46
                                              let Rd := (BitVec.slice __opcode 0 5)
                                              let Rn := (BitVec.slice __opcode 5 5)
                                              let Rm := (BitVec.slice __opcode 16 5)
                                              let size := (BitVec.slice __opcode 22 2)
                                              let Q := (BitVec.slice __opcode 30 1)
                                              (decode_orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr Rd Rn Rm size Q))
                                          else
                                            (do
                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) && ((← readReg SEE) <b 47)) : Bool)
                                              then
                                                (do
                                                  writeReg SEE 47
                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                  let size := (BitVec.slice __opcode 22 2)
                                                  let Q := (BitVec.slice __opcode 30 1)
                                                  (decode_orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr Rd Rn Rm size Q))
                                              else
                                                (do
                                                  if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110001#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 71)) : Bool)
                                                  then
                                                    (do
                                                      writeReg SEE 71
                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                      let Ra := (BitVec.slice __opcode 10 5)
                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                      (decode_bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax Rd Rn Ra Rm))
                                                  else
                                                    (do
                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 28 19) == (0b0111100000#10 : (BitVec 10))) && ((Sail.BitVec.extractLsb __opcode 11 10) == (0b01#2 : (BitVec 2))))) && ((← readReg SEE) <b 83)) : Bool)
                                                      then
                                                        (do
                                                          writeReg SEE 83
                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                          let h := (BitVec.slice __opcode 5 1)
                                                          let g := (BitVec.slice __opcode 6 1)
                                                          let f := (BitVec.slice __opcode 7 1)
                                                          let e := (BitVec.slice __opcode 8 1)
                                                          let d := (BitVec.slice __opcode 9 1)
                                                          let cmode := (BitVec.slice __opcode 12 4)
                                                          let c := (BitVec.slice __opcode 16 1)
                                                          let b := (BitVec.slice __opcode 17 1)
                                                          let a := (BitVec.slice __opcode 18 1)
                                                          let op := (BitVec.slice __opcode 29 1)
                                                          let Q := (BitVec.slice __opcode 30 1)
                                                          (decode_movi_advsimd_aarch64_instrs_vector_logical Rd h g f e d cmode c b a op Q))
                                                      else
                                                        (do
                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110111#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) && ((← readReg SEE) <b 86)) : Bool)
                                                          then
                                                            (do
                                                              writeReg SEE 86
                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                              let opc2 := (BitVec.slice __opcode 22 2)
                                                              let Q := (BitVec.slice __opcode 30 1)
                                                              (decode_bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor Rd Rn Rm opc2 Q))
                                                          else
                                                            (do
                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110101#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) && ((← readReg SEE) <b 87)) : Bool)
                                                              then
                                                                (do
                                                                  writeReg SEE 87
                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                  let opc2 := (BitVec.slice __opcode 22 2)
                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                  (decode_bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor Rd Rn Rm opc2 Q))
                                                              else
                                                                (do
                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110011#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) && ((← readReg SEE) <b 88)) : Bool)
                                                                  then
                                                                    (do
                                                                      writeReg SEE 88
                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                      let opc2 := (BitVec.slice __opcode 22 2)
                                                                      let Q := (BitVec.slice __opcode 30 1)
                                                                      (decode_bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor Rd Rn Rm opc2 Q))
                                                                  else
                                                                    (do
                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110001#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6))))) && ((← readReg SEE) <b 89)) : Bool)
                                                                      then
                                                                        (do
                                                                          writeReg SEE 89
                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                          let opc2 := (BitVec.slice __opcode 22 2)
                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                          (decode_eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor Rd Rn Rm opc2 Q))
                                                                      else
                                                                        (do
                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100011#6 : (BitVec 6)))))) && ((← readReg SEE) <b 138)) : Bool)
                                                                          then
                                                                            (do
                                                                              writeReg SEE 138
                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                              let size := (BitVec.slice __opcode 22 2)
                                                                              let U := (BitVec.slice __opcode 29 1)
                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                              (decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd Rd Rn Rm size U Q))
                                                                          else
                                                                            (do
                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001101#6 : (BitVec 6)))))) && ((← readReg SEE) <b 146)) : Bool)
                                                                              then
                                                                                (do
                                                                                  writeReg SEE 146
                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                  let eq := (BitVec.slice __opcode 11 1)
                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                  let size := (BitVec.slice __opcode 22 2)
                                                                                  let U := (BitVec.slice __opcode 29 1)
                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                  (decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd Rd Rn eq Rm size U Q))
                                                                              else
                                                                                (do
                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001111#6 : (BitVec 6)))))) && ((← readReg SEE) <b 148)) : Bool)
                                                                                  then
                                                                                    (do
                                                                                      writeReg SEE 148
                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                      let eq := (BitVec.slice __opcode 11 1)
                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                      let size := (BitVec.slice __opcode 22 2)
                                                                                      let U := (BitVec.slice __opcode 29 1)
                                                                                      let Q := (BitVec.slice __opcode 30 1)
                                                                                      (decode_cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd Rd Rn eq Rm size U Q))
                                                                                  else
                                                                                    (do
                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6)))) && ((← readReg SEE) <b 199)) : Bool)
                                                                                      then
                                                                                        (do
                                                                                          writeReg SEE 199
                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                          let imm5 := (BitVec.slice __opcode 16 5)
                                                                                          (decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd Rd Rn imm5))
                                                                                      else
                                                                                        (do
                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6))))) && ((← readReg SEE) <b 200)) : Bool)
                                                                                          then
                                                                                            (do
                                                                                              writeReg SEE 200
                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                              let imm5 := (BitVec.slice __opcode 16 5)
                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                              (decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd Rd Rn imm5 Q))
                                                                                          else
                                                                                            (do
                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000011#6 : (BitVec 6))))) && ((← readReg SEE) <b 201)) : Bool)
                                                                                              then
                                                                                                (do
                                                                                                  writeReg SEE 201
                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                  let imm5 := (BitVec.slice __opcode 16 5)
                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                  (decode_dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup Rd Rn imm5 Q))
                                                                                              else
                                                                                                (do
                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1)))) && ((← readReg SEE) <b 202)) : Bool)
                                                                                                  then
                                                                                                    (do
                                                                                                      writeReg SEE 202
                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                      let Ra := (BitVec.slice __opcode 10 5)
                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                      (decode_eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3 Rd Rn Ra Rm))
                                                                                                  else
                                                                                                    (do
                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b101110000#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) && ((← readReg SEE) <b 205)) : Bool)
                                                                                                      then
                                                                                                        (do
                                                                                                          writeReg SEE 205
                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                          let imm4 := (BitVec.slice __opcode 11 4)
                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                          (decode_ext_advsimd_aarch64_instrs_vector_transfer_vector_extract Rd Rn imm4 Rm Q))
                                                                                                      else
                                                                                                        (do
                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01101110000#11 : (BitVec 11))) && (((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (1#1 : (BitVec 1))))) && ((← readReg SEE) <b 480)) : Bool)
                                                                                                          then
                                                                                                            (do
                                                                                                              writeReg SEE 480
                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                              let imm4 := (BitVec.slice __opcode 11 4)
                                                                                                              let imm5 := (BitVec.slice __opcode 16 5)
                                                                                                              (decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert Rd Rn imm4 imm5))
                                                                                                          else
                                                                                                            (do
                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01001110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000111#6 : (BitVec 6)))) && ((← readReg SEE) <b 481)) : Bool)
                                                                                                              then
                                                                                                                (do
                                                                                                                  writeReg SEE 481
                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                  let imm5 := (BitVec.slice __opcode 16 5)
                                                                                                                  (decode_ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert Rd Rn imm5))
                                                                                                              else
                                                                                                                (do
                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100101#6 : (BitVec 6)))))) && ((← readReg SEE) <b 692)) : Bool)
                                                                                                                  then
                                                                                                                    (do
                                                                                                                      writeReg SEE 692
                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                      let size := (BitVec.slice __opcode 22 2)
                                                                                                                      let U := (BitVec.slice __opcode 29 1)
                                                                                                                      let Q := (BitVec.slice __opcode 30 1)
                                                                                                                      (decode_mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum Rd Rn Rm size U Q))
                                                                                                                  else
                                                                                                                    (do
                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100101#6 : (BitVec 6)))))) && ((← readReg SEE) <b 693)) : Bool)
                                                                                                                      then
                                                                                                                        (do
                                                                                                                          writeReg SEE 693
                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                          let size := (BitVec.slice __opcode 22 2)
                                                                                                                          let U := (BitVec.slice __opcode 29 1)
                                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                                          (decode_mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum Rd Rn Rm size U Q))
                                                                                                                      else
                                                                                                                        (do
                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x0#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) && ((← readReg SEE) <b 694)) : Bool)
                                                                                                                          then
                                                                                                                            (do
                                                                                                                              writeReg SEE 694
                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                              let H := (BitVec.slice __opcode 11 1)
                                                                                                                              let o2 := (BitVec.slice __opcode 14 1)
                                                                                                                              let Rm := (BitVec.slice __opcode 16 4)
                                                                                                                              let M := (BitVec.slice __opcode 20 1)
                                                                                                                              let L := (BitVec.slice __opcode 21 1)
                                                                                                                              let size := (BitVec.slice __opcode 22 2)
                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                              (decode_mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int Rd Rn H o2 Rm M L size Q))
                                                                                                                          else
                                                                                                                            (do
                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x4#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) && ((← readReg SEE) <b 695)) : Bool)
                                                                                                                              then
                                                                                                                                (do
                                                                                                                                  writeReg SEE 695
                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                  let H := (BitVec.slice __opcode 11 1)
                                                                                                                                  let o2 := (BitVec.slice __opcode 14 1)
                                                                                                                                  let Rm := (BitVec.slice __opcode 16 4)
                                                                                                                                  let M := (BitVec.slice __opcode 20 1)
                                                                                                                                  let L := (BitVec.slice __opcode 21 1)
                                                                                                                                  let size := (BitVec.slice __opcode 22 2)
                                                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                  (decode_mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int Rd Rn H o2 Rm M L size Q))
                                                                                                                              else
                                                                                                                                (do
                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100111#6 : (BitVec 6)))))) && ((← readReg SEE) <b 704)) : Bool)
                                                                                                                                  then
                                                                                                                                    (do
                                                                                                                                      writeReg SEE 704
                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                      let size := (BitVec.slice __opcode 22 2)
                                                                                                                                      let U := (BitVec.slice __opcode 29 1)
                                                                                                                                      let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                      (decode_mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product Rd Rn Rm size U Q))
                                                                                                                                  else
                                                                                                                                    (do
                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0x8#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) && ((← readReg SEE) <b 706)) : Bool)
                                                                                                                                      then
                                                                                                                                        (do
                                                                                                                                          writeReg SEE 706
                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                          let H := (BitVec.slice __opcode 11 1)
                                                                                                                                          let Rm := (BitVec.slice __opcode 16 4)
                                                                                                                                          let M := (BitVec.slice __opcode 20 1)
                                                                                                                                          let L := (BitVec.slice __opcode 21 1)
                                                                                                                                          let size := (BitVec.slice __opcode 22 2)
                                                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                          (decode_mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int Rd Rn H Rm M L size Q))
                                                                                                                                      else
                                                                                                                                        (do
                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 29 10) == (0xB8816#20 : (BitVec 20)))) && ((← readReg SEE) <b 707)) : Bool)
                                                                                                                                          then
                                                                                                                                            (do
                                                                                                                                              writeReg SEE 707
                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                              (decode_not_advsimd_aarch64_instrs_vector_arithmetic_unary_not Rd Rn Q))
                                                                                                                                          else
                                                                                                                                            (do
                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b111000#6 : (BitVec 6)))))) && ((← readReg SEE) <b 715)) : Bool)
                                                                                                                                              then
                                                                                                                                                (do
                                                                                                                                                  writeReg SEE 715
                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                  let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                  (decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly Rd Rn Rm size Q))
                                                                                                                                              else
                                                                                                                                                (do
                                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100011#6 : (BitVec 6)))) && ((← readReg SEE) <b 717)) : Bool)
                                                                                                                                                  then
                                                                                                                                                    (do
                                                                                                                                                      writeReg SEE 717
                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                      (decode_rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1 Rd Rn Rm))
                                                                                                                                                  else
                                                                                                                                                    (do
                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x802#12 : (BitVec 12))))) && ((← readReg SEE) <b 740)) : Bool)
                                                                                                                                                      then
                                                                                                                                                        (do
                                                                                                                                                          writeReg SEE 740
                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                          let o0 := (BitVec.slice __opcode 12 1)
                                                                                                                                                          let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                          let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                          (decode_rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev Rd Rn o0 size U Q))
                                                                                                                                                      else
                                                                                                                                                        (do
                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0x802#12 : (BitVec 12))))) && ((← readReg SEE) <b 741)) : Bool)
                                                                                                                                                          then
                                                                                                                                                            (do
                                                                                                                                                              writeReg SEE 741
                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                              let o0 := (BitVec.slice __opcode 12 1)
                                                                                                                                                              let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                              let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                              (decode_rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev Rd Rn o0 size U Q))
                                                                                                                                                          else
                                                                                                                                                            (do
                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && ((Sail.BitVec.extractLsb __opcode 21 10) == (0xC0E#12 : (BitVec 12))))) && ((← readReg SEE) <b 763)) : Bool)
                                                                                                                                                              then
                                                                                                                                                                (do
                                                                                                                                                                  writeReg SEE 763
                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                  let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                  let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                  (decode_uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long Rd Rn size U Q))
                                                                                                                                                              else
                                                                                                                                                                (do
                                                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000000#6 : (BitVec 6)))) && ((← readReg SEE) <b 796)) : Bool)
                                                                                                                                                                  then
                                                                                                                                                                    (do
                                                                                                                                                                      writeReg SEE 796
                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                      (decode_sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose Rd Rn Rm))
                                                                                                                                                                  else
                                                                                                                                                                    (do
                                                                                                                                                                      if ((((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111000101000000010#22 : (BitVec 22))) && ((← readReg SEE) <b 797)) : Bool)
                                                                                                                                                                      then
                                                                                                                                                                        (do
                                                                                                                                                                          writeReg SEE 797
                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                          (decode_sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash Rd Rn))
                                                                                                                                                                      else
                                                                                                                                                                        (do
                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001000#6 : (BitVec 6)))) && ((← readReg SEE) <b 798)) : Bool)
                                                                                                                                                                          then
                                                                                                                                                                            (do
                                                                                                                                                                              writeReg SEE 798
                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                              (decode_sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority Rd Rn Rm))
                                                                                                                                                                          else
                                                                                                                                                                            (do
                                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000100#6 : (BitVec 6)))) && ((← readReg SEE) <b 799)) : Bool)
                                                                                                                                                                              then
                                                                                                                                                                                (do
                                                                                                                                                                                  writeReg SEE 799
                                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                  (decode_sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity Rd Rn Rm))
                                                                                                                                                                              else
                                                                                                                                                                                (do
                                                                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001100#6 : (BitVec 6)))) && ((← readReg SEE) <b 800)) : Bool)
                                                                                                                                                                                  then
                                                                                                                                                                                    (do
                                                                                                                                                                                      writeReg SEE 800
                                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                      (decode_sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 Rd Rn Rm))
                                                                                                                                                                                  else
                                                                                                                                                                                    (do
                                                                                                                                                                                      if ((((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111000101000000110#22 : (BitVec 22))) && ((← readReg SEE) <b 801)) : Bool)
                                                                                                                                                                                      then
                                                                                                                                                                                        (do
                                                                                                                                                                                          writeReg SEE 801
                                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                          (decode_sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 Rd Rn))
                                                                                                                                                                                      else
                                                                                                                                                                                        (do
                                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010000#6 : (BitVec 6)))) && ((← readReg SEE) <b 802)) : Bool)
                                                                                                                                                                                          then
                                                                                                                                                                                            (do
                                                                                                                                                                                              writeReg SEE 802
                                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                              let P := (BitVec.slice __opcode 12 1)
                                                                                                                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                              (decode_sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash Rd Rn P Rm))
                                                                                                                                                                                          else
                                                                                                                                                                                            (do
                                                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010100#6 : (BitVec 6)))) && ((← readReg SEE) <b 803)) : Bool)
                                                                                                                                                                                              then
                                                                                                                                                                                                (do
                                                                                                                                                                                                  writeReg SEE 803
                                                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                  let P := (BitVec.slice __opcode 12 1)
                                                                                                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                  (decode_sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash Rd Rn P Rm))
                                                                                                                                                                                              else
                                                                                                                                                                                                (do
                                                                                                                                                                                                  if ((((Sail.BitVec.extractLsb __opcode 31 10) == (0b0101111000101000001010#22 : (BitVec 22))) && ((← readReg SEE) <b 804)) : Bool)
                                                                                                                                                                                                  then
                                                                                                                                                                                                    (do
                                                                                                                                                                                                      writeReg SEE 804
                                                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                      (decode_sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 Rd Rn))
                                                                                                                                                                                                  else
                                                                                                                                                                                                    (do
                                                                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b01011110000#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011000#6 : (BitVec 6)))) && ((← readReg SEE) <b 805)) : Bool)
                                                                                                                                                                                                      then
                                                                                                                                                                                                        (do
                                                                                                                                                                                                          writeReg SEE 805
                                                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                          (decode_sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 Rd Rn Rm))
                                                                                                                                                                                                      else
                                                                                                                                                                                                        (do
                                                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100000#6 : (BitVec 6)))) && ((← readReg SEE) <b 806)) : Bool)
                                                                                                                                                                                                          then
                                                                                                                                                                                                            (do
                                                                                                                                                                                                              writeReg SEE 806
                                                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                              (decode_sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h Rd Rn Rm))
                                                                                                                                                                                                          else
                                                                                                                                                                                                            (do
                                                                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100001#6 : (BitVec 6)))) && ((← readReg SEE) <b 807)) : Bool)
                                                                                                                                                                                                              then
                                                                                                                                                                                                                (do
                                                                                                                                                                                                                  writeReg SEE 807
                                                                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                  (decode_sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2 Rd Rn Rm))
                                                                                                                                                                                                              else
                                                                                                                                                                                                                (do
                                                                                                                                                                                                                  if ((((Sail.BitVec.extractLsb __opcode 31 10) == (0b1100111011000000100000#22 : (BitVec 22))) && ((← readReg SEE) <b 808)) : Bool)
                                                                                                                                                                                                                  then
                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                      writeReg SEE 808
                                                                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                      (decode_sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0 Rd Rn))
                                                                                                                                                                                                                  else
                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110011#11 : (BitVec 11))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100010#6 : (BitVec 6)))) && ((← readReg SEE) <b 809)) : Bool)
                                                                                                                                                                                                                      then
                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                          writeReg SEE 809
                                                                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                          (decode_sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1 Rd Rn Rm))
                                                                                                                                                                                                                      else
                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6))))) && ((← readReg SEE) <b 813)) : Bool)
                                                                                                                                                                                                                          then
                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                              writeReg SEE 813
                                                                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                              let immb := (BitVec.slice __opcode 16 3)
                                                                                                                                                                                                                              let immh := (BitVec.slice __opcode 19 4)
                                                                                                                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                              (decode_shl_advsimd_aarch64_instrs_vector_shift_left_simd Rd Rn immb immh Q))
                                                                                                                                                                                                                          else
                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010101#6 : (BitVec 6))))) && ((← readReg SEE) <b 818)) : Bool)
                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                  writeReg SEE 818
                                                                                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                  let immb := (BitVec.slice __opcode 16 3)
                                                                                                                                                                                                                                  let immh := (BitVec.slice __opcode 19 4)
                                                                                                                                                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                  (decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd Rd Rn immb immh Q))
                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011011#6 : (BitVec 6)))))) && ((← readReg SEE) <b 837)) : Bool)
                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                      writeReg SEE 837
                                                                                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                      let o1 := (BitVec.slice __opcode 11 1)
                                                                                                                                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                      let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                      let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                      let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                      (decode_umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single Rd Rn o1 Rm size U Q))
                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100000#6 : (BitVec 6)))))) && ((← readReg SEE) <b 849)) : Bool)
                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                          writeReg SEE 849
                                                                                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                          let o1 := (BitVec.slice __opcode 13 1)
                                                                                                                                                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                          let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                          let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                          (decode_smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum Rd Rn o1 Rm size U Q))
                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101000#6 : (BitVec 6)))))) && ((← readReg SEE) <b 850)) : Bool)
                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                              writeReg SEE 850
                                                                                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                              let o1 := (BitVec.slice __opcode 13 1)
                                                                                                                                                                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                              let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                              let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                              (decode_smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum Rd Rn o1 Rm size U Q))
                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b100000#6 : (BitVec 6)))))) && ((← readReg SEE) <b 851)) : Bool)
                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                  writeReg SEE 851
                                                                                                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                  let o1 := (BitVec.slice __opcode 13 1)
                                                                                                                                                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                  let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                  let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                  (decode_umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum Rd Rn o1 Rm size U Q))
                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110000#6 : (BitVec 6)))))) && ((← readReg SEE) <b 863)) : Bool)
                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                      writeReg SEE 863
                                                                                                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                      let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                      let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                                      let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                      (decode_smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product Rd Rn Rm size U Q))
                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b110000#6 : (BitVec 6)))))) && ((← readReg SEE) <b 864)) : Bool)
                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                          writeReg SEE 864
                                                                                                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                          let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                          let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                          (decode_umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product Rd Rn Rm size U Q))
                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101101#6 : (BitVec 6)))))) && ((← readReg SEE) <b 884)) : Bool)
                                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                              writeReg SEE 884
                                                                                                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                              let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                              let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                              (decode_sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd Rd Rn Rm size U Q))
                                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b101110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b101101#6 : (BitVec 6)))))) && ((← readReg SEE) <b 886)) : Bool)
                                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                  writeReg SEE 886
                                                                                                                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                  let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                                  let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                  (decode_sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd Rd Rn Rm size U Q))
                                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xC#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) && ((← readReg SEE) <b 888)) : Bool)
                                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                      writeReg SEE 888
                                                                                                                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                      let H := (BitVec.slice __opcode 11 1)
                                                                                                                                                                                                                                                                      let op := (BitVec.slice __opcode 12 1)
                                                                                                                                                                                                                                                                      let Rm := (BitVec.slice __opcode 16 4)
                                                                                                                                                                                                                                                                      let M := (BitVec.slice __opcode 20 1)
                                                                                                                                                                                                                                                                      let L := (BitVec.slice __opcode 21 1)
                                                                                                                                                                                                                                                                      let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                                      let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                      (decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd Rd Rn H op Rm M L size Q))
                                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001111#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 15 12) == (0xD#4 : (BitVec 4))) && ((Sail.BitVec.extractLsb __opcode 10 10) == (0#1 : (BitVec 1)))))) && ((← readReg SEE) <b 890)) : Bool)
                                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                                          writeReg SEE 890
                                                                                                                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                          let H := (BitVec.slice __opcode 11 1)
                                                                                                                                                                                                                                                                          let op := (BitVec.slice __opcode 12 1)
                                                                                                                                                                                                                                                                          let Rm := (BitVec.slice __opcode 16 4)
                                                                                                                                                                                                                                                                          let M := (BitVec.slice __opcode 20 1)
                                                                                                                                                                                                                                                                          let L := (BitVec.slice __opcode 21 1)
                                                                                                                                                                                                                                                                          let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                          (decode_sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd Rd Rn H op Rm M L size Q))
                                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010001#6 : (BitVec 6))))) && ((← readReg SEE) <b 950)) : Bool)
                                                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                                              writeReg SEE 950
                                                                                                                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                              let immb := (BitVec.slice __opcode 16 3)
                                                                                                                                                                                                                                                                              let immh := (BitVec.slice __opcode 19 4)
                                                                                                                                                                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                              (decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd Rd Rn immb immh Q))
                                                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b0011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6))))) && ((← readReg SEE) <b 956)) : Bool)
                                                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                                  writeReg SEE 956
                                                                                                                                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                  let o0 := (BitVec.slice __opcode 12 1)
                                                                                                                                                                                                                                                                                  let o1 := (BitVec.slice __opcode 13 1)
                                                                                                                                                                                                                                                                                  let immb := (BitVec.slice __opcode 16 3)
                                                                                                                                                                                                                                                                                  let immh := (BitVec.slice __opcode 19 4)
                                                                                                                                                                                                                                                                                  let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                  (decode_sshr_advsimd_aarch64_instrs_vector_shift_right_simd Rd Rn o0 o1 immb immh U Q))
                                                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 23) == (0b1011110#7 : (BitVec 7))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000001#6 : (BitVec 6))))) && ((← readReg SEE) <b 964)) : Bool)
                                                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                                      writeReg SEE 964
                                                                                                                                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                      let o0 := (BitVec.slice __opcode 12 1)
                                                                                                                                                                                                                                                                                      let o1 := (BitVec.slice __opcode 13 1)
                                                                                                                                                                                                                                                                                      let immb := (BitVec.slice __opcode 16 3)
                                                                                                                                                                                                                                                                                      let immh := (BitVec.slice __opcode 19 4)
                                                                                                                                                                                                                                                                                      let U := (BitVec.slice __opcode 29 1)
                                                                                                                                                                                                                                                                                      let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                      (decode_ushr_advsimd_aarch64_instrs_vector_shift_right_simd Rd Rn o0 o1 immb immh U Q))
                                                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b000#3 : (BitVec 3)))))) && ((← readReg SEE) <b 1007)) : Bool)
                                                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                                                          writeReg SEE 1007
                                                                                                                                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                          let op := (BitVec.slice __opcode 12 1)
                                                                                                                                                                                                                                                                                          let len := (BitVec.slice __opcode 13 2)
                                                                                                                                                                                                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                          (decode_tbl_advsimd_aarch64_instrs_vector_transfer_vector_table Rd Rn op len Rm Q))
                                                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && (((Sail.BitVec.extractLsb __opcode 15 15) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 12 10) == (0b100#3 : (BitVec 3)))))) && ((← readReg SEE) <b 1008)) : Bool)
                                                                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                                                              writeReg SEE 1008
                                                                                                                                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                              let op := (BitVec.slice __opcode 12 1)
                                                                                                                                                                                                                                                                                              let len := (BitVec.slice __opcode 13 2)
                                                                                                                                                                                                                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                              (decode_tbx_advsimd_aarch64_instrs_vector_transfer_vector_table Rd Rn op len Rm Q))
                                                                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001010#6 : (BitVec 6)))))) && ((← readReg SEE) <b 1013)) : Bool)
                                                                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                                                  writeReg SEE 1013
                                                                                                                                                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                                  let op := (BitVec.slice __opcode 14 1)
                                                                                                                                                                                                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                                  let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                                  (decode_trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose Rd Rn op Rm size Q))
                                                                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                                                  if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011010#6 : (BitVec 6)))))) && ((← readReg SEE) <b 1014)) : Bool)
                                                                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                                                      writeReg SEE 1014
                                                                                                                                                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                                      let op := (BitVec.slice __opcode 14 1)
                                                                                                                                                                                                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                                      let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                                                                      let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                                      (decode_trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose Rd Rn op Rm size Q))
                                                                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 21) == (0b001110000#9 : (BitVec 9))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001111#6 : (BitVec 6))))) && ((← readReg SEE) <b 1022)) : Bool)
                                                                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                                                                          writeReg SEE 1022
                                                                                                                                                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                                          let imm5 := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                                          (decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned Rd Rn imm5 Q))
                                                                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b000110#6 : (BitVec 6)))))) && ((← readReg SEE) <b 1026)) : Bool)
                                                                                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                                                                              writeReg SEE 1026
                                                                                                                                                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                                              let op := (BitVec.slice __opcode 14 1)
                                                                                                                                                                                                                                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                                              let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                                              (decode_uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip Rd Rn op Rm size Q))
                                                                                                                                                                                                                                                                                                          else
                                                                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                                                                              if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b010110#6 : (BitVec 6)))))) && ((← readReg SEE) <b 1027)) : Bool)
                                                                                                                                                                                                                                                                                                              then
                                                                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                                                                  writeReg SEE 1027
                                                                                                                                                                                                                                                                                                                  let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                                                  let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                                                  let op := (BitVec.slice __opcode 14 1)
                                                                                                                                                                                                                                                                                                                  let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                                                  let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                                                                                  let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                                                  (decode_uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip Rd Rn op Rm size Q))
                                                                                                                                                                                                                                                                                                              else
                                                                                                                                                                                                                                                                                                                (do
                                                                                                                                                                                                                                                                                                                  if ((((Sail.BitVec.extractLsb __opcode 31 21) == (0b11001110100#11 : (BitVec 11))) && ((← readReg SEE) <b 1031)) : Bool)
                                                                                                                                                                                                                                                                                                                  then
                                                                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                                                                      writeReg SEE 1031
                                                                                                                                                                                                                                                                                                                      let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                                                      let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                                                      let imm6 := (BitVec.slice __opcode 10 6)
                                                                                                                                                                                                                                                                                                                      let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                                                      (decode_xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar Rd Rn imm6 Rm))
                                                                                                                                                                                                                                                                                                                  else
                                                                                                                                                                                                                                                                                                                    (do
                                                                                                                                                                                                                                                                                                                      if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b001110#6 : (BitVec 6)))))) && ((← readReg SEE) <b 1035)) : Bool)
                                                                                                                                                                                                                                                                                                                      then
                                                                                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                                                                                          writeReg SEE 1035
                                                                                                                                                                                                                                                                                                                          let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                                                          let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                                                          let op := (BitVec.slice __opcode 14 1)
                                                                                                                                                                                                                                                                                                                          let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                                                          let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                                                                                          let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                                                          (decode_zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip Rd Rn op Rm size Q))
                                                                                                                                                                                                                                                                                                                      else
                                                                                                                                                                                                                                                                                                                        (do
                                                                                                                                                                                                                                                                                                                          if (((((Sail.BitVec.extractLsb __opcode 31 31) == (0#1 : (BitVec 1))) && (((Sail.BitVec.extractLsb __opcode 29 24) == (0b001110#6 : (BitVec 6))) && (((Sail.BitVec.extractLsb __opcode 21 21) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb __opcode 15 10) == (0b011110#6 : (BitVec 6)))))) && ((← readReg SEE) <b 1036)) : Bool)
                                                                                                                                                                                                                                                                                                                          then
                                                                                                                                                                                                                                                                                                                            (do
                                                                                                                                                                                                                                                                                                                              writeReg SEE 1036
                                                                                                                                                                                                                                                                                                                              let Rd := (BitVec.slice __opcode 0 5)
                                                                                                                                                                                                                                                                                                                              let Rn := (BitVec.slice __opcode 5 5)
                                                                                                                                                                                                                                                                                                                              let op := (BitVec.slice __opcode 14 1)
                                                                                                                                                                                                                                                                                                                              let Rm := (BitVec.slice __opcode 16 5)
                                                                                                                                                                                                                                                                                                                              let size := (BitVec.slice __opcode 22 2)
                                                                                                                                                                                                                                                                                                                              let Q := (BitVec.slice __opcode 30 1)
                                                                                                                                                                                                                                                                                                                              (decode_zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip Rd Rn op Rm size Q))
                                                                                                                                                                                                                                                                                                                          else sailThrow ((Error_Undefined ()))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Type quantifiers: pc : Int -/
def __DecodeA64 (pc : Int) (opcode : (BitVec 32)) : SailM Unit := do
  let v__0 := opcode
  if ((((Sail.BitVec.extractLsb v__0 31 31) == (0#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb v__0 28 25) == (0x0#4 : (BitVec 4)))) : Bool)
  then (__DecodeA64_Reserved pc opcode)
  else
    (do
      if ((((Sail.BitVec.extractLsb v__0 31 31) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb v__0 28 25) == (0x0#4 : (BitVec 4)))) : Bool)
      then (__DecodeA64_SME pc opcode)
      else
        (do
          if (((Sail.BitVec.extractLsb v__0 28 25) == (0x1#4 : (BitVec 4))) : Bool)
          then (__DecodeA64_Unallocated1 pc opcode)
          else
            (do
              if (((Sail.BitVec.extractLsb v__0 28 25) == (0x2#4 : (BitVec 4))) : Bool)
              then (__DecodeA64_SVE pc opcode)
              else
                (do
                  if (((Sail.BitVec.extractLsb v__0 28 25) == (0x3#4 : (BitVec 4))) : Bool)
                  then (__DecodeA64_Unallocated2 pc opcode)
                  else
                    (do
                      if (((Sail.BitVec.extractLsb v__0 28 26) == (0b100#3 : (BitVec 3))) : Bool)
                      then (__DecodeA64_DataProcImm pc opcode)
                      else
                        (do
                          if (((Sail.BitVec.extractLsb v__0 28 26) == (0b101#3 : (BitVec 3))) : Bool)
                          then (__DecodeA64_BranchExcSys pc opcode)
                          else
                            (do
                              if ((((Sail.BitVec.extractLsb v__0 27 27) == (1#1 : (BitVec 1))) && ((Sail.BitVec.extractLsb v__0 25 25) == (0#1 : (BitVec 1)))) : Bool)
                              then (__DecodeA64_LoadStore pc opcode)
                              else
                                (do
                                  if (((Sail.BitVec.extractLsb v__0 27 25) == (0b101#3 : (BitVec 3))) : Bool)
                                  then (__DecodeA64_DataProcReg pc opcode)
                                  else (__DecodeA64_DataProcFPSIMD pc opcode)))))))))

end Armv9.Functions
