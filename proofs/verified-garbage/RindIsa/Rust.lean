module
public import RindIsa.AArch64
public import RindIsa.X86_64
@[expose] public section

/-! Whole release sections, up to the ABI return appended by each ISA's
`function`. Keep alignment and even the dead black_box pointers in the
programs compared with the ELF. -/

namespace Rind.Rust
open VG

def armCopy : Prog AArch64.isa := .block [
  .subSp16, .strFrame .x .x0 .sp 1, .vg (.addSp .x8 8), .ldrbSp .x8 8,
  .ldpQ .v1 .v4 .x1 0, .ldpQ .v2 .v3 .x2 0, .negW .x8 .x8,
  .vg (.vop (.dup .b16 .v0 .x8)), .vg (.vop (.bsel .bif .v1 .v2 .v0)),
  .vg (.vop (.bsel .bsl .v0 .v4 .v3)), .stpQ .v1 .v0 .x1 0, .addSp16]

def armInit : List AArch64.Instr :=
  [.subSp16, .vg (.vop (.movi0 .v0)), .vg (.movz .w .x9 1665 0), .movZero .x8,
   .vg (.vop (.dup .h8 .v1 .x9)), .vg (.addSp .x9 12)] ++
  (List.finRange 16).map fun i => .stpQ .v0 .v0 .x0 ⟨2 * i.val, by omega⟩

def armRow : List AArch64.Instr :=
  let spill := AArch64.Instr.strFrame .w .x11 .sp 3
  [.ldrbReg .x10 .x1 .x8, .andImmW .x11 .x10 0, spill,
   .ubfxW .x11 .x10 1, .ldrSSp .v2 3, spill,
   .ubfxW .x11 .x10 2, .ld1S .v2 .x9 1, spill,
   .ubfxW .x11 .x10 3, .ld1S .v2 .x9 2, spill,
   .ubfxW .x11 .x10 4, .ld1S .v2 .x9 3, spill,
   .ubfxW .x11 .x10 5, .ldrSSp .v3 3, spill,
   .ubfxW .x11 .x10 6, .vg (.lsr .w .x10 .x10 7), .subhnS false .v2 .v0 .v2,
   .ld1S .v3 .x9 1, spill, .ld1S .v3 .x9 2, .strFrame .w .x10 .sp 3, .ld1S .v3 .x9 3,
   .subhnS true .v2 .v0 .v3, .vg (.vop (.logic .and .v2 .v2 .v1)),
   .strQRegShl .v2 .x0 .x8, .vg (.addImm .x .x8 .x8 1), .cmpImm .x8 32]

def armMessage : Prog AArch64.isa :=
  .seq (.block armInit) (.seq (.loop (.block armRow) (.flags .ne)) (.block [.addSp16]))

def x86Copy : Prog X86_64.isa :=
  let slot : VG.X86_64.MemOp := { base := .rsp, disp := -8 }
  .block [
    .vg (.store slot .rdi), .lea .rax slot, .vg (.alu32 .xor .rax (.reg .rax)), .sub8Mem .rax slot,
    .vg (.movdquLoad .xmm0 { base := .rdx }), .movzx8Reg .rax .rax, .movd .xmm1 .rax,
    .punpcklbw .xmm1 .xmm1, .pshuflw .xmm1 .xmm1 0, .vg (.xop (.pshufd .xmm1 .xmm1 0x44)),
    .vg (.xop (.bin .movdqa .xmm2 .xmm1)), .vg (.xop (.bin .pandn .xmm2 .xmm0)),
    .vg (.movdquLoad .xmm0 { base := .rsi }), .vg (.movdquLoad .xmm3 { base := .rsi, disp := 16 }),
    .vg (.xop (.bin .pand .xmm0 .xmm1)), .vg (.xop (.bin .por .xmm0 .xmm2)),
    .vg (.movdquStore { base := .rsi } .xmm0), .vg (.movdquLoad .xmm0 { base := .rdx, disp := 16 }),
    .vg (.xop (.bin .pand .xmm3 .xmm1)), .vg (.xop (.bin .pandn .xmm1 .xmm0)),
    .vg (.xop (.bin .por .xmm1 .xmm3)), .vg (.movdquStore { base := .rsi, disp := 16 } .xmm1)]

def mask : List (BitVec 64) := [0x0681068106810681, 0x0681068106810681]

def x86Init : List X86_64.Instr :=
  [.push .r15, .push .r14, .push .rbx, .aluRsp .sub 16,
   .vg (.mov .rbx (.reg .rsi)), .vg (.mov .r14 (.reg .rdi)), .vg (.alu32 .xor .r15 (.reg .r15)),
   .vg (.mov32 .rdx (.imm 512)), .vg (.alu32 .xor .rsi (.reg .rsi)), .memset512,
   .lea .rax { base := .rsp, disp := 12 }, .rip (.movdqa .xmm0) ".rodata.cst16" mask, .align 16]

def slot : VG.X86_64.MemOp := { base := .rsp, disp := 12 }

def extract (bit : Nat) (d : VG.X86_64.XReg) : List X86_64.Instr :=
  [.vg (.mov32 .rdx (.reg .rcx))] ++
  (if bit = 0 then [] else [.vg (.shift32 .shr .rdx bit)]) ++
  [.vg (.alu32 .and .rdx (.imm 1)), .vg (.store32 slot .rdx), .movdMem d slot]

def x86Row : List X86_64.Instr :=
  [.vg (.movzx8 .rcx { base := .rbx, index := some .r15 })] ++
  extract 0 .xmm1 ++ extract 1 .xmm2 ++ extract 2 .xmm3 ++ extract 3 .xmm5 ++
  extract 4 .xmm4 ++ extract 5 .xmm6 ++ extract 6 .xmm7 ++
  [.vg (.shift32 .shr .rcx 7), .vg (.store32 slot .rcx), .movdMem .xmm8 slot,
   .vg (.xop (.bin .punpckldq .xmm7 .xmm8)), .vg (.xop (.bin .punpckldq .xmm1 .xmm2)),
   .vg (.xop (.bin .punpckldq .xmm3 .xmm5)), .vg (.xop (.bin .punpcklqdq .xmm1 .xmm3)),
   .vg (.xop (.bin .punpckldq .xmm4 .xmm6)), .vg (.xop (.bin .punpcklqdq .xmm4 .xmm7)),
   .vg (.xop (.bin .pxor .xmm2 .xmm2)), .vg (.xop (.bin .psubd .xmm2 .xmm4)),
   .vg (.xop (.bin .pxor .xmm3 .xmm3)), .vg (.xop (.bin .psubd .xmm3 .xmm1)),
   .vg (.xop (.shift .psrad .xmm3 16)), .vg (.xop (.shift .psrad .xmm2 16)),
   .vg (.xop (.bin .packssdw .xmm3 .xmm2)), .vg (.xop (.bin .pand .xmm3 .xmm0)),
   .movdqaStore { base := .r14 } .xmm3, .inc .r15, .vg (.alu .add .r14 (.imm 16)),
   .vg (.alu .cmp .r15 (.imm 32))]

def x86Exit : List X86_64.Instr := [.aluRsp .add 16, .pop .rbx, .pop .r14, .pop .r15]

def x86Message : Prog X86_64.isa :=
  .seq (.block x86Init) (.seq (.loop (.block x86Row) (.vg .ne)) (.block x86Exit))

end Rind.Rust
