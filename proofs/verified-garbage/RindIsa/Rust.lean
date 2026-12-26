module
public import RindIsa.AArch64
public import RindIsa.X86_64
@[expose] public section

/-! Whole release sections, up to the ABI return appended by each ISA's
`function`. Keep alignment in the programs compared with the ELF. -/

namespace Rind.Rust
open VG

def armCopy : Prog AArch64.isa := .block [
  .negW .x8 .x0, .andImmW .x8 .x8 7, .ldpQ .v1 .v4 .x1 0, .vg (.vop (.dup .b16 .v0 .x8)),
  .ldpQ .v2 .v3 .x2 0, .vg (.vop (.bsel .bif .v1 .v2 .v0)),
  .vg (.vop (.bsel .bsl .v0 .v4 .v3)), .stpQ .v1 .v0 .x1 0]

def armInit : List AArch64.Instr :=
  [.vg (.movz .w .x9 1665 0), .movZero .x8, .vg (.addImm .x .x10 .x0 8),
   .vg (.vop (.dup .h8 .v0 .x9))] ++
  (List.finRange 16).map fun i => .stpQ .v0 .v0 .x0 ⟨2 * i.val, by omega⟩

def armRow : List AArch64.Instr :=
  let high (r : AArch64.Reg) := AArch64.Instr.vg (.lsr .w r r 16)
  let select (r s : AArch64.Reg) := AArch64.Instr.vg (.logic .and .w r s .x9)
  [.ldrbReg .x11 .x1 .x8, .vg (.addImm .x .x8 .x8 1), .cmpImm .x8 32,
   .andImmW .x12 .x11 0, .ubfxW .x13 .x11 1, .ubfxW .x14 .x11 2, .ubfxW .x15 .x11 3,
   .negW .x12 .x12, .negW .x13 .x13, high .x12, high .x13, .negW .x14 .x14, .negW .x15 .x15,
   select .x12 .x12, high .x14, .sturhW .x12 .x10 8, .vg (.lsr .w .x12 .x15 16),
   select .x13 .x13, .sturhW .x13 .x10 6, .ubfxW .x13 .x11 4,
   select .x14 .x14, select .x12 .x12, .sturhW .x14 .x10 4, .ubfxW .x14 .x11 5,
   .sturhW .x12 .x10 2, .ubfxW .x12 .x11 6, .vg (.lsr .w .x11 .x11 7),
   .negW .x13 .x13, high .x13, .negW .x12 .x12, .negW .x11 .x11, .negW .x14 .x14,
   high .x12, high .x11, high .x14, select .x13 .x13, .strhW .x13 .x10 0,
   select .x13 .x14, select .x12 .x12, select .x11 .x11,
   .strhW .x13 .x10 1, .strhW .x12 .x10 2, .strhW .x11 .x10 3, .vg (.addImm .x .x10 .x10 16)]

def armMessage : Prog AArch64.isa :=
  .seq (.block armInit) (.loop (.block armRow) (.flags .ne))

def x86Copy : Prog X86_64.isa :=
  .block [
    .neg32 .rdi, .movzx8Reg .rax .rdi, .vg (.movdquLoad .xmm0 { base := .rdx }), .movd .xmm1 .rax,
    .punpcklbw .xmm1 .xmm1, .pshuflw .xmm1 .xmm1 0, .vg (.xop (.pshufd .xmm1 .xmm1 0x44)),
    .vg (.xop (.bin .movdqa .xmm2 .xmm1)), .vg (.xop (.bin .pandn .xmm2 .xmm0)),
    .vg (.movdquLoad .xmm0 { base := .rsi }), .vg (.movdquLoad .xmm3 { base := .rsi, disp := 16 }),
    .vg (.xop (.bin .pand .xmm0 .xmm1)), .vg (.xop (.bin .por .xmm0 .xmm2)),
    .vg (.movdquStore { base := .rsi } .xmm0), .vg (.movdquLoad .xmm0 { base := .rdx, disp := 16 }),
    .vg (.xop (.bin .pand .xmm3 .xmm1)), .vg (.xop (.bin .pandn .xmm1 .xmm0)),
    .vg (.xop (.bin .por .xmm1 .xmm3)), .vg (.movdquStore { base := .rsi, disp := 16 } .xmm1)]

def mask : List (BitVec 64) := [0x0681068106810681, 0x0681068106810681]

/-- The fill every row then overwrites, so no `memset` call precedes it. -/
def x86Fill : List X86_64.Instr :=
  (List.finRange 32).map fun i => .movdqaStore { base := .rdi, disp := ((16 * i.val : Nat) : Int) } .xmm0

def x86Init : List X86_64.Instr :=
  [.push .rbp, .push .rbx, .rip (.movdqa .xmm0) ".rodata.cst16" mask] ++ x86Fill ++
  [.vg (.alu32 .xor .rax (.reg .rax)), .nopLong 13]

/-- A bit's mask, in the low half of `d`. -/
def spread (bit : Nat) (d : VG.X86_64.Reg) : List X86_64.Instr :=
  [.vg (.mov32 d (.reg .r8))] ++
  (if bit = 0 then [] else [.vg (.shift32 .shr d bit)]) ++
  [.vg (.alu32 .and d (.imm 1)), .neg32 d, .vg (.shift32 .shr d 16)]

/-- The masks of the row's eight bits. -/
def x86Masks : List X86_64.Instr :=
  [.vg (.movzx8 .r8 { base := .rsi, index := some .rax })] ++
  spread 0 .rcx ++ spread 1 .rdx ++ spread 2 .r9 ++ spread 3 .r10 ++
  spread 4 .r11 ++ spread 5 .rbx ++ spread 6 .rbp ++
  [.vg (.shift32 .shr .r8 7), .neg32 .r8, .vg (.shift32 .shr .r8 16)]

def x86Pack : List X86_64.Instr :=
  [.movd .xmm1 .r8, .movd .xmm2 .rbp, .vg (.xop (.bin .punpcklwd .xmm2 .xmm1)), .movd .xmm1 .rbx, .movd .xmm3 .r11,
   .vg (.xop (.bin .punpcklwd .xmm3 .xmm1)), .vg (.xop (.bin .punpckldq .xmm3 .xmm2)),
   .movd .xmm1 .r10, .movd .xmm2 .r9, .vg (.xop (.bin .punpcklwd .xmm2 .xmm1)),
   .movd .xmm1 .rcx, .movd .xmm4 .rdx, .vg (.xop (.bin .punpcklwd .xmm1 .xmm4)),
   .vg (.xop (.bin .punpckldq .xmm1 .xmm2)), .vg (.xop (.bin .punpcklqdq .xmm1 .xmm3)),
   .vg (.xop (.bin .pand .xmm1 .xmm0)), .movdqaStore { base := .rdi } .xmm1,
   .inc .rax, .vg (.alu .add .rdi (.imm 16)), .vg (.alu .cmp .rax (.imm 32))]

def x86Row : List X86_64.Instr := x86Masks ++ x86Pack

def x86Message : Prog X86_64.isa :=
  .seq (.block x86Init) (.seq (.loop (.block x86Row) (.vg .ne)) (.block [.pop .rbx, .pop .rbp]))

end Rind.Rust
