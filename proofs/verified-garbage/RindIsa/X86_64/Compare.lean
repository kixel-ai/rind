-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64
@[expose] public section

namespace Rind.X86_64.Compare

open VG VG.X86_64

/-- The two halves of each block arrive in RAX:RCX and RDX:R8. -/
def fixed : Prog isa := .block [
  .vg (.alu .xor .rax (.reg .rdx)), .vg (.alu .xor .rcx (.reg .r8)),
  .vg (.alu .or .rax (.reg .rcx))]

/-- One byte from each slice, folded into the low byte of RAX. -/
def step : Prog isa := .block [
  .vg (.movzx8 .rcx { base := .rdi, disp := 0 }),
  .vg (.movzx8 .r8 { base := .rsi, disp := 0 }),
  .vg (.alu32 .xor .rcx (.reg .r8)), .vg (.alu32 .or .rax (.reg .rcx)),
  .vg (.alu .add .rdi (.imm 1)), .vg (.alu .add .rsi (.imm 1)),
  .vg (.alu .sub .rdx (.imm 1))]

/-- The loop's entry and tail share the same CMP in the emitted block. -/
def bytes : Prog isa :=
  let test : Prog isa := .block [.vg (.alu .cmp .rdx (.imm 0))]
  .seq test (.ite (.vg .e) (.block []) (.loop (.seq step test) (.vg .ne)))

end Rind.X86_64.Compare
