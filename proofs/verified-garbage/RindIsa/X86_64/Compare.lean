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

end Rind.X86_64.Compare
