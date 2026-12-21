-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64
@[expose] public section

namespace Rind.X86_64.KeccakTranspose

open VG VG.X86_64

/-- Pair adjacent states within each half, then join corresponding halves. -/
def ops : List VOp := [
  .vbin .vpunpcklqdq .l256 .xmm4 .xmm0 .xmm1,
  .vbin .vpunpckhqdq .l256 .xmm5 .xmm0 .xmm1,
  .vbin .vpunpcklqdq .l256 .xmm6 .xmm2 .xmm3,
  .vbin .vpunpckhqdq .l256 .xmm7 .xmm2 .xmm3,
  .vperm2i128 .xmm0 .xmm4 .xmm6 0x20,
  .vperm2i128 .xmm1 .xmm5 .xmm7 0x20,
  .vperm2i128 .xmm2 .xmm4 .xmm6 0x31,
  .vperm2i128 .xmm3 .xmm5 .xmm7 0x31]

def prog : Prog isa := .block (ops.map fun op => .vg (.vop op))

/-- Write four consecutive 32-byte digests without assuming alignment. -/
def writes : Prog isa := .block [
  .vg (.vmovdquStore .l256 { base := .rdi } .xmm0),
  .vg (.vmovdquStore .l256 { base := .rdi, disp := 32 } .xmm1),
  .vg (.vmovdquStore .l256 { base := .rdi, disp := 64 } .xmm2),
  .vg (.vmovdquStore .l256 { base := .rdi, disp := 96 } .xmm3)]

/-- The registered assembly runs the shuffle and then the four stores. -/
def store : Prog isa := .seq prog writes

end Rind.X86_64.KeccakTranspose
