-- Written for Graviola by Joe Birr-Pixton, 2024.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64
public import RindIsa.Sha256
@[expose] public section

namespace Rind.X86_64.Sha256Shaext

open VG VG.X86_64

/-- The name of the table passed in RCX. -/
def kName : String := "sha256_shaext_k"

/-- The byte-swap mask at offset 256 in the table. -/
def swapMask : BitVec 128 :=
  ofDwords 0x00010203 0x04050607 0x08090a0b 0x0c0d0e0f

/-- The constants and shuffle mask as stored in the Rust static. -/
def table : List (BitVec 64) :=
  (List.range 32).map (fun i => Rind.Sha256.table[2 * i + 1]! ++ Rind.Sha256.table[2 * i]!) ++
    [swapMask.extractLsb' 0 64, swapMask.extractLsb' 64 64]

/-- Pack the state into ABEF and CDGH, then test the block count. -/
def loadState : List Instr :=
  [.vg (.movdquLoad .xmm0 { base := .rdi }),
   .vg (.movdquLoad .xmm1 { base := .rdi, disp := 16 }),
   .vg (.xop (.pshufd .xmm0 .xmm0 177)),
   .vg (.xop (.pshufd .xmm10 .xmm1 27)),
   .vg (.xop (.bin .movdqa .xmm11 .xmm0)),
   .vg (.xop (.palignr .xmm11 .xmm10 8)),
   .vg (.xop (.pblendw .xmm10 .xmm0 240)),
   .vg (.alu .test .rdx (.reg .rdx))]

/-- Load a message block and advance its pointer. -/
def loadBlock : List Instr :=
  [.vg (.movdquLoad .xmm14 { base := .rsi }),
   .vg (.movdquLoad .xmm15 { base := .rsi, disp := 16 }),
   .vg (.movdquLoad .xmm1 { base := .rsi, disp := 32 }),
   .vg (.movdquLoad .xmm12 { base := .rsi, disp := 48 }),
   .vg (.alu .add .rsi (.imm 64))]

/-- The shared SHA-NI rounds, including message scheduling and feed-forward. -/
def rounds : List Instr :=
  [.vg (.xop (.bin .pshufb .xmm14 .xmm4)),
   .vg (.xop (.bin .pshufb .xmm15 .xmm4)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm14)),
   .xload .paddd .xmm0 (.op { base := .rcx }),
   .vg (.xop (.bin .movdqa .xmm2 .xmm10)),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm11)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.bin .movdqa .xmm3 .xmm11)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm15)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 16 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.bin .pshufb .xmm1 .xmm4)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm1)),
   .vg (.xop (.bin .pshufb .xmm12 .xmm4)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 32 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.bin .sha256msg1 .xmm14 .xmm15)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm12)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 48 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.bin .movdqa .xmm13 .xmm12)),
   .vg (.xop (.palignr .xmm13 .xmm1 4)),
   .vg (.xop (.bin .paddd .xmm13 .xmm14)),
   .vg (.xop (.bin .sha256msg2 .xmm13 .xmm12)),
   .vg (.xop (.bin .sha256msg1 .xmm15 .xmm1)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm13)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 64 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.bin .movdqa .xmm14 .xmm13)),
   .vg (.xop (.palignr .xmm14 .xmm12 4)),
   .vg (.xop (.bin .paddd .xmm14 .xmm15)),
   .vg (.xop (.bin .sha256msg2 .xmm14 .xmm13)),
   .vg (.xop (.bin .sha256msg1 .xmm1 .xmm12)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm14)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 80 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.bin .movdqa .xmm15 .xmm14)),
   .vg (.xop (.palignr .xmm15 .xmm13 4)),
   .vg (.xop (.bin .paddd .xmm15 .xmm1)),
   .vg (.xop (.bin .sha256msg2 .xmm15 .xmm14)),
   .vg (.xop (.bin .sha256msg1 .xmm12 .xmm13)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm15)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 96 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.bin .movdqa .xmm1 .xmm15)),
   .vg (.xop (.palignr .xmm1 .xmm14 4)),
   .vg (.xop (.bin .paddd .xmm1 .xmm12)),
   .vg (.xop (.bin .sha256msg2 .xmm1 .xmm15)),
   .vg (.xop (.bin .sha256msg1 .xmm13 .xmm14)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm1)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 112 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.bin .movdqa .xmm12 .xmm1)),
   .vg (.xop (.palignr .xmm12 .xmm15 4)),
   .vg (.xop (.bin .paddd .xmm12 .xmm13)),
   .vg (.xop (.bin .sha256msg2 .xmm12 .xmm1)),
   .vg (.xop (.bin .sha256msg1 .xmm14 .xmm15)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm12)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 128 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.bin .movdqa .xmm13 .xmm12)),
   .vg (.xop (.palignr .xmm13 .xmm1 4)),
   .vg (.xop (.bin .paddd .xmm13 .xmm14)),
   .vg (.xop (.bin .sha256msg2 .xmm13 .xmm12)),
   .vg (.xop (.bin .sha256msg1 .xmm15 .xmm1)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.bin .sha256msg1 .xmm1 .xmm12)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm13)),
   .vg (.xop (.bin .movdqa .xmm14 .xmm13)),
   .vg (.xop (.palignr .xmm14 .xmm12 4)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 144 }),
   .vg (.xop (.bin .paddd .xmm14 .xmm15)),
   .vg (.xop (.bin .sha256msg2 .xmm14 .xmm13)),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.bin .sha256msg1 .xmm12 .xmm13)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm14)),
   .vg (.xop (.bin .movdqa .xmm15 .xmm14)),
   .vg (.xop (.palignr .xmm15 .xmm13 4)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 160 }),
   .vg (.xop (.bin .paddd .xmm15 .xmm1)),
   .vg (.xop (.bin .sha256msg2 .xmm15 .xmm14)),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.bin .sha256msg1 .xmm13 .xmm14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm15)),
   .vg (.xop (.bin .movdqa .xmm1 .xmm15)),
   .vg (.xop (.palignr .xmm1 .xmm14 4)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 176 }),
   .vg (.xop (.bin .paddd .xmm1 .xmm12)),
   .vg (.xop (.bin .sha256msg2 .xmm1 .xmm15)),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.bin .sha256msg1 .xmm14 .xmm15)),
   .vg (.xop (.bin .movdqa .xmm12 .xmm1)),
   .vg (.xop (.palignr .xmm12 .xmm15 4)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.bin .paddd .xmm12 .xmm13)),
   .vg (.xop (.bin .sha256msg2 .xmm12 .xmm1)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .sha256msg1 .xmm15 .xmm1)),
   .vg (.xop (.bin .movdqa .xmm13 .xmm12)),
   .vg (.xop (.palignr .xmm13 .xmm1 4)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm1)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 192 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.bin .paddd .xmm13 .xmm14)),
   .vg (.xop (.bin .sha256msg2 .xmm13 .xmm12)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm1 .xmm13)),
   .vg (.xop (.palignr .xmm1 .xmm12 4)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm12)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 208 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .paddd .xmm1 .xmm15)),
   .vg (.xop (.bin .sha256msg2 .xmm1 .xmm13)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm13)),
   .xload .paddd .xmm0 (.op { base := .rcx, disp := 224 }),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .xload .paddd .xmm1 (.op { base := .rcx, disp := 240 }),
   .vg (.xop (.pshufd .xmm0 .xmm0 14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .movdqa .xmm0 .xmm1)),
   .vg (.xop (.sha256rnds2 .xmm2 .xmm3)),
   .vg (.xop (.pshufd .xmm0 .xmm1 14)),
   .vg (.xop (.sha256rnds2 .xmm3 .xmm2)),
   .vg (.xop (.bin .paddd .xmm11 .xmm3)),
   .vg (.xop (.bin .paddd .xmm10 .xmm2))]

/-- Unpack and store the eight state words. -/
def storeState : List Instr :=
  [.vg (.xop (.pshufd .xmm0 .xmm11 27)),
   .vg (.xop (.pshufd .xmm1 .xmm10 177)),
   .vg (.xop (.bin .movdqa .xmm2 .xmm0)),
   .vg (.xop (.pblendw .xmm2 .xmm1 240)),
   .vg (.xop (.palignr .xmm1 .xmm0 8)),
   .vg (.movdquStore { base := .rdi } .xmm2),
   .vg (.movdquStore { base := .rdi, disp := 16 } .xmm1)]

/-- The inline compression block. The zero-count branch skips the mask and
message loads. The table pointer in RCX is a Rust input operand. -/
def compress : VG.Prog isa :=
  .seq (.block loadState)
    (.seq (.ite (.vg .e) (.block [])
      (.seq (.block [.xload .movdqa .xmm4 (.op { base := .rcx, disp := 256 })])
        (.loop (.block (loadBlock ++ rounds ++ [.vg (.alu .sub .rdx (.imm 1))])) (.vg .ne))))
      (.block storeState))

end Rind.X86_64.Sha256Shaext
