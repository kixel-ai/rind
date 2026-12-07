-- Copyright 2013-2016 The OpenSSL Project Authors. All Rights Reserved.
-- Copyright (c) 2012, Intel Corporation. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# aws-lc's `rsaz_1024_scatter5_avx2`

rind's naked function `low::x86_64::rsaz::rsaz_1024_scatter5_avx2`, aws-lc's
(`crypto/fipsmodule/bn/asm/rsaz-avx2.pl`), in rind's model of x86_64:
`rsaz_1024_scatter5_avx2(table = rdi, val = rsi, i = edx)`. It stores entry
`i` of RSAZ's exponentiation table: for each of 9 rows, it loads 4 words of
`val`, gathers their low doublewords by `vpermd` with the first 8 of
`scatterPermd`, and stores those 16 bytes `16 i` bytes into the row's 512.

`admin/prove lean` checks that `function prog repRet` is the function's bytes
and relocations as rind's Linux release build emits it, from aws-lc's text,
which the blocks below follow line for line, and that its static begins with
`scatterPermd`.
-/

namespace Rind.X86_64.RsazScatter5

open VG VG.X86_64

/-- The static of the scatter's and gather's permutations and indices. -/
def scatterPermdName : String := "scatter_permd"

/-- `scatter_permd`'s 40 doublewords, two to a word, low first: the
scatter's permutation `0, 2, 4, 6, 7, 7, 7, 7`, the gather's `0, 7, 1, 7, 2,
7, 3, 7`, the gather's first indices `0` to `3`, four of each, and their
increment `4`, eight times. -/
def scatterPermd : List (BitVec 64) :=
  [0x0000000200000000, 0x0000000600000004, 0x0000000700000007, 0x0000000700000007,
   0x0000000700000000, 0x0000000700000001, 0x0000000700000002, 0x0000000700000003,
   0x0000000000000000, 0x0000000000000000, 0x0000000100000001, 0x0000000100000001,
   0x0000000200000002, 0x0000000200000002, 0x0000000300000003, 0x0000000300000003,
   0x0000000400000004, 0x0000000400000004, 0x0000000400000004, 0x0000000400000004]

def vop (o : VOp) : Instr := .vg (.vop o)

/-- Load the permutation, point `rdi` at the entry's 16 bytes in the first
row, count the 9 rows in `eax`, and jump over the loop's alignment. -/
def setup : List Instr :=
  [vop .vzeroupper,
   .rip (.vmovdqu .l256 .xmm5) scatterPermdName scatterPermd,
   .vg (.shift32 .shl .rdx 4),
   .lea .rdi { base := .rdi, index := some .rdx, scale := 1, disp := 0 },
   .vg (.mov32 .rax (.imm 9)),
   .jmpAlign 32]

/-- One row: the low doublewords of 4 words of `val` to the entry's 16
bytes. -/
def body : List Instr :=
  [.vg (.vmovdquLoad .l256 .xmm0 { base := .rsi }),
   .lea .rsi { base := .rsi, disp := 32 },
   vop (.vpermd .xmm0 .xmm5 .xmm0),
   .vg (.vmovdquStore .l128 { base := .rdi } .xmm0),
   .lea .rdi { base := .rdi, disp := 512 },
   .dec32 .rax]

def prog : Prog isa :=
  .seq (.block setup) <|
  .seq (.loop (.block body) (.vg .ne)) <|
  .block [vop .vzeroupper]

end Rind.X86_64.RsazScatter5
