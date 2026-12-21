-- Copyright 2013-2016 The OpenSSL Project Authors. All Rights Reserved.
-- Copyright (c) 2012, Intel Corporation. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.RsazScatter5
@[expose] public section

/-!
# aws-lc's `rsaz_1024_gather5_avx2`

rind's naked function `low::x86_64::rsaz::rsaz_1024_gather5_avx2`, aws-lc's
(`crypto/fipsmodule/bn/asm/rsaz-avx2.pl`), in rind's model of x86_64:
`rsaz_1024_gather5_avx2(val = rdi, table = rsi, i = edx)`. It loads entry
`i` of RSAZ's exponentiation table, which `rsaz_1024_scatter5_avx2` stores,
reading every entry: it compares each entry's index, from `scatterPermd`'s
counters, with `i`, keeping half the 16 masks in a 32-byte aligned frame
below the stack pointer and half in `ymm8` to `ymm15`; then for each of 9
rows it ANDs each entry's 16 bytes with its mask, ORs them, spreads the
four doublewords to the low halves of four words by `vpermd` with
`scatterPermd`'s second 8, and stores those 32 bytes; last, 32 zero bytes.

`admin/prove lean` checks that `function prog repRet` is the function's bytes
and relocations as rind's Linux release build emits it, from aws-lc's text,
which the blocks below follow line for line, and that its static begins with
`scatterPermd`.
-/

namespace Rind.X86_64.RsazGather5

open VG VG.X86_64 Rind.X86_64.RsazScatter5

/-- `[b + d]` -/
def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- `scatter_permd`, 64 bytes in: the masks' first counters. -/
def counters : SymOp := { name := scatterPermdName, disp := 64 }

def vbin (op : VBinOp) (d a b : XReg) : Instr := vop (.vbin op .l256 d a b)

/-- Save `rsp` in `r11` and make a 32-byte aligned frame of 256 bytes below
it, `rax` 128 bytes under its base; broadcast `i`, and compare it with each
entry's index, two entries to a register, storing the first 8 masks in the
frame and keeping the last 8 in `ymm8` to `ymm15`; load the spreading
permutation, point `rsi` 128 bytes into the table, and count the 9 rows in
`edx`. -/
def setup : List Instr :=
  [vop .vzeroupper,
   .vg (.mov .r11 (.reg .rsp)),
   .leaRsp (m .rsp (-256)),
   .aluRsp .and 0xFFFFFFE0,
   .leaSym .r10 counters,
   .lea .rax (m .rsp (-128)),
   .vmovd .xmm4 .rdx,
   .vmovdqaLoad .l256 .xmm0 (.op (m .r10 0)),
   .vmovdqaLoad .l256 .xmm1 (.op (m .r10 32)),
   .vmovdqaLoad .l256 .xmm5 (.op (m .r10 64)),
   vop (.vpbroadcastd .l256 .xmm4 .xmm4),
   vbin .vpaddd .xmm2 .xmm0 .xmm5,
   vbin .vpcmpeqd .xmm0 .xmm0 .xmm4,
   vbin .vpaddd .xmm3 .xmm1 .xmm5,
   vbin .vpcmpeqd .xmm1 .xmm1 .xmm4,
   .vmovdqaStore .l256 (m .rax 128) .xmm0,
   vbin .vpaddd .xmm0 .xmm2 .xmm5,
   vbin .vpcmpeqd .xmm2 .xmm2 .xmm4,
   .vmovdqaStore .l256 (m .rax 160) .xmm1,
   vbin .vpaddd .xmm1 .xmm3 .xmm5,
   vbin .vpcmpeqd .xmm3 .xmm3 .xmm4,
   .vmovdqaStore .l256 (m .rax 192) .xmm2,
   vbin .vpaddd .xmm2 .xmm0 .xmm5,
   vbin .vpcmpeqd .xmm0 .xmm0 .xmm4,
   .vmovdqaStore .l256 (m .rax 224) .xmm3,
   vbin .vpaddd .xmm3 .xmm1 .xmm5,
   vbin .vpcmpeqd .xmm1 .xmm1 .xmm4,
   .vmovdqaStore .l256 (m .rax 256) .xmm0,
   vbin .vpaddd .xmm8 .xmm2 .xmm5,
   vbin .vpcmpeqd .xmm2 .xmm2 .xmm4,
   .vmovdqaStore .l256 (m .rax 288) .xmm1,
   vbin .vpaddd .xmm9 .xmm3 .xmm5,
   vbin .vpcmpeqd .xmm3 .xmm3 .xmm4,
   .vmovdqaStore .l256 (m .rax 320) .xmm2,
   vbin .vpaddd .xmm10 .xmm8 .xmm5,
   vbin .vpcmpeqd .xmm8 .xmm8 .xmm4,
   .vmovdqaStore .l256 (m .rax 352) .xmm3,
   vbin .vpaddd .xmm11 .xmm9 .xmm5,
   vbin .vpcmpeqd .xmm9 .xmm9 .xmm4,
   vbin .vpaddd .xmm12 .xmm10 .xmm5,
   vbin .vpcmpeqd .xmm10 .xmm10 .xmm4,
   vbin .vpaddd .xmm13 .xmm11 .xmm5,
   vbin .vpcmpeqd .xmm11 .xmm11 .xmm4,
   vbin .vpaddd .xmm14 .xmm12 .xmm5,
   vbin .vpcmpeqd .xmm12 .xmm12 .xmm4,
   vbin .vpaddd .xmm15 .xmm13 .xmm5,
   vbin .vpcmpeqd .xmm13 .xmm13 .xmm4,
   vbin .vpcmpeqd .xmm14 .xmm14 .xmm4,
   vbin .vpcmpeqd .xmm15 .xmm15 .xmm4,
   .vmovdqaLoad .l256 .xmm7 (.op (m .r10 (-32))),
   .lea .rsi (m .rsi 128),
   .vg (.mov32 .rdx (.imm 9))]

def vand (d : XReg) (mo : MemOp) (a : XReg) : Instr := .vg (.vbinLoad .vpand .l256 d a mo)

/-- One row: each entry's 16 bytes ANDed with its mask, ORed, even entries in
`ymm4`'s lanes and odd in `ymm5`'s, folded to `xmm5`, spread to four words,
and stored. -/
def body : List Instr :=
  [.vmovdqaLoad .l256 .xmm0 (.op (m .rsi (-128))),
   .vmovdqaLoad .l256 .xmm1 (.op (m .rsi (-96))),
   .vmovdqaLoad .l256 .xmm2 (.op (m .rsi (-64))),
   .vmovdqaLoad .l256 .xmm3 (.op (m .rsi (-32))),
   vand .xmm0 (m .rax 128) .xmm0,
   vand .xmm1 (m .rax 160) .xmm1,
   vand .xmm2 (m .rax 192) .xmm2,
   vbin .vpor .xmm4 .xmm1 .xmm0,
   vand .xmm3 (m .rax 224) .xmm3,
   .vmovdqaLoad .l256 .xmm0 (.op (m .rsi 0)),
   .vmovdqaLoad .l256 .xmm1 (.op (m .rsi 32)),
   vbin .vpor .xmm5 .xmm3 .xmm2,
   .vmovdqaLoad .l256 .xmm2 (.op (m .rsi 64)),
   .vmovdqaLoad .l256 .xmm3 (.op (m .rsi 96)),
   vand .xmm0 (m .rax 256) .xmm0,
   vand .xmm1 (m .rax 288) .xmm1,
   vand .xmm2 (m .rax 320) .xmm2,
   vbin .vpor .xmm4 .xmm4 .xmm0,
   vand .xmm3 (m .rax 352) .xmm3,
   vand .xmm0 (m .rsi 128) .xmm8,
   vbin .vpor .xmm5 .xmm5 .xmm1,
   vand .xmm1 (m .rsi 160) .xmm9,
   vbin .vpor .xmm4 .xmm4 .xmm2,
   vand .xmm2 (m .rsi 192) .xmm10,
   vbin .vpor .xmm5 .xmm5 .xmm3,
   vand .xmm3 (m .rsi 224) .xmm11,
   vbin .vpor .xmm4 .xmm4 .xmm0,
   vand .xmm0 (m .rsi 256) .xmm12,
   vbin .vpor .xmm5 .xmm5 .xmm1,
   vand .xmm1 (m .rsi 288) .xmm13,
   vbin .vpor .xmm4 .xmm4 .xmm2,
   vand .xmm2 (m .rsi 320) .xmm14,
   vbin .vpor .xmm5 .xmm5 .xmm3,
   vand .xmm3 (m .rsi 352) .xmm15,
   .lea .rsi (m .rsi 512),
   vbin .vpor .xmm4 .xmm4 .xmm0,
   vbin .vpor .xmm5 .xmm5 .xmm1,
   vbin .vpor .xmm4 .xmm4 .xmm2,
   vbin .vpor .xmm5 .xmm5 .xmm3,
   vbin .vpor .xmm4 .xmm4 .xmm5,
   vop (.vextracti128 .xmm5 .xmm4 1),
   vop (.vbin .vpor .l128 .xmm5 .xmm5 .xmm4),
   vop (.vpermd .xmm5 .xmm7 .xmm5),
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm5),
   .lea .rdi (m .rdi 32),
   .dec32 .rdx]

/-- The 32 zero bytes after the 9 rows, and `rsp` back. -/
def tail : List Instr :=
  [vbin .vpxor .xmm0 .xmm0 .xmm0,
   .vg (.vmovdquStore .l256 (m .rdi 0) .xmm0),
   vop .vzeroupper,
   .leaRsp (m .r11 0)]

def prog : Prog isa :=
  .seq (.block setup) <|
  .seq (.loop (.block body) (.vg .ne)) <|
  .block tail

end Rind.X86_64.RsazGather5
