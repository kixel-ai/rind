-- Copyright 2013-2016 The OpenSSL Project Authors. All Rights Reserved.
-- Copyright (c) 2012, Intel Corporation. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# aws-lc's `rsaz_1024_norm2red_avx2`

rind's naked function `low::x86_64::rsaz::rsaz_1024_norm2red_avx2`, aws-lc's
(`crypto/fipsmodule/bn/asm/rsaz-avx2.pl`), in rind's model of x86_64:
`rsaz_1024_norm2red_avx2(red = rdi, norm = rsi)`. It splits `norm`'s 16
words into RSAZ's 29-bit limbs: limb `k` of the 36, bits `29 k` to
`29 k + 28`, from one word by `shr` and `and`, or from two by `shrd` and
`and`, to `red`'s word `k`; then 4 zero words.

`admin/prove lean` checks that `function prog repRet` is the function's bytes
as rind's Linux release build emits it, from aws-lc's text, which `body`
follows line for line.
-/

namespace Rind.X86_64.RsazNorm2Red

open VG VG.X86_64

/-- `[b + d]` -/
def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- Point `rdi` 128 bytes in, load the limb mask `2^29 - 1` into `rax`, and
store each limb as its words arrive; `r8` to `r11` rotate through `norm`'s
words. -/
def body : List Instr :=
  [.vg (.alu .sub .rdi (.imm (-128))),
   .vg (.mov .r8 (.mem (m .rsi 0))),
   .vg (.mov32 .rax (.imm 0x1fffffff)),
   .vg (.mov .r9 (.mem (m .rsi 8))),
   .vg (.mov .r11 (.reg .r8)),
   .shift0 .shr .r11,
   .vg (.alu .and .r11 (.reg .rax)),
   .vg (.store (m .rdi (-128)) .r11),
   .vg (.mov .r10 (.reg .r8)),
   .vg (.shift .shr .r10 29),
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi (-120)) .r10),
   .shrd .r8 .r9 58,
   .vg (.alu .and .r8 (.reg .rax)),
   .vg (.store (m .rdi (-112)) .r8),
   .vg (.mov .r10 (.mem (m .rsi 16))),
   .vg (.mov .r8 (.reg .r9)),
   .vg (.shift .shr .r8 23),
   .vg (.alu .and .r8 (.reg .rax)),
   .vg (.store (m .rdi (-104)) .r8),
   .shrd .r9 .r10 52,
   .vg (.alu .and .r9 (.reg .rax)),
   .vg (.store (m .rdi (-96)) .r9),
   .vg (.mov .r11 (.mem (m .rsi 24))),
   .vg (.mov .r9 (.reg .r10)),
   .vg (.shift .shr .r9 17),
   .vg (.alu .and .r9 (.reg .rax)),
   .vg (.store (m .rdi (-88)) .r9),
   .shrd .r10 .r11 46,
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi (-80)) .r10),
   .vg (.mov .r8 (.mem (m .rsi 32))),
   .vg (.mov .r10 (.reg .r11)),
   .vg (.shift .shr .r10 11),
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi (-72)) .r10),
   .shrd .r11 .r8 40,
   .vg (.alu .and .r11 (.reg .rax)),
   .vg (.store (m .rdi (-64)) .r11),
   .vg (.mov .r9 (.mem (m .rsi 40))),
   .vg (.mov .r11 (.reg .r8)),
   .vg (.shift .shr .r11 5),
   .vg (.alu .and .r11 (.reg .rax)),
   .vg (.store (m .rdi (-56)) .r11),
   .vg (.mov .r10 (.reg .r8)),
   .vg (.shift .shr .r10 34),
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi (-48)) .r10),
   .shrd .r8 .r9 63,
   .vg (.alu .and .r8 (.reg .rax)),
   .vg (.store (m .rdi (-40)) .r8),
   .vg (.mov .r10 (.mem (m .rsi 48))),
   .vg (.mov .r8 (.reg .r9)),
   .vg (.shift .shr .r8 28),
   .vg (.alu .and .r8 (.reg .rax)),
   .vg (.store (m .rdi (-32)) .r8),
   .shrd .r9 .r10 57,
   .vg (.alu .and .r9 (.reg .rax)),
   .vg (.store (m .rdi (-24)) .r9),
   .vg (.mov .r11 (.mem (m .rsi 56))),
   .vg (.mov .r9 (.reg .r10)),
   .vg (.shift .shr .r9 22),
   .vg (.alu .and .r9 (.reg .rax)),
   .vg (.store (m .rdi (-16)) .r9),
   .shrd .r10 .r11 51,
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi (-8)) .r10),
   .vg (.mov .r8 (.mem (m .rsi 64))),
   .vg (.mov .r10 (.reg .r11)),
   .vg (.shift .shr .r10 16),
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi 0) .r10),
   .shrd .r11 .r8 45,
   .vg (.alu .and .r11 (.reg .rax)),
   .vg (.store (m .rdi 8) .r11),
   .vg (.mov .r9 (.mem (m .rsi 72))),
   .vg (.mov .r11 (.reg .r8)),
   .vg (.shift .shr .r11 10),
   .vg (.alu .and .r11 (.reg .rax)),
   .vg (.store (m .rdi 16) .r11),
   .shrd .r8 .r9 39,
   .vg (.alu .and .r8 (.reg .rax)),
   .vg (.store (m .rdi 24) .r8),
   .vg (.mov .r10 (.mem (m .rsi 80))),
   .vg (.mov .r8 (.reg .r9)),
   .vg (.shift .shr .r8 4),
   .vg (.alu .and .r8 (.reg .rax)),
   .vg (.store (m .rdi 32) .r8),
   .vg (.mov .r11 (.reg .r9)),
   .vg (.shift .shr .r11 33),
   .vg (.alu .and .r11 (.reg .rax)),
   .vg (.store (m .rdi 40) .r11),
   .shrd .r9 .r10 62,
   .vg (.alu .and .r9 (.reg .rax)),
   .vg (.store (m .rdi 48) .r9),
   .vg (.mov .r11 (.mem (m .rsi 88))),
   .vg (.mov .r9 (.reg .r10)),
   .vg (.shift .shr .r9 27),
   .vg (.alu .and .r9 (.reg .rax)),
   .vg (.store (m .rdi 56) .r9),
   .shrd .r10 .r11 56,
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi 64) .r10),
   .vg (.mov .r8 (.mem (m .rsi 96))),
   .vg (.mov .r10 (.reg .r11)),
   .vg (.shift .shr .r10 21),
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi 72) .r10),
   .shrd .r11 .r8 50,
   .vg (.alu .and .r11 (.reg .rax)),
   .vg (.store (m .rdi 80) .r11),
   .vg (.mov .r9 (.mem (m .rsi 104))),
   .vg (.mov .r11 (.reg .r8)),
   .vg (.shift .shr .r11 15),
   .vg (.alu .and .r11 (.reg .rax)),
   .vg (.store (m .rdi 88) .r11),
   .shrd .r8 .r9 44,
   .vg (.alu .and .r8 (.reg .rax)),
   .vg (.store (m .rdi 96) .r8),
   .vg (.mov .r10 (.mem (m .rsi 112))),
   .vg (.mov .r8 (.reg .r9)),
   .vg (.shift .shr .r8 9),
   .vg (.alu .and .r8 (.reg .rax)),
   .vg (.store (m .rdi 104) .r8),
   .shrd .r9 .r10 38,
   .vg (.alu .and .r9 (.reg .rax)),
   .vg (.store (m .rdi 112) .r9),
   .vg (.mov .r11 (.mem (m .rsi 120))),
   .vg (.mov .r9 (.reg .r10)),
   .vg (.shift .shr .r9 3),
   .vg (.alu .and .r9 (.reg .rax)),
   .vg (.store (m .rdi 120) .r9),
   .vg (.mov .r8 (.reg .r10)),
   .vg (.shift .shr .r8 32),
   .vg (.alu .and .r8 (.reg .rax)),
   .vg (.store (m .rdi 128) .r8),
   .shrd .r10 .r11 61,
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi 136) .r10),
   .vg (.alu .xor .r8 (.reg .r8)),
   .vg (.mov .r10 (.reg .r11)),
   .vg (.shift .shr .r10 26),
   .vg (.alu .and .r10 (.reg .rax)),
   .vg (.store (m .rdi 144) .r10),
   .shrd .r11 .r8 55,
   .vg (.alu .and .r11 (.reg .rax)),
   .vg (.store (m .rdi 152) .r11),
   .vg (.store (m .rdi 160) .r8),
   .vg (.store (m .rdi 168) .r8),
   .vg (.store (m .rdi 176) .r8),
   .vg (.store (m .rdi 184) .r8)]

def prog : Prog isa := .block body

end Rind.X86_64.RsazNorm2Red
