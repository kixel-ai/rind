-- Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.Mulx4x
public import RindIsa.X86_64.Postx4x
@[expose] public section

/-!
# rind's structured copy of aws-lc's `mulx4x_internal`

rind's naked function `low::x86_64::mont_exp::bn_mulx4x_internal`, the
multiplication aws-lc's `bn_powerx5` (`crypto/fipsmodule/bn/asm/x86_64-mont5.pl`)
calls after its five squares, in rind's model of x86_64. It takes its
arguments in the registers and frame `bn_powerx5` leaves: `rp` in `rdi`,
`ap` in `rsi`, the table of 32 powers in `rdx`, `np` in `rcx`, `-8 num` in
`r9`, and `bn_powerx5`'s entry stack pointer in `rax`, whose second word is
the power's index; `n0` in its frame. It multiplies `ap` by the table's entry
at the index, word-serial as `bn_mulx4x_mont`, gathering each word of the
entry by masking all 32 with SSE2 compares of the index, into `t` in its
frame; then subtracts `np` into `rp` where `t` carried or its top word
exceeds `np`'s, and copies `t` where neither, by `Postx4x.body`'s masked
addition of `np`'s complement.

aws-lc's text ends by jumping into `__bn_postx4x_internal`'s loop past its
loads. This copy, `rind-low/src/low/x86_64/mulx4x_internal.s`, is aws-lc's
instructions in the structure `layout` lays out, with its own copy of that
loop: the first pass's tail once, then the loop, which tests at its bottom,
if words are left, as `Postx4x.prog`. It drops four `0x67` prefixes aws-lc
pads SSE instructions with. `admin/prove lean` checks that `function prog` is
its bytes as rind's Linux release build emits it, with the relocation of its
`lea` of the index increments `inc`.
-/

namespace Rind.X86_64.Mulx4xInternal

open VG VG.X86_64 Rind.X86_64.Mul4x

/-- The program's name for the gather's index increments, `{0, 0, 1, 1}` then `{2, 2, 2, 2}` as 32-bit lanes. -/
def incName : String := "mont5_inc"

/-- The increments' words, as `rind_low::low::x86_64::mont_exp::INC` begins. -/
def incWords : List (BitVec 64) := [0, 0x100000001, 0x200000002, 0x200000002]

/-- The increments, RIP-relative. -/
def inc : SymOp := { name := incName, disp := 0 }

/-- Save `-8 num`, the table's end plus 128, the passes' count, and `rp` in the frame; load the power and the index increments; point `r10` at the masks, `rdi` 128 bytes into the table's first row, and broadcast the power. -/
def setup : List Instr :=
  [.vg (.store (m .rsp 8) .r9),
   .vg (.mov .r10 (.reg .r9)),
   .neg .r9,
   .vg (.shift .shl .r9 5),
   .neg .r10,
   .lea .r13 (mx .rdx .r9 1 128),
   .vg (.shift .shr .r9 10),
   .movdMem .xmm5 (m .rax 8),
   .vg (.alu .sub .r9 (.imm 1)),
   .leaSym .rax inc,
   .vg (.store (m .rsp 24) .r13),
   .vg (.store (m .rsp 32) .r9),
   .vg (.store (m .rsp 64) .rdi),
   .movdqaLoad .xmm0 (m .rax 0),
   .movdqaLoad .xmm1 (m .rax 16),
   .lea .r10 (mx .rsp .r10 1 (-24)),
   .lea .rdi (m .rdx 128),
   .vg (.xop (.pshufd .xmm5 .xmm5 0))]

/-- Compare each of the 32 indices with the power, two to a mask, storing the 16 masks; gather the first row's entry by them into `rdx`, and step `rdi` to the next row. -/
def gather0 : List Instr :=
  [.vg (.xop (.bin .movdqa .xmm4 .xmm1)),
   .vg (.xop (.bin .movdqa .xmm2 .xmm1)),
   .vg (.xop (.bin .paddd .xmm1 .xmm0)),
   .vg (.xop (.bin .pcmpeqd .xmm0 .xmm5)),
   .vg (.xop (.bin .movdqa .xmm3 .xmm4)),
   .vg (.xop (.bin .paddd .xmm2 .xmm1)),
   .vg (.xop (.bin .pcmpeqd .xmm1 .xmm5)),
   .movdqaStore (m .r10 112) .xmm0,
   .vg (.xop (.bin .movdqa .xmm0 .xmm4)),
   .vg (.xop (.bin .paddd .xmm3 .xmm2)),
   .vg (.xop (.bin .pcmpeqd .xmm2 .xmm5)),
   .movdqaStore (m .r10 128) .xmm1,
   .vg (.xop (.bin .movdqa .xmm1 .xmm4)),
   .vg (.xop (.bin .paddd .xmm0 .xmm3)),
   .vg (.xop (.bin .pcmpeqd .xmm3 .xmm5)),
   .movdqaStore (m .r10 144) .xmm2,
   .vg (.xop (.bin .movdqa .xmm2 .xmm4)),
   .vg (.xop (.bin .paddd .xmm1 .xmm0)),
   .vg (.xop (.bin .pcmpeqd .xmm0 .xmm5)),
   .movdqaStore (m .r10 160) .xmm3,
   .vg (.xop (.bin .movdqa .xmm3 .xmm4)),
   .vg (.xop (.bin .paddd .xmm2 .xmm1)),
   .vg (.xop (.bin .pcmpeqd .xmm1 .xmm5)),
   .movdqaStore (m .r10 176) .xmm0,
   .vg (.xop (.bin .movdqa .xmm0 .xmm4)),
   .vg (.xop (.bin .paddd .xmm3 .xmm2)),
   .vg (.xop (.bin .pcmpeqd .xmm2 .xmm5)),
   .movdqaStore (m .r10 192) .xmm1,
   .vg (.xop (.bin .movdqa .xmm1 .xmm4)),
   .vg (.xop (.bin .paddd .xmm0 .xmm3)),
   .vg (.xop (.bin .pcmpeqd .xmm3 .xmm5)),
   .movdqaStore (m .r10 208) .xmm2,
   .vg (.xop (.bin .movdqa .xmm2 .xmm4)),
   .vg (.xop (.bin .paddd .xmm1 .xmm0)),
   .vg (.xop (.bin .pcmpeqd .xmm0 .xmm5)),
   .movdqaStore (m .r10 224) .xmm3,
   .vg (.xop (.bin .movdqa .xmm3 .xmm4)),
   .vg (.xop (.bin .paddd .xmm2 .xmm1)),
   .vg (.xop (.bin .pcmpeqd .xmm1 .xmm5)),
   .movdqaStore (m .r10 240) .xmm0,
   .vg (.xop (.bin .movdqa .xmm0 .xmm4)),
   .vg (.xop (.bin .paddd .xmm3 .xmm2)),
   .vg (.xop (.bin .pcmpeqd .xmm2 .xmm5)),
   .movdqaStore (m .r10 256) .xmm1,
   .vg (.xop (.bin .movdqa .xmm1 .xmm4)),
   .vg (.xop (.bin .paddd .xmm0 .xmm3)),
   .vg (.xop (.bin .pcmpeqd .xmm3 .xmm5)),
   .movdqaStore (m .r10 272) .xmm2,
   .vg (.xop (.bin .movdqa .xmm2 .xmm4)),
   .vg (.xop (.bin .paddd .xmm1 .xmm0)),
   .vg (.xop (.bin .pcmpeqd .xmm0 .xmm5)),
   .movdqaStore (m .r10 288) .xmm3,
   .vg (.xop (.bin .movdqa .xmm3 .xmm4)),
   .vg (.xop (.bin .paddd .xmm2 .xmm1)),
   .vg (.xop (.bin .pcmpeqd .xmm1 .xmm5)),
   .movdqaStore (m .r10 304) .xmm0,
   .vg (.xop (.bin .paddd .xmm3 .xmm2)),
   .vg (.xop (.bin .pcmpeqd .xmm2 .xmm5)),
   .movdqaStore (m .r10 320) .xmm1,
   .vg (.xop (.bin .pcmpeqd .xmm3 .xmm5)),
   .movdqaStore (m .r10 336) .xmm2,
   .xload .pand .xmm0 (.op (m .rdi 64)),
   .xload .pand .xmm1 (.op (m .rdi 80)),
   .xload .pand .xmm2 (.op (m .rdi 96)),
   .movdqaStore (m .r10 352) .xmm3,
   .xload .pand .xmm3 (.op (m .rdi 112)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .movdqaLoad .xmm4 (m .rdi (-128)),
   .movdqaLoad .xmm5 (m .rdi (-112)),
   .movdqaLoad .xmm2 (m .rdi (-96)),
   .xload .pand .xmm4 (.op (m .r10 112)),
   .movdqaLoad .xmm3 (m .rdi (-80)),
   .xload .pand .xmm5 (.op (m .r10 128)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .xload .pand .xmm2 (.op (m .r10 144)),
   .vg (.xop (.bin .por .xmm1 .xmm5)),
   .xload .pand .xmm3 (.op (m .r10 160)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .movdqaLoad .xmm4 (m .rdi (-64)),
   .movdqaLoad .xmm5 (m .rdi (-48)),
   .movdqaLoad .xmm2 (m .rdi (-32)),
   .xload .pand .xmm4 (.op (m .r10 176)),
   .movdqaLoad .xmm3 (m .rdi (-16)),
   .xload .pand .xmm5 (.op (m .r10 192)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .xload .pand .xmm2 (.op (m .r10 208)),
   .vg (.xop (.bin .por .xmm1 .xmm5)),
   .xload .pand .xmm3 (.op (m .r10 224)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .movdqaLoad .xmm4 (m .rdi 0),
   .movdqaLoad .xmm5 (m .rdi 16),
   .movdqaLoad .xmm2 (m .rdi 32),
   .xload .pand .xmm4 (.op (m .r10 240)),
   .movdqaLoad .xmm3 (m .rdi 48),
   .xload .pand .xmm5 (.op (m .r10 256)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .xload .pand .xmm2 (.op (m .r10 272)),
   .vg (.xop (.bin .por .xmm1 .xmm5)),
   .xload .pand .xmm3 (.op (m .r10 288)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .vg (.xop (.bin .pxor .xmm0 .xmm1)),
   .vg (.xop (.pshufd .xmm1 .xmm0 78)),
   .vg (.xop (.bin .por .xmm0 .xmm1)),
   .lea .rdi (m .rdi 256),
   .vg (.movqR .rdx .xmm0)]

/-- The first pass's first four words, for `b[0]`, as `bn_mulx4x_mont`'s. -/
def body0 : List Instr :=
  [.lea .rbx (m .rsp 104),
   .vg (.mov .r9 (.reg .rdx)),
   .vg (.mulx .rax .r8 (.mem (m .rsi 0))),
   .vg (.mulx .r12 .r11 (.mem (m .rsi 8))),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mulx .r13 .rax (.mem (m .rsi 16))),
   .vg (.alu .adc .r12 (.reg .rax)),
   .vg (.alu .adc .r13 (.imm 0)),
   .vg (.mulx .r14 .rax (.mem (m .rsi 24))),
   .vg (.mov .r15 (.reg .r8)),
   .imulMem .r8 (m .rsp 40),
   .vg (.alu .xor .rbp (.reg .rbp)),
   .vg (.mov .rdx (.reg .r8)),
   .vg (.store (m .rsp 16) .rdi),
   .lea .rsi (m .rsi 32),
   .vg (.adcx .r13 (.reg .rax)),
   .vg (.adcx .r14 (.reg .rbp)),
   .vg (.mulx .r10 .rax (.mem (m .rcx 0))),
   .vg (.adcx .r15 (.reg .rax)),
   .vg (.adox .r10 (.reg .r11)),
   .vg (.mulx .r11 .rax (.mem (m .rcx 8))),
   .vg (.adcx .r10 (.reg .rax)),
   .vg (.adox .r11 (.reg .r12)),
   .vg (.mulx .r12 .rax (.mem (m .rcx 16))),
   .vg (.mov .rdi (.mem (m .rsp 32))),
   .vg (.store (m .rbx (-32)) .r10),
   .vg (.adcx .r11 (.reg .rax)),
   .vg (.adox .r12 (.reg .r13)),
   .vg (.mulx .r15 .rax (.mem (m .rcx 24))),
   .vg (.mov .rdx (.reg .r9)),
   .vg (.store (m .rbx (-24)) .r11),
   .vg (.adcx .r12 (.reg .rax)),
   .vg (.adox .r15 (.reg .rbp)),
   .lea .rcx (m .rcx 32),
   .vg (.store (m .rbx (-16)) .r12),
   .jmpAlign 32]

/-- Four words of the first pass, as `bn_mulx4x_mont`'s. -/
abbrev first : List Instr := Mulx4x.first

/-- The first pass's top word, its carry in `rbp`; rewind `ap`, and load the next row's address. -/
def firstTail : List Instr :=
  [.vg (.mov .rax (.mem (m .rsp 8))),
   .vg (.alu .adc .r15 (.reg .rbp)),
   .lea .rsi (mx .rsi .rax 1 0),
   .vg (.alu .add .r14 (.reg .r15)),
   .vg (.mov .rdi (.mem (m .rsp 16))),
   .vg (.alu .adc .rbp (.reg .rbp)),
   .vg (.store (m .rbx (-8)) .r14),
   .jmpAlign 32]

/-- Gather the next row's entry by the stored masks into `rdx`, and step `rdi` to the row after. -/
def gather : List Instr :=
  [.lea .r10 (m .rbx (-240)),
   .vg (.xop (.bin .pxor .xmm4 .xmm4)),
   .vg (.xop (.bin .pxor .xmm5 .xmm5)),
   .movdqaLoad .xmm0 (m .rdi (-128)),
   .movdqaLoad .xmm1 (m .rdi (-112)),
   .movdqaLoad .xmm2 (m .rdi (-96)),
   .xload .pand .xmm0 (.op (m .r10 256)),
   .movdqaLoad .xmm3 (m .rdi (-80)),
   .xload .pand .xmm1 (.op (m .r10 272)),
   .vg (.xop (.bin .por .xmm4 .xmm0)),
   .xload .pand .xmm2 (.op (m .r10 288)),
   .vg (.xop (.bin .por .xmm5 .xmm1)),
   .xload .pand .xmm3 (.op (m .r10 304)),
   .vg (.xop (.bin .por .xmm4 .xmm2)),
   .vg (.xop (.bin .por .xmm5 .xmm3)),
   .movdqaLoad .xmm0 (m .rdi (-64)),
   .movdqaLoad .xmm1 (m .rdi (-48)),
   .movdqaLoad .xmm2 (m .rdi (-32)),
   .xload .pand .xmm0 (.op (m .r10 320)),
   .movdqaLoad .xmm3 (m .rdi (-16)),
   .xload .pand .xmm1 (.op (m .r10 336)),
   .vg (.xop (.bin .por .xmm4 .xmm0)),
   .xload .pand .xmm2 (.op (m .r10 352)),
   .vg (.xop (.bin .por .xmm5 .xmm1)),
   .xload .pand .xmm3 (.op (m .r10 368)),
   .vg (.xop (.bin .por .xmm4 .xmm2)),
   .vg (.xop (.bin .por .xmm5 .xmm3)),
   .movdqaLoad .xmm0 (m .rdi 0),
   .movdqaLoad .xmm1 (m .rdi 16),
   .movdqaLoad .xmm2 (m .rdi 32),
   .xload .pand .xmm0 (.op (m .r10 384)),
   .movdqaLoad .xmm3 (m .rdi 48),
   .xload .pand .xmm1 (.op (m .r10 400)),
   .vg (.xop (.bin .por .xmm4 .xmm0)),
   .xload .pand .xmm2 (.op (m .r10 416)),
   .vg (.xop (.bin .por .xmm5 .xmm1)),
   .xload .pand .xmm3 (.op (m .r10 432)),
   .vg (.xop (.bin .por .xmm4 .xmm2)),
   .vg (.xop (.bin .por .xmm5 .xmm3)),
   .movdqaLoad .xmm0 (m .rdi 64),
   .movdqaLoad .xmm1 (m .rdi 80),
   .movdqaLoad .xmm2 (m .rdi 96),
   .xload .pand .xmm0 (.op (m .r10 448)),
   .movdqaLoad .xmm3 (m .rdi 112),
   .xload .pand .xmm1 (.op (m .r10 464)),
   .vg (.xop (.bin .por .xmm4 .xmm0)),
   .xload .pand .xmm2 (.op (m .r10 480)),
   .vg (.xop (.bin .por .xmm5 .xmm1)),
   .xload .pand .xmm3 (.op (m .r10 496)),
   .vg (.xop (.bin .por .xmm4 .xmm2)),
   .vg (.xop (.bin .por .xmm5 .xmm3)),
   .vg (.xop (.bin .por .xmm4 .xmm5)),
   .vg (.xop (.pshufd .xmm0 .xmm4 78)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .lea .rdi (m .rdi 256),
   .vg (.movqR .rdx .xmm0)]

/-- An outer pass's first four words, for `b[i]`, storing the last pass's carry above `t` first. -/
def outerHead : List Instr :=
  [.vg (.store (m .rbx 0) .rbp),
   .lea .rbx (mx .rbx .rax 1 32),
   .vg (.mulx .r11 .r8 (.mem (m .rsi 0))),
   .vg (.alu .xor .rbp (.reg .rbp)),
   .vg (.mov .r9 (.reg .rdx)),
   .vg (.mulx .r12 .r14 (.mem (m .rsi 8))),
   .vg (.adox .r8 (.mem (m .rbx (-32)))),
   .vg (.adcx .r11 (.reg .r14)),
   .vg (.mulx .r13 .r15 (.mem (m .rsi 16))),
   .vg (.adox .r11 (.mem (m .rbx (-24)))),
   .vg (.adcx .r12 (.reg .r15)),
   .vg (.mulx .r14 .rdx (.mem (m .rsi 24))),
   .vg (.adox .r12 (.mem (m .rbx (-16)))),
   .vg (.adcx .r13 (.reg .rdx)),
   .lea .rcx (mx .rcx .rax 1 0),
   .lea .rsi (m .rsi 32),
   .vg (.adox .r13 (.mem (m .rbx (-8)))),
   .vg (.adcx .r14 (.reg .rbp)),
   .vg (.adox .r14 (.reg .rbp)),
   .vg (.mov .r15 (.reg .r8)),
   .imulMem .r8 (m .rsp 40),
   .vg (.mov .rdx (.reg .r8)),
   .vg (.alu .xor .rbp (.reg .rbp)),
   .vg (.store (m .rsp 16) .rdi),
   .vg (.mulx .r10 .rax (.mem (m .rcx 0))),
   .vg (.adcx .r15 (.reg .rax)),
   .vg (.adox .r10 (.reg .r11)),
   .vg (.mulx .r11 .rax (.mem (m .rcx 8))),
   .vg (.adcx .r10 (.reg .rax)),
   .vg (.adox .r11 (.reg .r12)),
   .vg (.mulx .r12 .rax (.mem (m .rcx 16))),
   .vg (.adcx .r11 (.reg .rax)),
   .vg (.adox .r12 (.reg .r13)),
   .vg (.mulx .r15 .rax (.mem (m .rcx 24))),
   .vg (.mov .rdx (.reg .r9)),
   .vg (.mov .rdi (.mem (m .rsp 32))),
   .vg (.store (m .rbx (-32)) .r10),
   .vg (.adcx .r12 (.reg .rax)),
   .vg (.store (m .rbx (-24)) .r11),
   .vg (.adox .r15 (.reg .rbp)),
   .vg (.store (m .rbx (-16)) .r12),
   .lea .rcx (m .rcx 32),
   .jmpAlign 32]

/-- Four words of an outer pass: `t = (t + a * b[i] + q * n) / 2^64`. -/
def inner : List Instr :=
  [.vg (.mulx .rax .r10 (.mem (m .rsi 0))),
   .vg (.adcx .r15 (.reg .rbp)),
   .vg (.adox .r10 (.reg .r14)),
   .vg (.mulx .r14 .r11 (.mem (m .rsi 8))),
   .vg (.adcx .r10 (.mem (m .rbx 0))),
   .vg (.adox .r11 (.reg .rax)),
   .vg (.mulx .rax .r12 (.mem (m .rsi 16))),
   .vg (.adcx .r11 (.mem (m .rbx 8))),
   .vg (.adox .r12 (.reg .r14)),
   .vg (.mulx .r14 .r13 (.mem (m .rsi 24))),
   .vg (.mov .rdx (.reg .r8)),
   .vg (.adcx .r12 (.mem (m .rbx 16))),
   .vg (.adox .r13 (.reg .rax)),
   .vg (.adcx .r13 (.mem (m .rbx 24))),
   .vg (.adox .r14 (.reg .rbp)),
   .lea .rsi (m .rsi 32),
   .lea .rbx (m .rbx 32),
   .vg (.adcx .r14 (.reg .rbp)),
   .vg (.adox .r10 (.reg .r15)),
   .vg (.mulx .r15 .rax (.mem (m .rcx 0))),
   .vg (.adcx .r10 (.reg .rax)),
   .vg (.adox .r11 (.reg .r15)),
   .vg (.mulx .r15 .rax (.mem (m .rcx 8))),
   .vg (.adcx .r11 (.reg .rax)),
   .vg (.adox .r12 (.reg .r15)),
   .vg (.mulx .r15 .rax (.mem (m .rcx 16))),
   .vg (.store (m .rbx (-40)) .r10),
   .vg (.adcx .r12 (.reg .rax)),
   .vg (.adox .r13 (.reg .r15)),
   .vg (.store (m .rbx (-32)) .r11),
   .vg (.mulx .r15 .rax (.mem (m .rcx 24))),
   .vg (.mov .rdx (.reg .r9)),
   .lea .rcx (m .rcx 32),
   .vg (.store (m .rbx (-24)) .r12),
   .vg (.adcx .r13 (.reg .rax)),
   .vg (.adox .r15 (.reg .rbp)),
   .vg (.store (m .rbx (-16)) .r13),
   .dec .rdi]

/-- An outer pass's top word, adding the last pass's carry, its own in `rbp`; rewind `ap`; and whether rows are left. -/
def outerTail : List Instr :=
  [.vg (.mov .rax (.mem (m .rsp 8))),
   .vg (.alu .adc .r15 (.reg .rbp)),
   .vg (.alu .sub .rdi (.mem (m .rbx 0))),
   .vg (.mov .rdi (.mem (m .rsp 16))),
   .vg (.mov .r10 (.mem (m .rsp 24))),
   .vg (.alu .adc .r14 (.reg .r15)),
   .lea .rsi (mx .rsi .rax 1 0),
   .vg (.alu .adc .rbp (.reg .rbp)),
   .vg (.store (m .rbx (-8)) .r14),
   .vg (.alu .cmp .rdi (.reg .r10))]

/-- The mask, all ones where `t` carried or its top word exceeds `n`'s: point `rbp` at `n`, `rdi` at `t`, and `rdx` at `rp`, count the subtraction's passes in `rcx`, and load `n`'s first four words, the first less one, as `Postx4x.setup` does. -/
def final : List Instr :=
  [.vg (.mov .r10 (.mem (m .rcx (-8)))),
   .vg (.mov .r8 (.reg .rbp)),
   .vg (.mov .r12 (.mem (mx .rcx .rax 1 0))),
   .lea .rbp (mx .rcx .rax 1 0),
   .vg (.mov .rcx (.reg .rax)),
   .lea .rdi (mx .rbx .rax 1 0),
   .vg (.alu32 .xor .rax (.reg .rax)),
   .vg (.alu .xor .r15 (.reg .r15)),
   .vg (.alu .sub .r10 (.reg .r14)),
   .vg (.alu .adc .r15 (.reg .r15)),
   .vg (.alu .or .r8 (.reg .r15)),
   .sar .rcx 5,
   .vg (.alu .sub .rax (.reg .r8)),
   .vg (.mov .rdx (.mem (m .rsp 64))),
   .dec .r12,
   .vg (.mov .r13 (.mem (m .rbp 8))),
   .vg (.alu .xor .r8 (.reg .r8)),
   .vg (.mov .r14 (.mem (m .rbp 16))),
   .vg (.mov .r15 (.mem (m .rbp 24)))]

/-- An outer pass, for the next row. -/
def pass : Prog isa :=
  .seq (.block gather) (.seq (.block outerHead) (.seq (.loop (.block inner) (.vg .ne)) (.block outerTail)))

/-- The function's body, before its `rep ret`. -/
def prog : Prog isa :=
  .seq (.block setup) <|
  .seq (.block gather0) <|
  .seq (.block body0) <|
  .seq (.loop (.block first) (.vg .ne)) <|
  .seq (.block firstTail) <|
  .seq (.loop pass (.vg .b)) <|
  .seq (.block final) <|
  .seq (.block Postx4x.body) <|
  .seq (.ite (.vg .e) (.block []) (.loop Postx4x.pass (.vg .ne))) <|
  .block [.neg .r9]

end Rind.X86_64.Mulx4xInternal
