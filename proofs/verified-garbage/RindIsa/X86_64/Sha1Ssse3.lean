-- Copyright 2006-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.Sha2
@[expose] public section

/-!
# aws-lc's SSSE3 SHA-1 compression

The System V routine that aws-lc's `sha1-x86_64.pl` generates for CPUs with
SSSE3 but not AVX. It takes a state in `rdi`, a message in `rsi` and a positive
block count in `rdx`. Five registers rotate through a to e, `esi` and `edi`
alternate as the scratch of the round function, and the last sixteen words of
W + K stay on the stack. The vector instructions compute the schedule four
words at a time, one group of rounds ahead of the additions that read it.

The loop is entered in the middle: the prologue prepares the first block's
first twelve words, and rounds 68 to 79 of each block but the last prepare the
next block's.
-/

namespace Rind.X86_64.Sha1Ssse3

open VG VG.X86_64

/-- The round constants, each eight times, then the byte swap of a word, twice. -/
def table : List (BitVec 64) :=
  List.replicate 4 0x5a8279995a827999 ++ List.replicate 4 0x6ed9eba16ed9eba1 ++
  List.replicate 4 0x8f1bbcdc8f1bbcdc ++ List.replicate 4 0xca62c1d6ca62c1d6 ++
  [0x0405060700010203, 0x0c0d0e0f08090a0b, 0x0405060700010203, 0x0c0d0e0f08090a0b]

def tableName := "K_XX_XX"

def m (base : Reg) (disp : Int) : MemOp := { base, disp := disp }

/-- The register holding working variable `j`, from a to e, at the start of round `i`. -/
def v (i j : Nat) : Reg := [.rax, .rbx, .rcx, .rdx, .rbp].getD ((j + 5 - i % 5) % 5) .rax

/-- The scratch register round `i` adds. It prepares `t (i + 1)` for the next round. -/
def t (i : Nat) : Reg := if i % 2 = 0 then .rsi else .rdi

/-- The stack slot of W[i] + K. -/
def slot (i : Nat) : MemOp := m .rsp ↑(4 * (i % 16))

def mov (d : Reg) (s : Src) : Instr := .vg (.mov32 d s)
def store (a : MemOp) (s : Reg) : Instr := .vg (.store32 a s)
def alu (op : AluOp) (d s : Reg) : Instr := .vg (.alu32 op d (.reg s))
def ror (d : Reg) (n : Nat) : Instr := .vg (.shift32 .ror d n)
def addWord (i : Nat) : Instr := .vg (.alu32 .add (v i 4) (.mem (slot i)))

/-- Rounds 0 to 19. Each leaves b & (c ^ d) for the next, which adds the d
of Ch's `d ^ (b & (c ^ d))`. Rounds 18 and 19 make way for Parity. -/
def choose (i : Nat) : List Instr :=
  if i < 19 then
    [addWord i, alu .xor (v i 1) (v i 2), .rol32 (v i 0) 5, alu .add (v i 4) (t i),
     alu .and (t (i + 1)) (v i 1), alu .xor (v i 1) (v i 2), alu .add (v i 4) (v i 0)] ++
    if i < 18 then [ror (v i 0) 7, alu .xor (t (i + 1)) (v i 2), mov (t i) (.reg (v i 4))] else []
  else
    [addWord i, alu .xor (t i) (v i 3), mov (t (i + 1)) (.reg (v i 0)), .rol32 (v i 0) 5,
     alu .add (v i 4) (t i), alu .xor (t (i + 1)) (v i 2), ror (v i 1) 7, alu .add (v i 4) (v i 0)]

/-- Rounds 20 to 38 and 60 to 79. The scratch register enters as b ^ d. -/
def parity (i : Nat) : List Instr :=
  [addWord i, alu .xor (t i) (v i 2), mov (t (i + 1)) (.reg (v i 0)), .rol32 (v i 0) 5,
   alu .add (v i 4) (t i)] ++
  (if i < 79 then [alu .xor (t (i + 1)) (v i 2)] else []) ++ [ror (v i 1) 7, alu .add (v i 4) (v i 0)]

/-- Rounds 39 to 59, with Maj as `c ^ ((b ^ c) & (c ^ d))`. The scratch
register enters as b ^ c and c's register as c ^ d. -/
def majority (i : Nat) : List Instr :=
  [addWord i] ++ (if i = 39 then [] else [alu .and (t i) (v i 2), alu .xor (v i 2) (v i 3)]) ++
  [ror (v i 1) 7, mov (t (i + 1)) (.reg (v i 0)), alu .xor (t i) (v i 2), .rol32 (v i 0) 5,
   alu .add (v i 4) (t i)] ++
  (if i = 59 then [alu .xor (t (i + 1)) (v i 2)]
   else [alu .xor (t (i + 1)) (v i 1), alu .xor (v i 1) (v i 2)]) ++ [alu .add (v i 4) (v i 0)]

def round (i : Nat) : List Instr :=
  if i < 20 then choose i else if 39 ≤ i ∧ i < 60 then majority i else parity i

def rounds (j : Nat) : List Instr := (List.range 4).flatMap fun i => round (4 * j + i)

def x (op : XOp) : Instr := .vg (.xop op)
def bin (op : XBinOp) (d s : XReg) : Instr := x (.bin op d s)
def shift (op : XShiftOp) (d : XReg) (n : BitVec 8) : Instr := x (.shift op d n)

/-- The register of schedule group `j`. Group `j + 4` starts from group `j - 4`'s. -/
def w (j : Nat) : XReg :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7].getD (j % 8) .xmm0

/-- Three scratch registers in rotation: a partial sum of the new group, the
last group with its constant added, and the next constant. -/
def y (j : Nat) : XReg := [.xmm8, .xmm9, .xmm10].getD (j % 3) .xmm8

/-- Load the constant of rounds 20`k` to 20`k` + 19. -/
def key (d : XReg) (k : Nat) : Instr := .movdqaLoad d (m .r14 (32 * k - 64))
def save (j : Nat) (r : XReg) : Instr := .movdqaStore (m .rsp ↑(16 * (j % 4))) r

/-- Words 16 to 31, by SHA-1's own recurrence. The top word needs the group's
lowest, whose share is added at the end. Group `j + 4` comes with rounds `4j`. -/
def expand (j : Nat) : List Instr :=
  let n := w (j + 4)
  let a := y j
  let b := y (j + 1)
  let c := y (j + 2)
  [bin .punpcklqdq n (w (j + 1)), shift .psrldq a 4, bin .pxor n (w j), bin .pxor a (w (j + 2)),
   bin .pxor n a, save (j + 3) b, bin .movdqa c n, bin .movdqa a n, shift .pslldq c 12, bin .paddd n n,
   shift .psrld a 31, bin .movdqa b c, shift .psrld c 30, bin .por n a, shift .pslld b 2, bin .pxor n c,
   key c ((j + 4) / 5), bin .pxor n b] ++
  if j < 3 then [x (.pshufd (w (j + 5)) (w (j + 1)) 238), bin .movdqa b n, bin .paddd c n]
  else [x (.pshufd b (w (j + 3)) 238), bin .pxor (w (j + 5)) (w (j + 1))]

/-- Words 32 to 79, by the recurrence unrolled once, which has no such dependence. -/
def extend (j : Nat) : List Instr :=
  let n := w (j + 4)
  let a := y j
  let b := y (j + 1)
  let c := y (j + 2)
  [bin .punpcklqdq a (w (j + 3)), bin .pxor n (w (j + 5)),
   if j % 5 = 1 then key c ((j + 4) / 5) else bin .movdqa c b,
   bin .paddd b (w (j + 3)), bin .pxor n a, bin .movdqa a n, save (j + 3) b, shift .pslld n 2,
   shift .psrld a 30, bin .por n a] ++
  if j < 15 then [x (.pshufd b (w (j + 3)) 238), bin .pxor (w (j + 5)) (w (j + 1))] else []

/-- The vector instructions among rounds `4j` to `4j + 3`. The last three
groups swap the next block's words and add its first constant. -/
def schedule (j : Nat) : List Instr :=
  if j < 4 then expand j else if j < 16 then extend j
  else if j = 16 then [bin .paddd (y (j + 1)) (w (j + 3)), save (j + 3) (y (j + 1))]
  else [bin .pshufb (w (j - 16)) .xmm6, bin .paddd (w (j - 17)) .xmm9, save (j - 17) (w (j - 17)),
        bin .psubd (w (j - 17)) .xmm9]

/-- The scalar instructions before each vector one. -/
def gaps (j : Nat) : List Nat :=
  if j < 3 then [1, 3, 2, 2, 3, 2, 2, 3, 1, 0, 2, 3, 2, 2, 3, 0, 1, 3, 3, 1, 0]
  else if j = 3 then [1, 3, 2, 2, 3, 2, 2, 3, 1, 0, 2, 3, 2, 2, 3, 0, 1, 3, 0, 3]
  else if j = 4 then [1, 2, 2, 1, 1, 4, 2, 3, 2, 3, 2, 12]
  else if j < 9 ∨ j = 15 then [2, 2, 2, 1, 1, 4, 2, 3, 2, 4, 2, 7]
  else if j = 9 then [2, 2, 2, 1, 1, 4, 2, 3, 2, 4, 2, 8]
  else if j < 14 then [4, 2, 2, 1, 1, 5, 2, 3, 2, 3, 4, 15]
  else if j = 14 then [4, 2, 2, 1, 1, 5, 2, 3, 2, 3, 4, 14]
  else if j = 16 then [4, 2] else [3, 4, 4, 4]

def group (j : Nat) : List Instr := Sha2.interleave (gaps j) (schedule j) (rounds j)

/-- Load a block, and the byte swap and first constant to prepare it. -/
def fetch : List Instr :=
  [.movdqaLoad .xmm6 (m .r14 64), .movdqaLoad .xmm9 (m .r14 (-64))] ++
  (List.range 4).map fun j => .vg (.movdquLoad (w j) (m .r9 ↑(16 * j)))

def next : Instr := .vg (.alu .add .r9 (.imm 64))

/-- The last register round 0 needs before its first group: b & (c ^ d). -/
def ready : List Instr := [mov .rdi (.reg .rcx), alu .xor .rdi .rdx, alu .and .rsi .rdi]

def saveFrame : List Instr :=
  [.vg (.mov .r11 (.reg .rsp)), .push .rbx, .push .rbp, .push .r12, .push .r13, .push .r14,
   .leaRsp (m .rsp (-64)), .aluRsp .and (-64)]

def load (j : Nat) : Instr := mov (v 0 j) (.mem (m .r8 ↑(4 * j)))

/-- The state, and the ends of the message. -/
def setup : List Instr :=
  [.vg (.mov .r8 (.reg .rdi)), .vg (.mov .r9 (.reg .rsi)), .vg (.mov .r10 (.reg .rdx)),
   .vg (.shift .shl .r10 6), .vg (.alu .add .r10 (.reg .r9)), .leaSym .r14 ⟨tableName, 64⟩,
   load 0, load 1, load 2, load 3, mov .rsi (.reg .rbx), load 4] ++ ready

/-- Swap the first block and add the constant to its first three groups. -/
def prepare : List Instr :=
  fetch ++
  [bin .pshufb .xmm0 .xmm6, bin .pshufb .xmm1 .xmm6, bin .pshufb .xmm2 .xmm6, next,
   bin .paddd .xmm0 .xmm9, bin .pshufb .xmm3 .xmm6, bin .paddd .xmm1 .xmm9, bin .paddd .xmm2 .xmm9,
   save 0 .xmm0, bin .psubd .xmm0 .xmm9, save 1 .xmm1, bin .psubd .xmm1 .xmm9,
   save 2 .xmm2, bin .psubd .xmm2 .xmm9]

def prologue : List Instr := saveFrame ++ setup ++ prepare ++ [.jmpAlign 16]

/-- Rounds 0 to 67, up to the test for another block. -/
def main : List Instr :=
  [ror .rbx 2, x (.pshufd .xmm4 .xmm0 238), alu .xor .rsi .rdx, bin .movdqa .xmm8 .xmm3,
   bin .paddd .xmm9 .xmm3, mov .rdi (.reg .rax)] ++
  (List.range 17).flatMap group ++ [.vg (.alu .cmp .r9 (.reg .r10))]

def addState (d : Reg) (j : Nat) : Instr := .vg (.alu32 .add d (.mem (m .r8 ↑(4 * j))))
def saveState (d : Reg) (j : Nat) : Instr := store (m .r8 ↑(4 * j)) d

/-- Rounds 68 to 79 while preparing the next block, then the new state, whose
b goes back to its first register. -/
def again : List Instr :=
  fetch ++ [bin .pshufb .xmm0 .xmm6, next] ++ (List.range 3).flatMap (fun j => group (17 + j)) ++
  [addState .rax 0, addState .rsi 1, addState .rcx 2, addState .rdx 3, saveState .rax 0,
   addState .rbp 4, saveState .rsi 1, mov .rbx (.reg .rsi), saveState .rcx 2, mov .rdi (.reg .rcx),
   saveState .rdx 3, alu .xor .rdi .rdx, saveState .rbp 4, alu .and .rsi .rdi]

/-- Rounds 68 to 79 of the last block, its state, and the caller's registers. -/
def finish : List Instr :=
  (List.range 3).flatMap (fun j => rounds (17 + j)) ++
  [addState .rax 0, addState .rsi 1, addState .rcx 2, saveState .rax 0, addState .rdx 3,
   saveState .rsi 1, addState .rbp 4, saveState .rcx 2, saveState .rdx 3, saveState .rbp 4,
   .vg (.mov .r14 (.mem (m .r11 (-40)))), .vg (.mov .r13 (.mem (m .r11 (-32)))),
   .vg (.mov .r12 (.mem (m .r11 (-24)))), .vg (.mov .rbp (.mem (m .r11 (-16)))),
   .vg (.mov .rbx (.mem (m .r11 (-8)))), .leaRsp (m .r11 0)]

/-- The assembly up to the final rep ret. -/
def prog : Prog isa :=
  .seq (.seq (.seq (.block prologue)
    (.seq (.block main) (.ite (.vg .ne) (.loop (.seq (.block again) (.block main)) (.vg .ne)) (.block []))))
    (.block [.align 16])) (.block finish)

end Rind.X86_64.Sha1Ssse3
