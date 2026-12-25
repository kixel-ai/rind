-- Copyright 2005-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
public import VerifiedGarbage.Spec.Sha256
public import VerifiedGarbage.Spec.Sha512
@[expose] public section

/-!
# aws-lc's scalar SHA-2 compression

The two System V routines `sha512-x86_64.pl` generates without vector
instructions. They take a state in `rdi`, a message in `rsi` and a
positive block count in `rdx`. Both use the same eight working registers,
a sixteen-word ring of W on the stack, and the top byte of the next
constant as the loop test. The first byte-swap mask follows the constants
and has a zero there.
-/

namespace Rind.X86_64.Sha2

open VG VG.X86_64

/-- Each 128-bit group of constants occurs twice for the two lanes of
the AVX2 routine sharing the table. -/
def duplicate : List (BitVec 64) → List (BitVec 64)
  | a :: b :: xs => a :: b :: a :: b :: duplicate xs
  | xs => xs ++ xs

/-- SHA-256's round constants, byte swap and two half-vector shuffles. -/
def table256 : List (BitVec 64) :=
  duplicate (((List.range 32).map fun i =>
    VG.Spec.Sha256.K (2*i+1) ++ VG.Spec.Sha256.K (2*i)) ++
    [0x0405060700010203, 0x0c0d0e0f08090a0b, 0x0b0a090803020100, 0xffffffffffffffff,
     0xffffffffffffffff, 0x0b0a090803020100])

/-- SHA-512's round constants and byte swap. -/
def table512 : List (BitVec 64) :=
  duplicate (VG.Spec.Sha512.Ks ++ [0x0001020304050607, 0x08090a0b0c0d0e0f])

inductive Path | scalar256 | scalar512
  deriving DecidableEq, Repr

open Path

def Path.bytes (p : Path) : Nat := if p = scalar512 then 8 else 4

def k256Name := "K256"
def k512Name := "K512"

def Path.name (p : Path) : String := if p = scalar512 then k512Name else k256Name

def m (base : Reg) (disp : Nat) : MemOp := { base, disp := disp }

/-- The working register holding variable `j` at the start of round `i`. -/
def r (i j : Nat) : Reg :=
  [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11].getD ((j + 8 - i % 8) % 8) .rax

/-- The pair alternating between Ch's scratch and the next Maj's b xor c. -/
def tmp (i : Nat) : Reg := if i % 2 = 0 then .rdi else .r15

def mov (p : Path) (d : Reg) (s : Src) : Instr :=
  .vg (if p = scalar512 then .mov d s else .mov32 d s)

def store (p : Path) (a : MemOp) (s : Reg) : Instr :=
  .vg (if p = scalar512 then .store a s else .store32 a s)

def alu (p : Path) (op : AluOp) (d : Reg) (s : Src) : Instr :=
  .vg (if p = scalar512 then .alu op d s else .alu32 op d s)

def shift (p : Path) (op : ShiftOp) (d : Reg) (n : Nat) : Instr :=
  .vg (if p = scalar512 then .shift op d n else .shift32 op d n)

def prologue (p : Path) : List Instr :=
  let off := 16 * p.bytes
  [.vg (.mov .rax (.reg .rsp)), .push .rbx, .push .rbp, .push .r12, .push .r13, .push .r14, .push .r15,
   .vg (.shift .shl .rdx 4), .aluRsp .sub (BitVec.ofNat 32 (off + 32)),
   .lea .rdx { base := .rsi, index := some .rdx, scale := p.bytes }, .aluRsp .and (-64),
   .vg (.store (m .rsp off) .rdi), .vg (.store (m .rsp (off+8)) .rsi),
   .vg (.store (m .rsp (off+16)) .rdx), .vg (.store (m .rsp (off+24)) .rax)] ++
  ((List.range 8).map fun i => mov p (r 0 i) (.mem (m .rdi (p.bytes * i)))) ++ [.jmpAlign 16]

def epilogue (p : Path) : List Instr :=
  [.vg (.mov .rsi (.mem (m .rsp (16 * p.bytes + 24)))),
   .vg (.mov .r15 (.mem { base := .rsi, disp := -48 })), .vg (.mov .r14 (.mem { base := .rsi, disp := -40 })),
   .vg (.mov .r13 (.mem { base := .rsi, disp := -32 })), .vg (.mov .r12 (.mem { base := .rsi, disp := -24 })),
   .vg (.mov .rbp (.mem { base := .rsi, disp := -16 })), .vg (.mov .rbx (.mem { base := .rsi, disp := -8 })),
   .leaRsp (m .rsi 0)]

/-- The scalar schedule loop adds the preceding round's pending Σ₀
between the loads and shifts of the next word. -/
def expand (p : Path) (i : Nat) : List Instr :=
  let w := p.bytes
  let t := tmp (i+1)
  let slot := fun j => m .rsp (w * ((i+j) % 16))
  let n := fun a b : Nat => if p = scalar512 then b else a
  [mov p .r13 (.mem (slot 1)), mov p t (.mem (slot 14)), mov p .r12 (.reg .r13),
   shift p .ror .r13 (n 11 7), alu p .add (r i 0) (.reg .r14), mov p .r14 (.reg t),
   shift p .ror t (n 2 42), alu p .xor .r13 (.reg .r12), shift p .shr .r12 (n 3 7),
   shift p .ror .r13 (n 7 1), alu p .xor t (.reg .r14), shift p .shr .r14 (n 10 6),
   shift p .ror t (n 17 19), alu p .xor .r12 (.reg .r13), alu p .xor t (.reg .r14),
   alu p .add .r12 (.mem (slot 9)), alu p .add .r12 (.mem (slot 0)), mov p .r13 (.reg (r i 4)),
   alu p .add .r12 (.reg t), mov p .r14 (.reg (r i 0))]

/-- The common part from the first rotate up to the table advance.
At its end r14 still holds Σ₀, to be added to the next a. -/
def scalarCore (p : Path) (i : Nat) : List Instr :=
  let a := r i 0
  let b := r i 1
  let d := r i 3
  let e := r i 4
  let g := r i 6
  let h := r i 7
  let t := tmp (i+1)
  let u := tmp i
  let n := fun x y : Nat => if p = scalar512 then y else x
  let w := p.bytes
  let stride := if (i+1) % (16 / w) = 0 then w + 16 else w
  [shift p .ror .r13 (n 14 23), mov p t (.reg (r i 5)), alu p .xor .r13 (.reg e),
   shift p .ror .r14 (n 9 5), alu p .xor t (.reg g), store p (m .rsp (w*i)) .r12,
   alu p .xor .r14 (.reg a), alu p .and t (.reg e), shift p .ror .r13 (n 5 4),
   alu p .add .r12 (.reg h), alu p .xor t (.reg g), shift p .ror .r14 (n 11 6),
   alu p .xor .r13 (.reg e), alu p .add .r12 (.reg t), mov p t (.reg a),
   alu p .add .r12 (.mem (m .rbp 0)), alu p .xor .r14 (.reg a), alu p .xor t (.reg b),
   shift p .ror .r13 (n 6 14), mov p h (.reg b), alu p .and u (.reg t),
   shift p .ror .r14 (n 2 28), alu p .add .r12 (.reg .r13), alu p .xor h (.reg u),
   alu p .add d (.reg .r12), alu p .add h (.reg .r12), .lea .rbp (m .rbp stride)]

/-- A scalar round, leaving the last addition to the following round
from round 15 on. The constant pointer skips each duplicate group. -/
def scalarRound (p : Path) (initial : Bool) (i : Nat) : List Instr :=
  let a := r i 0
  let e := r i 4
  let w := p.bytes
  (if initial then
    [mov p .r12 (.mem (m .rsi (w*i))), mov p .r13 (.reg e), mov p .r14 (.reg a),
     .vg (if p = scalar512 then .bswap .r12 else .bswap32 .r12)]
   else expand p i) ++
  scalarCore p i ++
  (if initial && i < 15 then [alu p .add (r i 7) (.reg .r14)] else [])

def scalarHead (p : Path) : List Instr :=
  [mov p .rdi (.reg .rbx), .leaSym .rbp ⟨p.name, 0⟩, alu p .xor .rdi (.reg .rcx)] ++
  (List.range 16).flatMap (scalarRound p true) ++ [.jmpAlign 16]

def scalarBody (p : Path) : List Instr :=
  (List.range 16).flatMap (scalarRound p false) ++ [.cmpByteZero (m .rbp (p.bytes - 1))]

/-- Accumulate the eight working registers in the state, saving the
carry of the end-pointer comparison across the stores. -/
def feedForward (p : Path) : List Instr :=
  let off := 16 * p.bytes
  [.vg (.mov .rdi (.mem (m .rsp off))), alu p .add .rax (.reg .r14), .lea .rsi (m .rsi off)] ++
  ((List.range 8).map fun i => alu p .add (r 0 i) (.mem (m .rdi (p.bytes*i)))) ++ [.vg (.alu .cmp .rsi (.mem (m .rsp (off+16))))] ++
  ((List.range 8).map fun i => store p (m .rdi (p.bytes*i)) (r 0 i))

def block (p : Path) : Prog isa :=
  .seq (.block (scalarHead p)) (.seq (.loop (.block (scalarBody p)) (.vg .ne)) (.block (feedForward p)))

/-- The assembly up to the final rep ret. -/
def prog (p : Path) : Prog isa :=
  .seq (.block (prologue p)) (.seq (.loop (block p) (.vg .b)) (.block (epilogue p)))

end Rind.X86_64.Sha2
