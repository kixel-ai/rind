module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Abi
public import Rind.X86_64.AsmLayout
public import Rind.Argon2.Types
public import RindIsa.X86_64.Argon2Avx512
@[expose] public section

namespace Rind.Argon2.Avx512
open Aeneas Aeneas.Std rind.argon2.low.generic.argon2
local notation "V" => BitVec 512

/-- Eight successive words, the first in the low bits. -/
def pack (a b c d e f g h : U64) : V :=
  h.bv ++ g.bv ++ f.bv ++ e.bv ++ d.bv ++ c.bv ++ b.bv ++ a.bv

abbrev Vectors := Fin 16 → BitVec 512

def load (b : Argon2Block) : Vectors := fun i =>
  let j := 8 * i.val
  pack b.val[j]! b.val[j + 1]! b.val[j + 2]! b.val[j + 3]!
    b.val[j + 4]! b.val[j + 5]! b.val[j + 6]! b.val[j + 7]!

end Rind.Argon2.Avx512

open VG VG.X86_64 Rind.X86_64.Argon2Avx512 rind.x86_64.asm
open Rind.Argon2.Avx512 rind.argon2.low.generic.argon2
namespace rind.x86_64.argon2avx512asm

abbrev Vector := BitVec 512

def fp (s : S) := s.vg.gpr .rsp - 8
def aligned (s : S) := fp s &&& 0xffffffffffffffc0
def base (s : S) := aligned s - 2048
def depth (s : S) := (s.vg.gpr .rsp).toNat - (base s).toNat
def ptr (a : Addr) (i : Nat) := a + BitVec.ofNat 64 (64 * i)
def blockAt (m : Mem) (a : Addr) : Vectors := fun i => m.readW (ptr a i.val) 512

/-- The input blocks may alias one another. Set mode has no constraint on
the initial contents of the output. The stack starts with the return
address. Every access is an unaligned `vmovdqu32` or EVEX memory operand,
so no block needs an alignment. -/
structure Layout (s : S) (x y : Argon2Block) (out : Option Argon2Block) : Prop where
  stack : s.vg.wr = [⟨s.vg.gpr .rsp, 8⟩, ⟨s.vg.gpr .rdi, 1024⟩]
  space : s.lo.toNat + 2119 ≤ (s.vg.gpr .rsp).toNat
  inputs : ∀ r ∈ [Reg.rsi, .rdx], InRegions s.vg.rd (s.vg.gpr r) 1024
  apart : ∀ r ∈ [Reg.rdi, .rsi, .rdx],
    Region.Disjoint ⟨s.vg.gpr r, 1024⟩ ⟨base s, depth s + 8⟩
  xBytes : blockAt s.vg.mem (s.vg.gpr .rsi) = load x
  yBytes : blockAt s.vg.mem (s.vg.gpr .rdx) = load y
  oldBytes : ∀ old, out = some old → blockAt s.vg.mem (s.vg.gpr .rdi) = load old
  mode : s.vg.gpr .rcx = if out.isSome then 1 else 0

def Preserved (s t : S) :=
  (∀ r ∈ [Reg.rbp, .rbx, .r12, .r13, .r14, .r15, .rsp], t.vg.gpr r = s.vg.gpr r) ∧
  t.vg.wr = s.vg.wr ∧ t.vg.rd = s.vg.rd ∧ t.vg.mxcsr = s.vg.mxcsr ∧ t.lo = s.lo ∧
  abi.Outside [⟨base s, depth s⟩, ⟨s.vg.gpr .rdi, 1024⟩] s.vg.mem t.vg.mem

/-- The Rust call consumes three borrows and the public output mode. -/
opaque compress (x y : Argon2Block) (out : Option Argon2Block) : Aeneas.Std.Result Argon2Block

def invocation (x y : Argon2Block) (out : Option Argon2Block) : abi.Call I Argon2Block where
  rust := compress x y out
  code := prog
  entry := fun s => Layout s x y out
  frame := Preserved
  output := fun s t r => load r = blockAt t.vg.mem (s.vg.gpr .rdi)

end rind.x86_64.argon2avx512asm
