module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Abi
public import Rind.X86_64.AsmLayout
public import Rind.Argon2.Types
public import RindIsa.X86_64.Argon2Ssse3
@[expose] public section

namespace Rind.Argon2.Ssse3
open Aeneas Aeneas.Std rind.argon2.low.generic.argon2
local notation "V" => BitVec 128

def mask24 : V := (Rind.X86_64.static128 Rind.X86_64.Argon2Avx2.rot24).getD 0
def mask16 : V := (Rind.X86_64.static128 Rind.X86_64.Argon2Avx2.rot16).getD 0

def pack (a b : U64) : V := b.bv ++ a.bv

abbrev Vectors := Fin 64 → BitVec 128

def load (b : Argon2Block) : Vectors := fun i =>
  pack b.val[2 * i.val]! b.val[2 * i.val + 1]!

end Rind.Argon2.Ssse3

open VG VG.X86_64 Rind.X86_64.Argon2Ssse3 rind.x86_64.asm
open Rind.X86_64.Argon2Avx2 (rot24Name rot16Name)
open Rind.Argon2.Ssse3 rind.argon2.low.generic.argon2
namespace rind.x86_64.argon2ssse3asm

abbrev Vector := BitVec 128

def fp (s : S) := s.vg.gpr .rsp - 8
def aligned (s : S) := fp s &&& 0xffffffffffffffe0
def base (s : S) := aligned s - 2048
def depth (s : S) := (s.vg.gpr .rsp).toNat - (base s).toNat
def ptr (a : Addr) (i : Nat) := a + BitVec.ofNat 64 (16 * i)
def blockAt (m : Mem) (a : Addr) : Vectors := fun i => m.readW (ptr a i.val) 128

/-- The input blocks may alias one another. Set mode has no constraint on
the initial contents of the output. The stack starts with the return address. -/
structure Layout (s : S) (x y : Argon2Block) (out : Option Argon2Block) : Prop where
  stack : s.vg.wr = [⟨s.vg.gpr .rsp, 8⟩, ⟨s.vg.gpr .rdi, 1024⟩]
  space : s.lo.toNat + 2087 ≤ (s.vg.gpr .rsp).toNat
  inputs : ∀ r ∈ [Reg.rsi, .rdx], InRegions s.vg.rd (s.vg.gpr r) 1024
  align : ∀ r ∈ [Reg.rdi, .rsi, .rdx], (s.vg.gpr r).toNat % 16 = 0
  apart : ∀ r ∈ [Reg.rdi, .rsi, .rdx],
    Region.Disjoint ⟨s.vg.gpr r, 1024⟩ ⟨base s, depth s + 8⟩
  statics : ∀ n ∈ [rot24Name, rot16Name],
    InRegions s.vg.rd (s.vg.syms n) 16 ∧ (s.vg.syms n).toNat % 16 = 0 ∧
    Region.Disjoint ⟨s.vg.syms n, 16⟩ ⟨fp s, 8⟩
  rot24Bytes : s.vg.mem.readW (s.vg.syms rot24Name) 128 = mask24
  rot16Bytes : s.vg.mem.readW (s.vg.syms rot16Name) 128 = mask16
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

end rind.x86_64.argon2ssse3asm
