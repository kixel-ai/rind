module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Abi
public import Rind.GhashSpec
public import Rind.X86_64.AsmLayout
@[expose] public section

/-!
# What Rust hands `ghash::hash_blocks` and `ghash::key_powers`

`hash_blocks` takes the GHASH state at RDI, the key's powers at RSI, and RCX
blocks at RDX. `key_powers` takes the table of powers to fill at RDI.
`HashBlocks` and `KeyPowers` prove the blocks against these terms, and
`HashBlocksBridge` finds them in the buffers Rust passes.
-/

open VG VG.X86_64 Polynomial rind.vale rind.x86_64.asm

namespace rind.x86_64.hashBlocks

/-- Row `i` of a table of 16-byte rows at `a`. -/
def row (mem : Mem) (a : Addr) (i : Nat) : BitVec 128 := mem.readW (a + BitVec.ofNat 64 (16 * i)) 128

/-- The `n` blocks at `a`, each with its first byte the most significant. -/
def blocks (mem : Mem) (a : Addr) (n : Nat) : List (BitVec 128) :=
  (List.range n).map fun i => reverseBytesQuad32 (row mem a i)

/-- The rows hold the powers `n` blocks take, up to H^8 at row 0 and down to H
at row 7, each shifted as Vale's `shift_key_1` does. -/
def Powers (H : Polynomial (ZMod 2)) (n : Nat) (row : Nat → BitVec 128) : Prop :=
  ∀ i < min 8 n, toPoly (row (7 - i)) = shiftKey1 128 gf128ModulusLowTerms (gPower H (i + 1))

/-- Rust's entry: 128 shared bytes at RSI, `16 * n` at RDX, and 16 exclusive ones at RDI. -/
structure Pre (n : Nat) (s : S) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rsi, 128⟩, ⟨s.vg.gpr .rdx, 16 * n⟩]
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, 16⟩]
  len : s.vg.gpr .rcx = BitVec.ofNat 64 n
  pos : 0 < n
  small : 16 * n < 2 ^ 64

/-- The pointers and the number of blocks are public. The state, the powers
and the blocks are not. -/
def Public (s t : S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
    s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rcx = t.vg.gpr .rcx

/-- What the block leaves alone but memory: the general registers it does not
name, `zmm16`–`zmm31`, the masks and MXCSR. -/
def rest (s : S) := (s.vg.ymmH, s.vg.zmmHiH, s.vg.mxcsr, s.k)

/-- The state at RDI is the hash continued over the blocks, for any key whose powers are at RSI. -/
structure Post (n : Nat) (s u : S) : Prop where
  gpr : ∀ r, r ∉ [Reg.rax, .r8, .r9, .rcx, .rdx] → u.vg.gpr r = s.vg.gpr r
  rest : rest u = rest s
  mem : abi.Outside [⟨s.vg.gpr .rdi, 16⟩] s.vg.mem u.vg.mem
  hash : ∀ H, vale.Small H → Powers H n (row s.vg.mem (s.vg.gpr .rsi)) →
    toPoly (reverseBytesQuad32 (u.vg.mem.readW (s.vg.gpr .rdi) 128)) =
      ghashPoly H (toPoly (reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .rdi) 128)))
        ((blocks s.vg.mem (s.vg.gpr .rdx) n).map toPoly)

end rind.x86_64.hashBlocks

namespace rind.x86_64.keyPowers
open hashBlocks (row Powers)

/-- Rust's entry: the table's 128 exclusive bytes at RDI. -/
structure Pre (s : S) : Prop where
  rd : s.vg.rd = []
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, 128⟩]

/-- The pointer is public, and the key is not. -/
def Public (s t : S) : Prop := s.vg.gpr .rdi = t.vg.gpr .rdi

/-- The table at RDI holds every power of the key whose H was in its last row. -/
structure Post (s u : S) : Prop where
  gpr : ∀ r, r ≠ Reg.rax → u.vg.gpr r = s.vg.gpr r
  rest : hashBlocks.rest u = hashBlocks.rest s
  mem : abi.Outside [⟨s.vg.gpr .rdi, 112⟩] s.vg.mem u.vg.mem
  powers : ∀ H, vale.Small H →
    toPoly (row s.vg.mem (s.vg.gpr .rdi) 7) = shiftKey1 128 gf128ModulusLowTerms (gPower H 1) →
    Powers H 8 (row u.vg.mem (s.vg.gpr .rdi))

end rind.x86_64.keyPowers
