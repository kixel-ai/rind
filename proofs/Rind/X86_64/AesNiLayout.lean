module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Abi
public import Rind.Aes
public import Rind.MemoryBytes
public import Rind.X86_64.HashBlocksLayout
@[expose] public section

/-!
# What Rust hands `aes*_encrypt`, `aes*_decrypt`, `aes*_invert` and `aes*_expand`

The single blocks take `n + 1` round keys at RDX, and write 16 bytes at RDI.
Encryption takes its block at RSI, or in RSI and RCX, and decryption in RAX and
RCX. The encryption that returns a word takes its block at RDI and the round keys at RSI. The inverse schedules take the round keys at RSI, and write as many at RDI. The key schedules take the key at RDI, and
write its round keys at RDX. `AesNi` proves the blocks against these terms,
and `AesNiBridge` finds them in the buffers Rust passes.
-/

open VG VG.X86_64 rind.vale rind.x86_64.asm

namespace rind.x86_64.aesNi
open hashBlocks (row)

/-- Rounds 1 to `n` of a cipher on `x`, under round keys `k`. -/
def rounds (step : BitVec 128 → BitVec 128 → BitVec 128) (k : Nat → BitVec 128) (x : BitVec 128) : Nat → BitVec 128
  | 0 => x
  | n + 1 => step (rounds step k x n) (k (n + 1))

/-- A cipher of `n` rounds, the last with `last`. -/
def cipher (step last : BitVec 128 → BitVec 128 → BitVec 128) (n : Nat) (k : Nat → BitVec 128) (x : BitVec 128) :
    BitVec 128 := last (rounds step k (x ^^^ k 0) (n - 1)) (k n)

/-- What both ciphers read and write: the round keys at RDX, and 16 bytes at RDI. -/
structure Buffers (n : Nat) (s : S) : Prop where
  rd : ⟨s.vg.gpr .rdx, 16 * (n + 1)⟩ ∈ s.vg.rd
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, 16⟩]

/-- Rust's entry to an encryption: the block and the round keys shared at RSI
and RDX, and 16 exclusive bytes at RDI. -/
structure EncryptPre (n : Nat) (s : S) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rsi, 16⟩, ⟨s.vg.gpr .rdx, 16 * (n + 1)⟩]
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, 16⟩]

/-- The pointers are public. The block and the round keys are not. -/
def EncryptPublic (s t : S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧ s.vg.gpr .rdx = t.vg.gpr .rdx

/-- Rust's entry to a cipher of a block in registers: the round keys shared at RDX, and 16 exclusive bytes at RDI. -/
structure Pre (n : Nat) (s : S) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rdx, 16 * (n + 1)⟩]
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, 16⟩]

/-- The pointers are public. The block, in registers, and the round keys are not. -/
def Public (s t : S) : Prop := s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rdx = t.vg.gpr .rdx

/-- The 16 bytes at RDI are the cipher's output for `x`, and nothing else changed but XMM0 and XMM1. -/
structure Post (step last : BitVec 128 → BitVec 128 → BitVec 128) (n : Nat) (x : BitVec 128) (s u : S) : Prop where
  gpr : u.vg.gpr = s.vg.gpr
  rest : hashBlocks.rest u = hashBlocks.rest s
  mem : abi.Outside [⟨s.vg.gpr .rdi, 16⟩] s.vg.mem u.vg.mem
  out : u.vg.mem.readW (s.vg.gpr .rdi) 128 = cipher step last n (row s.vg.mem (s.vg.gpr .rdx)) x

/-- Rust's entry to an encryption that returns a word: the block and the round keys shared at RDI and RSI. -/
structure LowPre (n : Nat) (s : S) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rdi, 16⟩, ⟨s.vg.gpr .rsi, 16 * (n + 1)⟩]
  wr : s.vg.wr = []

/-- RAX is the first eight bytes of the cipher's output for `x`, and nothing else changed but XMM0 and XMM1. -/
structure LowPost (step last : BitVec 128 → BitVec 128 → BitVec 128) (n : Nat) (x : BitVec 128) (s u : S) : Prop where
  gpr : ∀ r, r ≠ Reg.rax → u.vg.gpr r = s.vg.gpr r
  rest : hashBlocks.rest u = hashBlocks.rest s
  mem : u.vg.mem = s.vg.mem
  out : u.vg.gpr .rax = (cipher step last n (row s.vg.mem (s.vg.gpr .rsi)) x).setWidth 64

/-- Rust's entry to an inverse schedule: the round keys shared at RSI, and as
many exclusive bytes at RDI. -/
structure InvertPre (n : Nat) (s : S) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rsi, 16 * (n + 1)⟩]
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, 16 * (n + 1)⟩]
  apart : (⟨s.vg.gpr .rsi, 16 * (n + 1)⟩ : Region).Disjoint ⟨s.vg.gpr .rdi, 16 * (n + 1)⟩

/-- The pointers are public. The bytes at them are not. -/
def InvertPublic (s t : S) : Prop := s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi

/-- Round key `i` of the inverse schedule, from the cipher's `k`. -/
def inverse (n : Nat) (k : Nat → BitVec 128) (i : Nat) : BitVec 128 :=
  if i = 0 ∨ i = n then k (n - i) else invMixColumns (k (n - i))

structure InvertPost (n : Nat) (s u : S) : Prop where
  gpr : u.vg.gpr = s.vg.gpr
  rest : hashBlocks.rest u = hashBlocks.rest s
  mem : abi.Outside [⟨s.vg.gpr .rdi, 16 * (n + 1)⟩] s.vg.mem u.vg.mem
  out : ∀ i ≤ n, row u.vg.mem (s.vg.gpr .rdi) i = inverse n (row s.vg.mem (s.vg.gpr .rsi)) i

/-- Rust's entry to a key schedule: the key shared at RDI, and room for its round keys, exclusive, at RDX. -/
structure ExpandPre (alg : Algorithm) (s : S) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rdi, 4 * nk alg⟩]
  wr : s.vg.wr = [⟨s.vg.gpr .rdx, 16 * (nr alg + 1)⟩]

/-- The bytes at RDX are FIPS 197's round keys for the key at RDI. -/
structure ExpandPost (alg : Algorithm) (s u : S) : Prop where
  gpr : ∀ r, r ≠ Reg.rax → u.vg.gpr r = s.vg.gpr r
  rest : hashBlocks.rest u = hashBlocks.rest s
  mem : abi.Outside [⟨s.vg.gpr .rdx, 16 * (nr alg + 1)⟩] s.vg.mem u.vg.mem
  out : ∀ i ≤ nr alg, row u.vg.mem (s.vg.gpr .rdx) i =
    (keyToRoundKeys alg (seqNat8ToSeqNat32LE (memoryBytes s.vg.mem (s.vg.gpr .rdi) (4 * nk alg))))[i]!

end rind.x86_64.aesNi
