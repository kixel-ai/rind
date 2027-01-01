module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.AesNiLayout
@[expose] public section

/-!
# What Rust hands `xor_ctr3`, `xor_ctr5` and `xor_ctr8_asm`

Each takes `n` blocks of data at RDI, `r + 1` round keys at RSI, their number
in RCX, and the first counter block in R8 and RDX. `AesCtr` proves the blocks
against these terms, and `AesCtrBridge` finds them in the buffers Rust passes.
-/

open VG VG.X86_64 rind.vale rind.x86_64.asm

namespace rind.x86_64.aesCtr
open hashBlocks (row)

/-- Counter block `i` after `y`: its last four bytes, big-endian, count modulo 2³². -/
def counter (y : BitVec 128) (i : Nat) : BitVec 128 := reverseBytesQuad32 (inc32 (reverseBytesQuad32 y) i)

/-- FIPS 197's cipher of `r` rounds, under round keys `k`. -/
def cipher (r : Nat) (k : Nat → BitVec 128) (v : BitVec 128) : BitVec 128 :=
  aesNi.cipher evalRound (fun s k => shiftRows (subBytes s) ^^^ k) r k v

/-- Rust's entry: the `r + 1` round keys shared at RSI, and the `n` blocks exclusive at RDI. -/
structure Pre (n r : Nat) (s : S) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rsi, 16 * (r + 1)⟩]
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, 16 * n⟩]
  len : s.vg.gpr .rcx = BitVec.ofNat 64 (r + 1)

/-- The pointers and the number of round keys are public. The counter block,
the round keys and the data are not. -/
def Public (s t : S) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧ s.vg.gpr .rcx = t.vg.gpr .rcx

/-- Each block of data has its keystream added, and no other memory changed. -/
structure Post (n r : Nat) (s u : S) : Prop where
  gpr : ∀ g, g ∉ [Reg.rax, .rcx, .rsi] → u.vg.gpr g = s.vg.gpr g
  rest : hashBlocks.rest u = hashBlocks.rest s
  mem : abi.Outside [⟨s.vg.gpr .rdi, 16 * n⟩] s.vg.mem u.vg.mem
  out : ∀ i < n, row u.vg.mem (s.vg.gpr .rdi) i = row s.vg.mem (s.vg.gpr .rdi) i ^^^
    cipher r (row s.vg.mem (s.vg.gpr .rsi)) (counter (s.vg.gpr .rdx ++ s.vg.gpr .r8) i)

end rind.x86_64.aesCtr
