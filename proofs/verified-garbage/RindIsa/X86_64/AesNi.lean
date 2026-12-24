-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64.GhashClmul
@[expose] public section

/-!
# The AES-NI single blocks and inverse key schedules of `aes.rs`

`encrypt n` and `decrypt n` are `aes*_encrypt` and `aes*_decrypt`, for a
schedule of `n + 1` round keys at RDX. The block is in RAX and RCX, its first
eight bytes in RAX, and the result goes to RDI. XMM0 holds the state and XMM1
each round key.

`invert n` is `aes*_invert`. It writes the `n + 1` round keys at RSI to RDI in
reverse, all but the first and last through InvMixColumns.
-/

namespace Rind.X86_64.AesNi
open VG VG.X86_64
open Rind.X86_64.GhashClmul (m x)

/-- The block as one vector. -/
def enter : List Instr :=
  [.vg (.xop (.movq .xmm0 .rax)), .vg (.xop (.movq .xmm1 .rcx)), x .punpcklqdq .xmm0 .xmm1]

/-- `op` on the state and round key `i`. -/
def round (op : XBinOp) (i : Nat) : List Instr := [.vg (.movdquLoad .xmm1 (m .rdx (16 * i))), x op .xmm0 .xmm1]

/-- `op` on the state and each of round keys 1 to `n`. -/
def rounds (op : XBinOp) : Nat → List Instr
  | 0 => []
  | n + 1 => rounds op n ++ round op (n + 1)

/-- `n` rounds, the last with `last`, after round key 0. -/
def block (op last : XBinOp) (n : Nat) : Prog isa :=
  .block <| enter ++ (round .pxor 0 ++ (rounds op (n - 1) ++ (round last n ++ [.vg (.movdquStore (m .rdi 0) .xmm0)])))

def encrypt : Nat → Prog isa := block .aesenc .aesenclast
def decrypt : Nat → Prog isa := block .aesdec .aesdeclast

/-- Round key `i` of the inverse schedule. -/
def key (n i : Nat) : List Instr :=
  .vg (.movdquLoad .xmm0 (m .rsi (16 * (n - i : Nat)))) ::
    ((if i = 0 ∨ i = n then [] else [x .aesimc .xmm0 .xmm0]) ++ [.vg (.movdquStore (m .rdi (16 * i)) .xmm0)])

/-- The inverse schedule's first `i` round keys. -/
def keys (n : Nat) : Nat → List Instr
  | 0 => []
  | i + 1 => keys n i ++ key n i

def invert (n : Nat) : Prog isa := .block (keys n (n + 1))

end Rind.X86_64.AesNi
