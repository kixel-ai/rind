-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
-- Copyright (c) Individual contributors.

module
public import RindIsa.X86_64.Vpaes
@[expose] public section

/-!
# The AES-NI single blocks and key schedules of `aes.rs`

`encrypt n` and `decrypt n` are `aes*_encrypt_asm` and `aes*_decrypt`, for a
schedule of `n + 1` round keys at RDX. The block to encrypt is at RSI. The one
to decrypt is in RAX and RCX, its first eight bytes in RAX. `encryptWords n` is
`aes*_encrypt_words_asm`, which takes its block in RSI and RCX. The result goes to
RDI. XMM0 holds the state and XMM1 each round key. `encryptLow n` is
`aes*_encrypt_low_asm`, which takes its block at RDI and its round keys at RSI,
and returns the first eight bytes of the result in RAX.

`invert n` is `aes*_invert`. It writes the `n + 1` round keys at RSI to RDI in
reverse, all but the first and last through InvMixColumns.

`expand128`, `expand192` and `expand256` are `aes*_expand`. They write the
round keys of the key at RDI to RDX, four or six words a step. XMM1 and XMM2
hold the last words, XMM5 to XMM14 the round constants, and XMM0 a byte shuffle
that spreads one word, rotated by a byte, to every word. Their instructions
are pyca/verified-garbage's (commit c692639e134fb199aac147ef6883c4f064390d62),
Copyright (c) Individual contributors, licensed Apache-2.0 OR BSD-3-Clause,
but that `expand192` loads the key's last two words alone and stores each round
key whole, in XMM13 those that straddle two steps.
-/

namespace Rind.X86_64.AesNi
open VG VG.X86_64
open Rind.X86_64.Vpaes (m x)

/-- The block at RSI. -/
def loaded : List Instr := [.vg (.movdquLoad .xmm0 (m .rsi 0))]

/-- The block in `first` and RCX as one vector. -/
def joined (first : Reg) : List Instr :=
  [.vg (.xop (.movq .xmm0 first)), .vg (.xop (.movq .xmm1 .rcx)), x .punpcklqdq .xmm0 .xmm1]

/-- `op` on the state and round key `i`, of those at `keys`. -/
def round (op : XBinOp) (i : Nat) (keys : Reg := .rdx) : List Instr :=
  [.vg (.movdquLoad .xmm1 (m keys (16 * i))), x op .xmm0 .xmm1]

/-- `op` on the state and each of round keys 1 to `n`. -/
def rounds (op : XBinOp) (n : Nat) (keys : Reg := .rdx) : List Instr :=
  match n with
  | 0 => []
  | n + 1 => rounds op n keys ++ round op (n + 1) keys

/-- `n` rounds, the last with `last`, after round key 0 is added to the block that `enter` puts in XMM0. -/
def block (enter : List Instr) (op last : XBinOp) (n : Nat) : Prog isa :=
  .block <| enter ++ (round .pxor 0 ++ (rounds op (n - 1) ++ (round last n ++ [.vg (.movdquStore (m .rdi 0) .xmm0)])))

def encrypt : Nat → Prog isa := block loaded .aesenc .aesenclast
def encryptWords : Nat → Prog isa := block (joined .rsi) .aesenc .aesenclast
def decrypt : Nat → Prog isa := block (joined .rax) .aesdec .aesdeclast

def encryptLow (n : Nat) : Prog isa :=
  .block <| .vg (.movdquLoad .xmm0 (m .rdi 0)) :: (round .pxor 0 .rsi ++ (rounds .aesenc (n - 1) .rsi ++
    (round .aesenclast n .rsi ++ [.vg (.movqR .rax .xmm0)])))

/-- Round key `i` of the inverse schedule. -/
def key (n i : Nat) : List Instr :=
  .vg (.movdquLoad .xmm0 (m .rsi (16 * (n - i : Nat)))) ::
    ((if i = 0 ∨ i = n then [] else [x .aesimc .xmm0 .xmm0]) ++ [.vg (.movdquStore (m .rdi (16 * i)) .xmm0)])

/-- The inverse schedule's first `i` round keys. -/
def keys (n : Nat) : Nat → List Instr
  | 0 => []
  | i + 1 => keys n i ++ key n i

def invert (n : Nat) : Prog isa := .block (keys n (n + 1))

def shift (op : XShiftOp) (d : XReg) (n : Nat) : Instr := .vg (.xop (.shift op d n))
def load (d : XReg) (b : Reg) (off : Nat) : Instr := .vg (.movdquLoad d (m b off))
def store (d : XReg) (off : Nat) : Instr := .vg (.movdquStore (m .rdx off) d)

/-- The register with round constant `k + 1` in every word. -/
def rcon (k : Nat) : XReg :=
  [.xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13].getD k .xmm14

/-- Constants 1 to 0x80, each twice the last. -/
def rcons : List Instr :=
  [x .pcmpeqd .xmm5 .xmm5, shift .psrld .xmm5 31] ++
    (List.range 7).flatMap fun k => [x .movdqa (rcon (k + 1)) (rcon k), x .paddd (rcon (k + 1)) (rcon (k + 1))]

/-- XMM0 is `half` twice. -/
def shuffle (half : BitVec 64) : List Instr :=
  [.vg (.movImm64 .rax half), .vg (.xop (.movq .xmm0 .rax)), x .punpcklqdq .xmm0 .xmm0]

/-- `d`'s four words, each added to those after it, and XMM3 added to all. -/
def mix (d : XReg) : List Instr :=
  [x .movdqa .xmm4 d, shift .pslldq .xmm4 4, x .pxor d .xmm4, x .movdqa .xmm4 d, shift .pslldq .xmm4 8,
   x .pxor d .xmm4, x .pxor d .xmm3]

/-- `d` is the next four words, from `s`'s last, rotated and substituted, and round constant `k + 1`. -/
def rotated (d s : XReg) (k : Nat) : List Instr :=
  [x .movdqa .xmm3 s, x .pshufb .xmm3 .xmm0, x .aesenclast .xmm3 (rcon k)] ++ mix d

/-- AES-256's other four words, from XMM1's last, substituted. XMM15 is zero. -/
def substituted : List Instr :=
  [.vg (.xop (.pshufd .xmm3 .xmm1 0xff)), x .aesenclast .xmm3 .xmm15] ++ mix .xmm2

/-- AES-192's other two words, from XMM1's last. -/
def pair : List Instr :=
  [.vg (.xop (.pshufd .xmm3 .xmm1 0xff)), x .movdqa .xmm4 .xmm2, shift .pslldq .xmm4 4, x .pxor .xmm2 .xmm4,
   x .pxor .xmm2 .xmm3]

def expand128 : Prog isa := .block <| rcons ++
  [x .movdqa .xmm13 .xmm5, x .pxor .xmm13 .xmm6, x .pxor .xmm13 .xmm8, x .pxor .xmm13 .xmm9,
   x .movdqa .xmm14 .xmm13, x .paddd .xmm14 .xmm14] ++
  shuffle 0x0c0f0e0d0c0f0e0d ++ [load .xmm1 .rdi 0, store .xmm1 0] ++
  (List.range 10).flatMap fun k => rotated .xmm1 .xmm1 k ++ [store .xmm1 (16 * (k + 1))]

/-- AES-192's six words of step `k`, after the last two of the step before, as two round keys. -/
def straddled (k : Nat) : List Instr :=
  rotated .xmm1 .xmm2 k ++ [x .movdqa .xmm13 .xmm2, x .punpcklqdq .xmm13 .xmm1, store .xmm13 (24 * k + 16)] ++
  pair ++ [x .movdqa .xmm13 .xmm2, .vg (.xop (.palignr .xmm13 .xmm1 8)), store .xmm13 (24 * k + 32)]

/-- The first four words of step `k`, as one round key. -/
def whole (k : Nat) : List Instr := rotated .xmm1 .xmm2 k ++ [store .xmm1 (24 * k + 24)]

def expand192 : Prog isa := .block <| rcons ++ shuffle 0x0407060504070605 ++
  [load .xmm1 .rdi 0, .vg (.mov .rax (.mem (m .rdi 16))), .vg (.xop (.movq .xmm2 .rax)), store .xmm1 0] ++
  ((List.range 3).flatMap fun j => straddled (2 * j) ++ whole (2 * j + 1) ++ pair) ++ straddled 6 ++ whole 7

def expand256 : Prog isa := .block <| rcons ++ shuffle 0x0c0f0e0d0c0f0e0d ++
  [x .pxor .xmm15 .xmm15, load .xmm1 .rdi 0, load .xmm2 .rdi 16, store .xmm1 0, store .xmm2 16] ++
  ((List.range 6).flatMap fun k => rotated .xmm1 .xmm2 k ++ [store .xmm1 (32 * (k + 1))] ++
    substituted ++ [store .xmm2 (32 * (k + 1) + 16)]) ++
  rotated .xmm1 .xmm2 6 ++ [store .xmm1 224]

end Rind.X86_64.AesNi
