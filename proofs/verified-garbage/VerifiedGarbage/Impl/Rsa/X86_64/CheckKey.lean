module

public import VerifiedGarbage.Impl.Rsa.X86_64.CheckCrtKey
public import VerifiedGarbage.Impl.Rsa.X86_64.Keys

/-!
# RSA private-key validation with bounded CRT remainders

Use factor-width, bounded-quotient reductions for all five remainders.
For `e d mod (X - 1)`, `d < n = X Y` bounds the quotient by `2 e Y`,
so only the other factor's word length plus one word needs division.
Failed prerequisite checks clear the mask without changing the arithmetic
or its timing.

For the common shape of key, chosen by public values alone (`guard`: `w`
even, `n_len = 8 w = 2 p_len`, `p_len = q_len` and `n`'s top bit set), the
three long remainders are word-level divisions instead (`vg_rsa_crt_values`'s
`WordDivide`, normalized by setting the divisor's top bit, which a valid
factor of such an `n` already has): `d mod (X - 1)` compared with `dX`
(`wordMod`; with `dX < X - 1` and `e dX ≡ 1`, the same as `e d ≡ 1`), and
`q qInv mod p` compared with 1 (`wordQInv`).
-/

@[expose] public section

namespace VG.Impl.Rsa.X86_64.CheckKey

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public VG.Impl.Rsa.X86_64

/-- The checks modulo `X - 1` for the prime `X` (pointer and length in
slots `sX` and `sXlen`) and its exponent `dX` (pointer in `sDX`):
`dX < X - 1`, `d e ≡ 1` and `e dX ≡ 1`. -/
def modChecks (sX sXlen sDX sYlen : Nat) (sh : String → Prog isa → Prog isa := fun _ c => c) : List (Prog isa) :=
  loadNum aM sX sXlen sh ++ decM sh ++
  loadNum aX sDX sXlen sh ++ ltMask aX aM sh ++
  loadNum aX sD sDlen sh ++ mulEWide sh ++ CheckCrtKey.reduceTop sXlen (topD sYlen) sh ++ eqOne sh ++
  loadNum aX sDX sXlen sh ++ mulE sh ++ CheckCrtKey.reduceTop sXlen CheckCrtKey.topE sh ++ eqOne sh

/-- `sMask` all ones, and the stride `8 (w + 2)` into the header, for the
word-level divisions. -/
def strideInit : List Instr :=
  [.mov .rax (.mem (hdr sW)), .alu .add .rax (.imm 2), .alu .add .rax (.reg .rax), .alu .add .rax (.reg .rax),
    .alu .add .rax (.reg .rax), .store (hdr Keys.sStride) .rax]

def maskSet : List Instr := [.alu32 .xor .rax (.reg .rax), .alu .sub .rax (.imm 1), .store (hdr sMask) .rax]

def maskInit : List Instr := strideInit ++ maskSet

/-- The checks with bit-serial remainders, for any shape of key. -/
def bitChecks (sh : String → Prog isa → Prog isa := fun _ c => c) : List (Prog isa) :=
  -- modulo `p - 1` and `q - 1`
  modChecks sP sPlen sDP sQlen sh ++ modChecks sQ sQlen sDQ sPlen sh ++
  -- `qInv < p` and `q qInv ≡ 1 (mod p)`
  loadNum aM sP sPlen sh ++ loadNum aX sQI sPlen sh ++ ltMask aX aM sh ++
  loadNum aR sQ sQlen sh ++ mulPQ sh ++ CheckCrtKey.reduceTop sPlen CheckCrtKey.topQ sh ++ eqOne sh

/-- `sMask &= ` the mask of `d mod [aM] = [aX]`: `d` into `WordDivide`'s
dividend, `[aM]` into its divisor, the remainder compared with `[aX]`. -/
def wordRem (sh : String → Prog isa → Prog isa := fun _ c => c) : List (Prog isa) :=
  [Keys.copyA WordDivide.aM aM sh] ++ loadNum aT sD sDlen sh ++
  [.seq (sh "vg_rsa_normalize" (.block WordDivide.normalize)) (WordDivide.code none sh)] ++ Keys.eqA WordDivide.aR aX sh ++
  [.block Keys.CrtValues.andZero]

/-- `sMask &= ` the mask of `[aAcc] mod [aM] = 1`: the accumulator's low `w` words into
`WordDivide`'s dividend, of the words `top` gives, `[aM]` into its divisor. -/
def remOne (top : Option Nat) (sh : String → Prog isa → Prog isa := fun _ c => c) : List (Prog isa) :=
  [Keys.copyA WordDivide.aD aAcc sh] ++ [Keys.copyA WordDivide.aM aM sh] ++
    [.seq (sh "vg_rsa_normalize" (.block WordDivide.normalize)) (WordDivide.code top sh)] ++ Keys.eqA WordDivide.aR aOne sh ++
  [.block Keys.CrtValues.andZero]

/-- `modChecks` with `d mod (X - 1) = dX` in place of `d e ≡ 1`, and `e dX mod (X - 1)` by
`WordDivide` over the product's `w / 2 + 1` words. -/
def wordMod (sX sXlen sDX : Nat) (sh : String → Prog isa → Prog isa := fun _ c => c) : List (Prog isa) :=
  loadNum aM sX sXlen sh ++ decM sh ++
  loadNum aX sDX sXlen sh ++ ltMask aX aM sh ++
  wordRem sh ++
  mulE sh ++ remOne (some 1) sh

/-- `qInv < p` and `q qInv mod p = 1`: the product over the factors' lengths, divided by
`WordDivide`. -/
def wordQInv (sh : String → Prog isa → Prog isa := fun _ c => c) : List (Prog isa) :=
  loadNum aM sP sPlen sh ++ loadNum aX sQI sPlen sh ++ ltMask aX aM sh ++
  loadNum aR sQ sQlen sh ++ mulPQ sh ++ remOne none sh

/-- The checks with word-level remainders, under `guard`. -/
def wordChecks (sh : String → Prog isa → Prog isa := fun _ c => c) : List (Prog isa) :=
  wordMod sP sPlen sDP sh ++ wordMod sQ sQlen sDQ sh ++ wordQInv sh

/-- `ZF` set iff `w` is even, `n_len = 8 w = 2 p_len`, `p_len = q_len` and
`n`'s top bit is set (`vg_rsa_crt_values`'s guard, from this header's
slots): all public. -/
def guardHead : List Instr := [.mov .r12 (.mem (hdr sW)), .mov .rdx (.mem (hdr sN))]

def guardTail : List Instr :=
  [.mov .rax (.reg .r12), .alu .and .rax (.imm 1),
    .mov .rcx (.reg .r12), .shift .shl .rcx 3, .alu .xor .rcx (.mem (hdr sK)), .alu .or .rax (.reg .rcx),
    .mov .rcx (.mem (hdr sPlen)), .shift .shl .rcx 1, .alu .xor .rcx (.mem (hdr sK)), .alu .or .rax (.reg .rcx),
    .mov .rcx (.mem (hdr sPlen)), .alu .xor .rcx (.mem (hdr sQlen)), .alu .or .rax (.reg .rcx),
    .movzx8 .rcx { base := .rdx }, .shift .shr .rcx 7, .alu .xor .rcx (.imm 1), .alu .or .rax (.reg .rcx)]

def guard : List Instr := guardHead ++ guardTail

/-- The computation, once `n` and `e` are known valid. -/
def main (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa := seqs (
  [.block head, sh "vg_rsa_load_be" loadBE,
    .block [.mov32 .rdx (.imm 1), .alu32 .xor .rcx (.reg .rcx)], setWord aOne .rcx, .block maskInit] ++
  -- `d < n`
  loadNum aX sD sDlen sh ++ ltMask aX aN sh ++
  -- `p q = n`
  loadNum aX sP sPlen sh ++ loadNum aR sQ sQlen sh ++ mulPQ sh ++ Crt.eqCheck ++
  [.seq (.block guard) (.ite .e (seqs (wordChecks sh)) (seqs (bitChecks sh))),
    .block (([.mov .rax (.mem (hdr sMask)), .alu .and .rax (.imm 1)] : List Instr) ++ exit)])

/-- `vg_rsa_check_key`. -/
def code (sh : String → Prog isa → Prog isa := fun _ c => c) : Prog isa := seqs [
  .block entry,
  Checked.expCheck,
  .ite .ne (.block fail)
    (seqs [.block (([.store (hdr sEv) .r11, .mov .rdx (.mem (hdr sN)), .mov .rcx (.mem (hdr sK))] : List Instr) ++ invalid),
      .ite .ne (.block fail) (main sh)])]

/-- `vg_rsa_check_key` as emitted: the pieces that occur many times by calls. -/
def codeCall : Prog isa := code .call

end VG.Impl.Rsa.X86_64.CheckKey
