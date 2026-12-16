module

public import VerifiedGarbage.Impl.AArch64Sh
public import VerifiedGarbage.Impl.Rsa.AArch64.CarrySelect
public import VerifiedGarbage.Impl.Rsa.AArch64.Crt
public import VerifiedGarbage.Impl.Rsa.AArch64.InvBatch
public import VerifiedGarbage.Impl.Rsa.AArch64
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Inv

/-!
# RSA private keys on AArch64: the shared routines and `vg_rsa_crt_values`

x86-64's computation (`Impl/Rsa/X86_64/Keys.lean`), in the same layout:
`vg_rsa_public`'s working space (`Impl/Bignum/Layout.lean`), a header of 32
words and arrays of `w + 2` words after it, array `j` at byte
`256 + 8 (w + 2) j`. The routines here compute every base from `x0` and
the stride `8 (w + 2)` (in `x11`, from the header), with `w` in `x12`:
their addresses and branches depend only on `x0`, `w` and the stride, all
public.

* `divmod q r d t`: the remainder and the quotient of `[q]` by `[d]`
  (`w` words each), by `64 w` steps of bit-serial division: `([r], [q])`
  shifted left a bit, then `[t] = [r] - [d]` over `w + 1` words and `[r]`
  replaced by `[t]` and `[q]`'s low bit set if it does not borrow. `[r]`
  ends as the remainder and `[q]` as the quotient.
* `inverse u v x₁ x₂ m t`: `128 w` steps of the binary extended Euclidean
  algorithm modulo the odd `[m]`: from `([u], [v], [x₁], [x₂]) =
  (a, m, 1, 0)`, `[v]` ends as `gcd(a, m)` and `[x₂]` with
  `[x₂] a ≡ [v] (mod m)`. Each step, under masks from the low bit of `[u]`
  and the borrow of `[u] - [v]`: `(u, v, x₁, x₂)` swapped to
  `(v, u, x₂, x₁)` if `u` is odd and below `v`, then
  `u -= v` and `x₁ -= x₂ (mod m)` if `u` is odd, then `u` and `x₁` halved
  (`x₁ + m` if `x₁` is odd).

A loop walks pointers over the words, as `Impl/Bignum/AArch64.lean`'s do,
counting down `x14` with `cbnz`; carry chains keep their carry in the carry
flag. The step counters of `divmod` and `inverse` are `x6`, which the
steps leave alone, and the odd mask of `inverse`'s `u` is `x9`. The loops
use the registers of `vg_rsa_private_crt`'s (`Impl/Rsa/AArch64/Crt.lean`),
whose proofs they share: a subtraction into `x13`, a masked addition of
`[x10]` and `[x8]` into `x5`, `selLoop`.

`vg_rsa_crt_values(dp, dp_len, dq, dq_len, qinv, qinv_len, n, n_len, p,
p_len, q, q_len, d, d_len, scratch, scratch_len)`: the first eight
arguments in `x0`–`x7`, the others on the stack. `n` is checked as
`vg_rsa_public` checks it (it is public); then `p q = n` gives a mask,
`qInv` is computed by `inverseAt` at the primes' width
`⌈max(p_len, q_len) / 8⌉` (and'ing `gcd(q, p) = 1` into the mask), and
`dP` and `dQ` by `divmod` (with the divisor `p` or `q` with its low bit
cleared: `p - 1` for an odd `p`, which `p q = n` implies). Each result is
written out masked. `p q = n` is checked by `divmod` too, as
`n mod p = 0`, `n / p = q` and `p` odd.
-/

@[expose] public section

namespace VG.Impl.Rsa.AArch64.Keys

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.Public VG.Impl.Bignum.AArch64 VG.Impl.Rsa.AArch64

/-! ## Arrays by their index -/

/-- The header slot of the stride `8 (w + 2)`. -/
def sStride : Nat := sFn 12

/-- `w` into `x12` and the stride into `x11`. -/
def ws : List Instr := [ldh .x12 sW, ldh .x11 sStride]

/-- `x0 + 256 + j · x11` into `r` by `j` additions of `x11`. -/
def baseRep (j : Nat) (r : Reg) : List Instr :=
  ([.addImm .x r .x0 hdrBytes] : List Instr) ++ List.replicate j (.add .x r r .x11)

/-- The base of array `j` into `r`: `x0 + 256 + j · x11`, by a product (`r` only; `baseRep` where it
is as short, or `r = x0`, which the product reads). -/
def base (j : Nat) (r : Reg) : List Instr :=
  if 3 ≤ j ∧ j < 2 ^ 16 ∧ r ≠ .x0 then
    [.movz .x r (BitVec.ofNat 16 j) 0, .madd .x r r .x11 .x0, .addImm .x r r hdrBytes]
  else baseRep j r

/-- `[j] := 0` (`w + 2` words). -/
def zeroA (j : Nat) : Prog isa := .seq (.block (ws ++ base j .x8 ++ [movi .x7 0])) zeroAcc

/-- `[o] := [a]` over `w` words. -/
def copyA (o a : Nat) : Prog isa := .seq (.block (ws ++ base a .x16 ++ base o .x17)) copyWords

/-- `x15 :=` all ones if the carry flag is set, 0 otherwise (`x4 := 0 - 1`,
`x7 = 0`). -/
def carryMask : List Instr := [.subImm .x .x4 .x7 1, .csel .x .x15 .x4 .x7]

/-- `x15 :=` all ones if the carry flag is clear (a borrow), 0 otherwise
(`x4 := 0 - 1`, `x7 = 0`). -/
def borrowMask : List Instr := [.subImm .x .x4 .x7 1, .csel .x .x15 .x7 .x4]

/-- `x15 := 0 - (x3 & 1)`: all ones if `x3` is odd (`x4 := 1`, `x7 = 0`). -/
def oddMask : List Instr := [movi .x4 1, .logic .and .x .x3 .x3 .x4, .sub .x .x15 .x7 .x3]

/-! ## Loops over the words -/

/-- `[x16] := 2 [x16] + c` with the carry chain in the carry flag. -/
def shlBody : List Instr := [ld .x3 .x16, .adcs .x .x3 .x3 .x3, st .x3 .x16, next .x16]

/-- `[x13] := [x16] - [x17]` with the borrow chain in the carry flag
(`subMod`'s). -/
def subBody : List Instr :=
  [ld .x3 .x16, ld .x4 .x17, .sbcs .x .x3 .x3 .x4, st .x3 .x13, next .x16, next .x17, next .x13]

/-- `[x8] := [x16] - ([x17] & x15)` with the borrow chain in the carry
flag. -/
def subMBody : List Instr :=
  [ld .x3 .x16, ld .x4 .x17, .logic .and .x .x4 .x4 .x15, .sbcs .x .x3 .x3 .x4, st .x3 .x8, next .x16,
    next .x17, next .x8]

/-- `[x5] := ([x10] & x15) + [x8]` with the carry chain in the carry flag
(`subModArr`'s second loop). -/
def addMBody : List Instr :=
  [ld .x3 .x10, .logic .and .x .x3 .x3 .x15, ld .x4 .x8, .adcs .x .x3 .x3 .x4, st .x3 .x5, next .x10, next .x8,
    next .x5]

/-- `[x17] := [x16] / 2`, word `i` from words `i` and `i + 1` of `[x16]`
(`extr`: the low bit of word `i + 1` as the top bit of word `i`). -/
def shrBody : List Instr :=
  [ld .x3 .x16, ld .x4 .x16 8, .extr .x .x3 .x4 .x3 1, st .x3 .x17, next .x16, next .x17]

/-- `[x16], [x17] := [x17], [x16]` under the mask `x15`. -/
def cswapBody : List Instr :=
  [ld .x3 .x16, ld .x4 .x17, .logic .eor .x .x5 .x3 .x4, .logic .and .x .x5 .x5 .x15,
    .logic .eor .x .x3 .x3 .x5, .logic .eor .x .x4 .x4 .x5, st .x3 .x16, st .x4 .x17, next .x16, next .x17]

/-- `x9 |= [x16] ^ [x17]`. -/
def xorBody : List Instr :=
  [ld .x3 .x16, ld .x4 .x17, .logic .eor .x .x3 .x3 .x4, .logic .orr .x .x9 .x9 .x3, next .x16, next .x17]

/-! ## Division -/

/-- `([r], [q]) := 2 ([r], [q])`, `[r]` over `w + 1` words: one chain of
`adcs` from the carry clear. -/
def divShiftP (iQ iR : Nat) : List (Prog isa) := [
  .block ([movi .x7 0, mov .x14 .x12, .adds .x .x3 .x7 .x7] ++ base iQ .x16),
  countLoop .x14 shlBody,
  .block (base iR .x16 ++ ([.addImm .x .x14 .x12 1] : List Instr)),
  countLoop .x14 shlBody]

/-- `[t] := [r] - [d]` over `w + 1` words (word `w` of `[d]` taken as zero),
then `[r] := [t]` if it does not borrow, `x15` the mask of no borrow. -/
def divSubP (iR iD iT : Nat) : List (Prog isa) := [
  .block ([movi .x7 0, mov .x14 .x12, .subs .x .x3 .x7 .x7] ++ base iR .x16 ++ base iD .x17 ++ base iT .x13),
  countLoop .x14 subBody,
  .block ([ld .x3 .x16, .sbcs .x .x3 .x3 .x7, st .x3 .x13] ++ carryMask ++ base iT .x16 ++ base iR .x17 ++
    ([.addImm .x .x14 .x12 1] : List Instr)),
  CarrySelect.code]

/-- `[q] += 1` if it did not borrow (its low bit is clear after the shift),
and the step counter `x6` counted down. -/
def divBitP (iQ : Nat) : List Instr :=
  base iQ .x16 ++ [ld .x3 .x16, movi .x4 1, .logic .and .x .x4 .x4 .x15, .logic .orr .x .x3 .x3 .x4, st .x3 .x16,
    .subImm .x .x6 .x6 1]

/-- One step of the division. -/
def divStep (iQ iR iD iT : Nat) : Prog isa := seqs (divShiftP iQ iR ++ (divSubP iR iD iT ++ [.block (divBitP iQ)]))

/-- `[r] := 0` and `x6 := 64 w`. -/
def divInit (iR : Nat) : List (Prog isa) := [zeroA iR, .block [.lsl .x .x6 .x12 6]]

/-- `[r] := [q] mod [d]` and `[q] := [q] / [d]`, `[t]` working space:
`64 w` steps. -/
def divmod (iQ iR iD iT : Nat) : Prog isa :=
  seqs (divInit iR ++ [.loop (divStep iQ iR iD iT) (.nonzero .x .x6)])

/-! ## The binary extended Euclidean algorithm -/

/-- The mask of `u` odd into `x9`, the mask of `u < v` and'ed with it into
`x15`, and the swaps of `(u, v)` and `(x₁, x₂)` under it. -/
def invSwapP (iU iV iX₁ iX₂ : Nat) : List (Prog isa) := [
  .block [movi .x7 0, mov .x14 .x12],
  .block (base iU .x16 ++ base iV .x17),
  .block ([ld .x3 .x16] ++ oddMask ++ [mov .x9 .x15, .subs .x .x3 .x7 .x7]),
  cmpLoop,
  .block (borrowMask ++ ([.logic .and .x .x15 .x15 .x9, mov .x14 .x12] : List Instr)),
  .block (base iU .x16 ++ base iV .x17),
  countLoop .x14 cswapBody,
  .block [mov .x14 .x12],
  .block (base iX₁ .x16 ++ base iX₂ .x17),
  countLoop .x14 cswapBody]

/-- `u -= v`, if `u` is odd. -/
def invSubUP (iU iV : Nat) : List (Prog isa) := [
  .block [movi .x7 0, mov .x15 .x9, mov .x14 .x12, .subs .x .x3 .x7 .x7],
  .block (base iU .x16 ++ base iV .x17 ++ base iU .x8),
  countLoop .x14 subMBody]

/-- `x₁ -= x₂ (mod m)`, if `u` is odd: `t := x₁ - (x₂ & x9)`, then
`x₁ := (m & borrow) + t`. -/
def invSubXP (iX₁ iX₂ iM iT : Nat) : List (Prog isa) := [
  .block [mov .x15 .x9, mov .x14 .x12, .subs .x .x3 .x7 .x7],
  .block (base iX₁ .x16 ++ base iX₂ .x17 ++ base iT .x8),
  countLoop .x14 subMBody,
  .block (borrowMask ++ [mov .x14 .x12, .adds .x .x3 .x7 .x7]),
  .block (base iM .x10 ++ base iT .x8 ++ base iX₁ .x5),
  countLoop .x14 addMBody]

/-- `u -= v` and `x₁ -= x₂ (mod m)`, if `u` is odd. -/
def invSubP (iU iV iX₁ iX₂ iM iT : Nat) : List (Prog isa) := invSubUP iU iV ++ invSubXP iX₁ iX₂ iM iT

/-- `u /= 2`. -/
def invHalfUP (iU : Nat) : List (Prog isa) :=
  [.block [mov .x14 .x12], .block (base iU .x16 ++ base iU .x17), countLoop .x14 shrBody]

/-- `x₁ := x₁ / 2 (mod m)`: `t := x₁ + m` if `x₁` is odd (`w + 1` words),
then `x₁ := t / 2`. -/
def invHalfXP (iX₁ iM iT : Nat) : List (Prog isa) := [
  .block (base iX₁ .x8),
  .block ([ld .x3 .x8] ++ oddMask ++ [mov .x14 .x12, .adds .x .x3 .x7 .x7]),
  .block (base iM .x10 ++ base iT .x5),
  countLoop .x14 addMBody,
  .block [.adc .x .x3 .x7 .x7, st .x3 .x5, mov .x14 .x12],
  .block (base iT .x16 ++ base iX₁ .x17),
  countLoop .x14 shrBody]

/-- `u /= 2` and `x₁ := x₁ / 2 (mod m)`. -/
def invHalfP (iU iX₁ iM iT : Nat) : List (Prog isa) := invHalfUP iU ++ invHalfXP iX₁ iM iT

/-- One step of `inverse`, and the step counter `x6` counted down. -/
def invStep (iU iV iX₁ iX₂ iM iT : Nat) : Prog isa :=
  seqs (invSwapP iU iV iX₁ iX₂ ++ (invSubP iU iV iX₁ iX₂ iM iT ++ (invHalfP iU iX₁ iM iT ++
    [.block [.subImm .x .x6 .x6 1]])))

/-- `x6 := 128 w`. -/
def invInit : List Instr := [.lsl .x .x6 .x12 7]

/-- `128 w` steps of the binary extended Euclidean algorithm, for the width `w` in `x12`. -/
def inverseBits (iU iV iX₁ iX₂ iM iT : Nat) : Prog isa :=
  .seq (.block invInit) (.loop (invStep iU iV iX₁ iX₂ iM iT) (.nonzero .x .x6))

/-! ## The batched inverse

`inverse`'s arrays, at the width `n` in `x12` (`n + 1` words of each signed
number, two's complement): `f` in `v`, `g` in `u`, `a` in `x₂`, `b` in `x₁`,
the products in `t`; `m` is read only. `d`, `-m⁻¹ mod 2^64`, the matrix of
a batch and the saved `x1`, `x2` are in the lanes of `v16`–`v19`, which the
caller's convention does not preserve; the public counts stay in registers
(`x15` the batches, `x11` and `x12` packed into `x14` through the
divsteps). -/

open InvBatch

/-- `x19`–`x28` into the lanes of `v20`–`v24` (callee-saved, the fused
batch's), and back. -/
def hiRegs : List Reg := [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28]
def hiV : List VReg := [.v20, .v21, .v22, .v23, .v24]
def saveHi : List Instr :=
  (List.range 10).map fun i => .vop (.ins .d2 (hiV.getD (i / 2) .v20) (i % 2) (hiRegs.getD i .x19))
def restoreHi : List Instr :=
  (List.range 10).map fun i => .umov .x (hiRegs.getD i .x19) (hiV.getD (i / 2) .v20) (i % 2)

/-- `x14 := n + 1`. -/
def cntL : Instr := .addImm .x .x14 .x12 1

/-- `r := ` the address of word `n` of array `j` (through `x3`). -/
def topAt (j : Nat) (r : Reg) : List Instr := base j r ++ [.lsl .x .x3 .x12 3, .add .x r r .x3]

/-- Word `n` of array `j` := 0. -/
def zeroTop (j : Nat) : List Instr := topAt j .x16 ++ [movi .x3 0, st .x3 .x16]

/-- `x15 :=` the sign mask of word `n` of array `j`, and `x7 := 0`. -/
def signMask (j : Nat) : List Instr :=
  topAt j .x16 ++ [ld .x3 .x16, .lsr .x .x3 .x3 63, movi .x7 0, .sub .x .x15 .x7 .x3]

/-- The `59` divsteps, called, the link register kept in the high half of
`v17`, which the batch writes after them. -/
def divsteps : Prog isa := linked .v17 (.call "vg_divsteps59" (.block VG.Impl.Weierstrass.AArch64.pwords)) 1

/-- A batch's start: `d` and the low words of `f` and `g`, `59` divsteps (`D`),
`d` and the matrix into `v18`, `v16`, `v17`, and the batch counted. -/
def batchHead (D : Prog isa) (iF iG : Nat) : Prog isa :=
  .seq (.block (base iF .x2 ++ [ld .x2 .x2] ++ base iG .x3 ++ [ld .x3 .x3, .umov .x .x1 .v18 0] ++ packW))
  (.seq D (.block ([.vop (.ins .d2 .v18 0 .x1), .vop (.ins .d2 .v16 0 .x4), .vop (.ins .d2 .v16 1 .x5),
    .vop (.ins .d2 .v17 0 .x6), .vop (.ins .d2 .v17 1 .x7)] ++ unpackW ++ [.subImm .x .x15 .x15 1])))

/-- `(f, g) := (u f + v g, q f + r g) / 2^59` in one pass. -/
def fgPass (iF iG : Nat) : Prog isa :=
  .seq (.block (base iF .x16 ++ base iG .x17 ++ ([ld .x2 .x16, ld .x3 .x17, movi .x13 0, movi .x25 0] : List Instr) ++
      fgRow .x4 .x5 .x9 .x10 .x13 .x26 ++ fgRow .x6 .x7 .x19 .x20 .x25 .x27 ++ ([mov .x14 .x12] : List Instr)))
    (.seq (countLoop .x14 fgBody)
      (.block (topFix .x13 .x4 .x5 ++ topFix .x25 .x6 .x7 ++
        [.extr .x .x22 .x13 .x26 59, st .x22 .x16, .extr .x .x22 .x25 .x27 59, st .x22 .x17])))

/-- `(a, b) := ((u a + v b + k₁ m) / 2^64, (q a + r b + k₂ m) / 2^64)` in one
pass, `kᵢ` the multiples of `m` that clear the low words: words `0`, then
`1` to `n - 1`, then `n` (`m`'s `n` words only); `x30` kept in `v25`
meanwhile. -/
def dePass (iA iB iM : Nat) : Prog isa :=
  .seq (.block ([.umov .x .x28 .v18 1] ++ base iA .x16 ++ base iB .x17 ++ base iM .x8 ++ [.subImm .x .x14 .x12 1]))
  (.seq (.block [.vop (.ins .d2 .v25 0 .x30)])
  (.seq (.block (([ld .x2 .x16, ld .x3 .x17, .mul .x .x22 .x4 .x2, .madd .x .x22 .x5 .x3 .x22, .mul .x .x26 .x22 .x28,
        .mul .x .x22 .x6 .x2, .madd .x .x22 .x7 .x3 .x22, .mul .x .x27 .x22 .x28,
        movi .x28 0, movi .x23 0, movi .x30 0, movi .x13 0, movi .x25 0] : List Instr) ++
      deRow .x4 .x5 .x9 .x10 .x26 .x23 .x13 .x1 0 ++ deRow .x6 .x7 .x19 .x20 .x27 .x30 .x25 .x24 0))
  (.seq (.ite (.zero .x .x14) (.block []) (countLoop .x14 deBody))
  (.seq (.block (deTop ++ topFix .x13 .x4 .x5 ++ topFix .x25 .x6 .x7 ++ [st .x13 .x16, st .x25 .x17]))
    (.block [.umov .x .x30 .v25 0])))))

/-- A batch: `(f, g) := (u f + v g, q f + r g) / 2^59` and
`(a, b) := (mredRaw (u a + v b), mredRaw (q a + r b))`. -/
def batch (iF iG iA iB iM : Nat) : Prog isa := seqs [
  .block saveHi, batchHead divsteps iF iG, .block coefMasks4, fgPass iF iG, dePass iA iB iM, .block restoreHi]

/-- The start: `x1`, `x2` saved, `f = m` (its word `n` cleared),
`g = a + (m if a is even)`, `a = 0`, `b = 1`, `-m⁻¹` and `d = 1` into
`v18`, and `x15 := 3 n + 2`. `m`'s word 0 is or'ed with 1 for `-m⁻¹`, and
`f`'s with 1, so that the divsteps start from an odd `f` and every batch
runs as for an odd `m` whatever `m` is: an even `m` changes the result
alone, never what the code writes or reads. -/
def batchInit (iF iG iA iB iM : Nat) : List (Prog isa) := [
  .block ([.vop (.ins .d2 .v19 0 .x1), .vop (.ins .d2 .v19 1 .x2)] ++ zeroTop iF ++ zeroTop iG ++ base iG .x8 ++
    ([ld .x3 .x8, movi .x4 1, .logic .and .x .x3 .x3 .x4, .subImm .x .x15 .x3 1, movi .x7 0, mov .x14 .x12,
      .adds .x .x3 .x7 .x7] : List Instr) ++ base iM .x10 ++ base iG .x5),
  countLoop .x14 addMBody,
  .block [.adc .x .x3 .x7 .x7, st .x3 .x5],
  .seq (.block (base iA .x8 ++ ([movi .x7 0] : List Instr))) zeroAcc,
  .seq (.block (base iB .x8 ++ ([movi .x7 0] : List Instr))) zeroAcc,
  .block (base iB .x16 ++ ([movi .x3 1, st .x3 .x16] : List Instr) ++ base iM .x3 ++
    ([ld .x3 .x3, movi .x4 1, .logic .orr .x .x3 .x3 .x4] : List Instr) ++ minv ++
    [.vop (.ins .d2 .v18 1 .x15), movi .x3 1, .vop (.ins .d2 .v18 0 .x3)] ++ base iF .x16 ++
    ([ld .x4 .x16, .logic .orr .x .x4 .x4 .x3, st .x4 .x16] : List Instr) ++ batchCount)]

/-- `[x] := -[x]` (`n + 1` words) where the mask `x15` is all ones. -/
def cnegP (iX : Nat) : Prog isa :=
  .seq (.block (base iX .x16 ++ ([cntL, movi .x7 0, .adds .x .x3 .x15 .x15] : List Instr))) (countLoop .x14 cnegBody)

/-- `[a] += m` (`n + 1` words, `m`'s word `n` zero) if `[a]` is negative. -/
def addIfNeg (iA iM : Nat) : List (Prog isa) := [
  .block (signMask iA ++ ([mov .x14 .x12, .adds .x .x3 .x7 .x7] : List Instr) ++ base iM .x10 ++ base iA .x8 ++
    base iA .x5),
  countLoop .x14 addMBody,
  .block [ld .x3 .x5, .adc .x .x3 .x3 .x7, st .x3 .x5]]

/-- `[a] := [a] - m` if `[a] ≥ m` (`[a] < 2 m`), through `[t]`, and its word
`n` cleared. -/
def csubP (iA iM iT : Nat) : List (Prog isa) := [
  .block (base iA .x8 ++ base iM .x10 ++ base iT .x6 ++ base iA .x5 ++ ([movi .x7 0] : List Instr)),
  subMod, selectAcc, .block (zeroTop iA)]

/-- `[a] := 2 [a] mod m`, the double in `[t]` and the difference in `[s]`. -/
def dblP (iA iM iT iS : Nat) : Prog isa :=
  .seq (.block (base iA .x5 ++ base iM .x10 ++ base iT .x8 ++ base iS .x6 ++
      ([movi .x7 0, mov .x17 .x5, mov .x16 .x8, mov .x14 .x12, .adds .x .x3 .x7 .x7] : List Instr)))
    (.seq (countLoop .x14 dblBody) (.seq (.block [.adc .x .x3 .x7 .x7, st .x3 .x16]) (.seq subMod selectAcc)))

/-- The end: `v := |f|`, `x₂ := ±a 2^(5 B) mod m` (`B = 3 n + 2`), and `x1`,
`x2` restored. -/
def batchFinish (iF iG iA iM iT : Nat) : List (Prog isa) :=
  [.block (signMask iF), cnegP iF, cnegP iA] ++ addIfNeg iA iM ++ addIfNeg iA iM ++ csubP iA iM iT ++
  [.seq (.block dblCount) (.loop (.seq (dblP iA iM iT iG) (.block [.subImm .x .x15 .x15 1])) (.nonzero .x .x15)),
   .block [.umov .x .x1 .v19 0, .umov .x .x2 .v19 1,
      .vop (.movi0 .v16), .vop (.movi0 .v17), .vop (.movi0 .v18), .vop (.movi0 .v19), .vop (.movi0 .v20), .vop (.movi0 .v21), .vop (.movi0 .v22), .vop (.movi0 .v23), .vop (.movi0 .v24), .vop (.movi0 .v25), .vop (.movi0 .v26)]]

/-- The batched inverse's set-up and batches. -/
def batchesRaw (iU iV iX₁ iX₂ iM : Nat) : Prog isa :=
  seqs (batchInit iV iU iX₂ iX₁ iM ++ [.loop (batch iV iU iX₂ iX₁ iM) (.nonzero .x .x15)])

/-- `batchesRaw`, called for `vg_rsa_crt_values`' arrays: the link is kept in a
lane nothing else of it uses, then cleared. -/
def batches (iU iV iX₁ iX₂ iM : Nat) : Prog isa :=
  if iU = 2 ∧ iV = 3 ∧ iX₁ = 6 ∧ iX₂ = 7 ∧ iM = 1 then
    .seq (.block [.vop (.ins .d2 .v31 1 .x30)])
      (.seq (.call "vg_rsa_inverse_batches" (batchesRaw 2 3 6 7 1))
        (.block [.umov .x .x30 .v31 1, .vop (.movi0 .v31)]))
  else batchesRaw iU iV iX₁ iX₂ iM

/-- The batched inverse at the width in `x12`. -/
def inverseBRaw (iU iV iX₁ iX₂ iM iT : Nat) : Prog isa :=
  seqs (batches iU iV iX₁ iX₂ iM :: batchFinish iV iU iX₂ iM iT)

/-- The repeated key-generation inverse, preserving the caller's link in
an otherwise unused caller-saved vector lane, then clearing that lane. -/
def keygenInverse : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v31 1 .x30)])
    (.seq (.call "vg_rsa_keygen_inverse" (inverseBRaw 2 3 6 7 9 8))
      (.block [.umov .x .x30 .v31 1, .vop (.movi0 .v31)]))

/-- The batched inverse; key derivation's fixed array layout shares its body. -/
def inverseB (iU iV iX₁ iX₂ iM iT : Nat) : Prog isa :=
  if iU = 2 ∧ iV = 3 ∧ iX₁ = 6 ∧ iX₂ = 7 ∧ iM = 9 ∧ iT = 8 then keygenInverse
  else inverseBRaw iU iV iX₁ iX₂ iM iT

/-- `batchFinish` without the doublings: `v := |f|`, `x₂ := ±a mod m`, and
`x1`, `x2` restored; the caller multiplies `x₂` by `2^(5 B)`. -/
def batchFinishS (iF iA iM iT : Nat) : List (Prog isa) :=
  [.block (signMask iF), cnegP iF, cnegP iA] ++ addIfNeg iA iM ++ addIfNeg iA iM ++ csubP iA iM iT ++
  [.block [.umov .x .x1 .v19 0, .umov .x .x2 .v19 1,
      .vop (.movi0 .v16), .vop (.movi0 .v17), .vop (.movi0 .v18), .vop (.movi0 .v19), .vop (.movi0 .v20), .vop (.movi0 .v21), .vop (.movi0 .v22), .vop (.movi0 .v23), .vop (.movi0 .v24), .vop (.movi0 .v25), .vop (.movi0 .v26)]]

/-- `inverseB` without the doublings (`batchFinishS`). -/
def inverseBS (iU iV iX₁ iX₂ iM iT : Nat) : Prog isa :=
  seqs (batches iU iV iX₁ iX₂ iM :: batchFinishS iV iX₂ iM iT)

/-- `inverseBits`, called for key derivation's arrays. -/
def inverseBitsC (iU iV iX₁ iX₂ iM iT : Nat) : Prog isa :=
  if iU = 2 ∧ iV = 3 ∧ iX₁ = 6 ∧ iX₂ = 7 ∧ iM = 9 ∧ iT = 8 then
    linked .v30 (.call "vg_rsa_keygen_inverse_bits" (inverseBits 2 3 6 7 9 8)) 1
  else inverseBits iU iV iX₁ iX₂ iM iT

/-- `inverse u v x₁ x₂ m t`: `[v] = gcd(a, m)` and `[x₂] a ≡ [v] (mod m)`
for `[u] = a` and the odd `[m] = [v]`. -/
def inverse (iU iV iX₁ iX₂ iM iT : Nat) : Prog isa :=
  .seq (.block (ws ++ [.lsr .x .x3 .x12 21]))
    (.ite (.zero .x .x3) (inverseB iU iV iX₁ iX₂ iM iT) (inverseBitsC iU iV iX₁ iX₂ iM iT))

/-- `x12 := ⌈max(a, b) / 8⌉` for the byte lengths `a`, `b` in the header
slots `sA`, `sB`, without a branch: `a - ((a - b) & mask)`, the mask all ones
where `a < b`. -/
def nCalc (sA sB : Nat) : List Instr :=
  [ldh .x3 sA, ldh .x4 sB, .sub .x .x5 .x3 .x4, .lsr .x .x6 .x5 63, movi .x7 0, .sub .x .x6 .x7 .x6,
    .logic .and .x .x5 .x5 .x6, .sub .x .x12 .x3 .x5, .addImm .x .x12 .x12 7, .lsr .x .x12 .x12 3]

/-- Words `n` to `w + 1` of array `j` cleared, for `n` in `x12` (kept) and
the stride `8 (w + 2)` in `x11`. -/
def tailZ (j : Nat) : List (Prog isa) := [
  .block (base j .x8 ++ ([.lsl .x .x3 .x12 3, .add .x .x8 .x8 .x3, .lsr .x .x13 .x11 3, .subImm .x .x13 .x13 2,
    .sub .x .x13 .x13 .x12, mov .x3 .x12, mov .x12 .x13, movi .x7 0] : List Instr)),
  zeroAcc, .block [mov .x12 .x3]]

/-- `inverse` at a narrower width: `nb` sets `x12` to a width `n ≤ w` at
which `[u]` and `[m]` fit (from the header, after `ws`), the batches of
divsteps run at it, and the words of `[v]` and `[x₂]` above it are cleared,
so that their `w` words are the result. -/
def inverseAt (nb : List Instr) (iU iV iX₁ iX₂ iM iT : Nat) : Prog isa :=
  .seq (.block (ws ++ nb)) (seqs ([inverseB iU iV iX₁ iX₂ iM iT] ++ tailZ iV ++ tailZ iX₂))

/-- `inverseAt` without the doublings (`inverseBS`). -/
def inverseAtS (nb : List Instr) (iU iV iX₁ iX₂ iM iT : Nat) : Prog isa :=
  .seq (.block (ws ++ nb)) (seqs ([inverseBS iU iV iX₁ iX₂ iM iT] ++ tailZ iV ++ tailZ iX₂))

/-! ## Masks -/

/-- `x9 = 0` iff `[a] = [b]` over `w` words. -/
def eqA (a b : Nat) : List (Prog isa) :=
  [.block (ws ++ [movi .x9 0, mov .x14 .x12]), .block (base a .x16 ++ base b .x17), countLoop .x14 xorBody]

/-- `[j] := 1`, for `[j] = 0`. -/
def setOneA (j : Nat) : List Instr := ws ++ base j .x16 ++ [movi .x3 1, st .x3 .x16]

/-- The low word of `[j]` minus one (`[j] - 1` for a `[j]` whose low word
is not zero). -/
def decA (j : Nat) : List Instr := ws ++ base j .x16 ++ [ld .x3 .x16, .subImm .x .x3 .x3 1, st .x3 .x16]

/-! ## Bytes -/

/-- `[j] := ` the number of the bytes whose pointer and length are in the
header slots `sPtr` and `sLen`. -/
def loadA (j sPtr sLen : Nat) : List (Prog isa) :=
  [zeroA j, .block (ws ++ base j .x8 ++ [ldh .x1 sPtr, ldh .x2 sLen]), loadBE]

/-- `[j]` masked by the header slot `sMsk`, to the bytes whose pointer and
length are in the header slots `sPtr` and `sLen`. -/
def storeA (j sPtr sLen sMsk : Nat) : List (Prog isa) :=
  [.block (ws ++ base j .x8 ++ [ldh .x1 sPtr, ldh .x9 sLen, .add .x .x1 .x1 .x9, ldh .x15 sMsk]), storeBE]

/-- Zeros to the bytes whose pointer and length are in the header slots
`sPtr` and `sLen` (at least one). -/
def zeroOut (sPtr sLen : Nat) : Prog isa :=
  .seq (.block [ldh .x1 sPtr, ldh .x2 sLen, movi .x3 0]) (countLoop .x2 [.strb .x3 .x1 0, .addImm .x .x1 .x1 1])

/-- The mask's low bit returned. -/
def retMask : List Instr := [ldh .x3 sMask, movi .x4 1, .logic .and .x .x0 .x3 .x4]

/-- The mask of `x9 = 0` and'ed into `sMask`: `x9 - 1` borrows. -/
def andZero : List Instr :=
  [movi .x7 0, movi .x4 1, .subs .x .x3 .x9 .x4] ++ borrowMask ++
    [ldh .x3 sMask, .logic .and .x .x15 .x15 .x3, sth .x15 sMask]

/-- `w`, the arrays' bases and the stride `8 (w + 2)`, and the mask all
ones. -/
def head : List Instr :=
  Rsa.AArch64.head ++ ([.addImm .x .x3 .x12 2, .lsl .x .x3 .x3 3, sth .x3 sStride, movi .x7 0,
    .subImm .x .x4 .x7 1, sth .x4 sMask] : List Instr)

/-! ## Division by words

For balanced keys (`wordGuard`), `x mod m` for a divisor `m` of `w_m` words
whose top bit is set, a word of `x` at a time, by `R2Div`'s step of long
division (Knuth, TAOCP vol. 2, §4.3.1, Algorithm D): `r := (r 2^64 + u) mod m`
for each word `u` of `x`, most significant first, from `r` the top `w_m - 1`
words of `x` (below `m`). -/

/-- Zero exactly for `k = 16 i` (a whole, even number of words), `p_len =
q_len = k / 2` (lengths in slots `sPl` and `sQl`) and `n`'s top bit set, in
`x9`: all public. Then `p q = n` implies that `p` and `q` have their top bits
set. -/
def wordGuard (sPl sQl : Nat) : List Instr :=
  [ldh .x13 sK, ldh .x14 sPl, ldh .x15 sQl, ldh .x16 sN, .ldrb .x16 .x16 0, movi .x3 15,
    .logic .and .x .x9 .x13 .x3, .add .x .x4 .x14 .x14, .logic .eor .x .x4 .x4 .x13, .logic .orr .x .x9 .x9 .x4,
    .logic .eor .x .x4 .x14 .x15, .logic .orr .x .x9 .x9 .x4, .lsr .x .x16 .x16 7, movi .x3 1,
    .logic .eor .x .x16 .x16 .x3, .logic .orr .x .x9 .x9 .x16]

/-- The top bit of `m'`'s word `w_m - 1` set (`m'` at `x9`, `x12 = w_m`). -/
def wdivSet : List Instr :=
  [.lsl .x .x13 .x12 3, .subImm .x .x13 .x13 8, .add .x .x13 .x9 .x13, ld .x3 .x13, movi .x4 1, .lsl .x .x4 .x4 63,
    .logic .orr .x .x3 .x3 .x4, st .x3 .x13]

/-- `[iR] := [iX] mod m'`, for `[iX]` of `L` words and `m'` the `w_m` words
of `[iM]` with the top bit of its top word set, copied to the temporary
`[iT]`'s words 1 to `w_m` (its word 0 holds `v`): only a divisor that a
failed check discards changes, and `[iM]` stays. From `x12 = w` (`ws`, once),
`lenL` puts `L` into `x13` and `wm` `w_m` into `x12`; `xb` puts the address
of `[iX]`'s word `-1` into `x16` from `[iR]`'s base (`x11`) and `w_m`. Every
address and count comes from `x0`, `w` and the stride. -/
def wdiv (iX iM iR iT : Nat) (wm lenL xb : List Instr) : Prog isa := seqs [
  zeroA iR,
  .block (base iM .x16 ++ base iT .x6 ++ lenL ++ wm ++
    ([.sub .x .x8 .x13 .x12, .addImm .x .x8 .x8 1, movi .x7 0, .addImm .x .x9 .x6 8, mov .x17 .x9] : List Instr)),
  copyWords,
  .block wdivSet,
  R2Div.recip,
  .block (base iX .x16 ++ ([.lsl .x .x3 .x8 3, .add .x .x16 .x16 .x3] : List Instr) ++ base iR .x17 ++
    ([.subImm .x .x12 .x12 1] : List Instr)),
  copyWords,
  .block (base iR .x16 ++ ([mov .x11 .x16, .addImm .x .x12 .x12 1] : List Instr)),
  .loop (seqs [.block (xb ++ ([.lsl .x .x3 .x8 3, .add .x .x16 .x16 .x3, ld .x10 .x16] : List Instr)),
    R2Div.stepU, .block [.subImm .x .x8 .x8 1]]) (.nonzero .x .x8)]

/-! ## `vg_rsa_crt_values` -/

namespace CrtValues

/-- Header slots: `n`'s pointer and length in `vg_rsa_public`'s `sN` and
`sK`, the mask in its `sMask`. -/
def sDp : Nat := sFn 0
def sDq : Nat := sFn 3
def sQi : Nat := sFn 4
def sPl : Nat := sFn 5
def sQl : Nat := sFn 7
def sP : Nat := sFn 8
def sQ : Nat := sFn 9
def sD : Nat := sFn 10
def sDl : Nat := sFn 11

/-- The arrays: `n` (0), `p` (1), `divmod`'s quotient and remainder or
`inverse`'s `u` and `v` (2 and 3), `q` (4), `d` (5), `inverse`'s `x₁` and
`x₂` (6 and 7), the working array (8) and a constant or the divisor (9,
`aC`). -/
def aP : Nat := 1
def aQ : Nat := 4
def aD : Nat := 5
def aU : Nat := 2
def aV : Nat := 3
def aX₁ : Nat := 6
def aX₂ : Nat := 7
def aT : Nat := 8
def aC : Nat := 9

/-- The arguments in the header at `scratch` (the seventh stack argument),
whose base goes in `x0`. `dp_len` and `dq_len` are `p_len` and `q_len`. -/
def entry : List Instr :=
  [.ldrSp .x8 48, .str .x .x0 .x8 (8 * sDp), .str .x .x1 .x8 (8 * sPl), .str .x .x2 .x8 (8 * sDq),
    .str .x .x3 .x8 (8 * sQl), .str .x .x4 .x8 (8 * sQi), .str .x .x6 .x8 (8 * sN), .str .x .x7 .x8 (8 * sK),
    .ldrSp .x9 0, .str .x .x9 .x8 (8 * sP), .ldrSp .x9 16, .str .x .x9 .x8 (8 * sQ),
    .ldrSp .x9 32, .str .x .x9 .x8 (8 * sD), .ldrSp .x9 40, .str .x .x9 .x8 (8 * sDl), mov .x0 .x8,
    mov .x2 .x6, mov .x3 .x7]

/-- Zeros to `dp`, `dq` and `qinv`, and 0 returned. -/
def fail : Prog isa := seqs [zeroOut sDp sPl, zeroOut sDq sQl, zeroOut sQi sPl, .block [movi .x0 0]]

/-- The mask of `[j]` odd and'ed into `sMask`. -/
def andOdd (j : Nat) : List Instr :=
  ws ++ base j .x16 ++ [movi .x7 0, ld .x3 .x16] ++ oddMask ++
    [ldh .x3 sMask, .logic .and .x .x15 .x15 .x3, sth .x15 sMask]

/-- The mask of `p q = n` and'ed into `sMask`: `p q` (`⌈p_len / 8⌉` rows of
`⌈q_len / 8⌉` words) into arrays `aU` and `aV` (`2 w + 4` words, from
zero), then the OR of its words' `XOR` with `n`'s over `w` words and of
its other `w + 4` words, zero iff `p q = n`. -/
def pqCheck : List (Prog isa) :=
  [zeroA aU, zeroA aV,
    .block (ws ++ base aP .x5 ++ base aQ .x9 ++ base aU .x8 ++ [mov .x11 .x5, ldh .x12 sQl, .addImm .x .x12 .x12 7,
      .lsr .x .x12 .x12 3, ldh .x13 sPl, .addImm .x .x13 .x13 7, .lsr .x .x13 .x13 3, movi .x7 0]), Crt.mulRows] ++
  eqA aU aN ++
  [.block [.addImm .x .x14 .x12 4], countLoop .x14 [ld .x3 .x16, .logic .orr .x .x9 .x9 .x3, next .x16],
    .block andZero]

/-- `inverse`'s start: `(u, v, x₁, x₂) := (q, p, 1, 0)`. -/
def invSetup : List (Prog isa) :=
  [zeroA aU, copyA aU aQ, zeroA aV, copyA aV aP, zeroA aX₁, .block (setOneA aX₁), zeroA aX₂]

/-- `a` if `wordGuard` passes, `b` otherwise. -/
def guarded (a b : Prog isa) : Prog isa := .seq (.block (wordGuard sPl sQl)) (.ite (.zero .x .x9) a b)

/-- From `w` in `x12`, for `n = w / 2` (in `x5`) and the `K = 15 n + 10`
doublings the batches leave: `x13 := Q = ⌊(K - 1) / 64⌋` and
`x15 := T = (K - 1) mod 64 + 1`, so that `K = 64 Q + T` with `1 ≤ T ≤ 64`. -/
def tailK : List Instr :=
  [.lsr .x .x5 .x12 1, .lsl .x .x6 .x5 4, .sub .x .x6 .x6 .x5, .addImm .x .x6 .x6 9, .lsr .x .x13 .x6 6,
    movi .x3 63, .logic .and .x .x15 .x6 .x3, .addImm .x .x15 .x15 1]

/-- A doubling's start: `x16 = x17 :=` `[aX₂]`'s base, `x14 := n + 1` and the
carry cleared. -/
def dblSetup : List Instr :=
  base aX₂ .x16 ++ [mov .x17 .x16, .addImm .x .x14 .x5 1, movi .x7 0, .adds .x .x3 .x7 .x7]

/-- `[aX₂] := [aX₂] 2^T` over its low `n + 1` words, by `T` doublings in
place. -/
def tailDbl : Prog isa :=
  .loop (.seq (.block dblSetup) (.seq (countLoop .x14 dblBody) (.block [.subImm .x .x15 .x15 1])))
    (.nonzero .x .x15)

/-- `place` after `ws`. -/
def placeRest : List Instr :=
  tailK ++ base aX₂ .x16 ++ base aC .x17 ++ [.lsl .x .x3 .x13 3, .add .x .x17 .x17 .x3, .addImm .x .x12 .x5 1]

/-- `[aC] := [aX₂] 2^(64 Q)`: `[aX₂]`'s low `n + 1` words copied to `[aC]`'s
words from `Q` (`[aC]` zero). -/
def place : List Instr := ws ++ placeRest

/-- `L = n + Q + 1 = ⌊(79 n + 9) / 64⌋ + 1` words of the dividend, from
`w = 2 n` in `x12` (`x13` alone). -/
def tailLen : List Instr :=
  [.lsl .x .x13 .x12 2, .add .x .x13 .x13 .x12, .lsl .x .x13 .x13 4, .sub .x .x13 .x13 .x12, .lsr .x .x13 .x13 1,
    .addImm .x .x13 .x13 9, .lsr .x .x13 .x13 6, .addImm .x .x13 .x13 1]

/-- In place of the doublings when `wordGuard` passes: `[aX₂] := [aX₂] 2^K mod p`,
`2^T` by doublings of `[aX₂] < p` (which fits `n + 1` words), then `2^(64 Q)`
by its place in `[aC]`, and the remainder by `wdiv` (`[aC]` two arrays
above `[aX₂]`). -/
def qTail : List (Prog isa) :=
  [.block (ws ++ tailK), tailDbl, zeroA aC, .block place, copyWords,
    wdiv aC aP aX₂ aT [.lsr .x .x12 .x12 1] tailLen
      [.lsl .x .x16 .x12 5, .addImm .x .x16 .x16 24, .add .x .x16 .x11 .x16]]

/-- `invPart`'s inverse and check of `gcd(q, p) = 1`, without `qTail`. -/
def invGcd : List (Prog isa) :=
  invSetup ++ ([guarded (inverseAtS (nCalc sPl sQl) aU aV aX₁ aX₂ aP aT)
      (inverseAt (nCalc sPl sQl) aU aV aX₁ aX₂ aP aT), zeroA aC, .block (setOneA aC)] ++
    (eqA aV aC ++ [.block andZero]))

/-- `qInv = q⁻¹ mod p` into `aX₂`, at the primes' width
`⌈max(p_len, q_len) / 8⌉` (`nCalc`), and `gcd(q, p) = 1` and'ed into
`sMask`. When `wordGuard` passes, the inverse leaves out its doublings
(`inverseAtS`) and `qTail` does their work after the check. -/
def invPart : List (Prog isa) := invGcd ++ [guarded (seqs qTail) (.block [])]

/-- `[aC] := [j] - 1` (for an odd `[j]`, whose low word is not zero), then
`[aU] := d`. -/
def divisor (j : Nat) : List (Prog isa) :=
  [zeroA aC, copyA aC j, .block (decA aC), zeroA aU, copyA aU aD]

/-- `dX = d mod ([j] - 1)` into `aV`: by `wdiv` (with `w / 2` words of
`[j] - 1` and the `w` of `d`) if `wordGuard` passes, by `divmod` otherwise. -/
def wordChoice (j : Nat) : Prog isa :=
  .seq (.block (wordGuard sPl sQl)) (.ite (.zero .x .x9)
    (seqs (divisor j ++ [wdiv aD aC aV aT [.lsr .x .x12 .x12 1] [mov .x13 .x12]
      [.lsl .x .x16 .x12 5, .addImm .x .x16 .x16 24, .add .x .x16 .x11 .x16]]))
    (seqs (divisor j ++ [divmod aU aV aC aT])))

/-- The computation, once `n` is known valid. -/
def main : Prog isa := seqs ([
  .block head] ++ loadA aN sN sK ++ loadA aP sP sPl ++ loadA aQ sQ sQl ++ loadA aD sD sDl ++ pqCheck ++ invPart ++
  -- `dP = d mod (p - 1)` into `aX₁` and `dQ = d mod (q - 1)` in `aV`.
  [wordChoice aP, zeroA aX₁, copyA aX₁ aV, wordChoice aQ] ++
  storeA aX₂ sQi sPl sMask ++ storeA aX₁ sDp sPl sMask ++ storeA aV sDq sQl sMask ++
  [.block retMask])

/-- `vg_rsa_crt_values`. -/
def code : Prog isa :=
  .seq (.block (entry ++ invalid)) (.ite (.zero .x .x9) fail main)

end CrtValues

end VG.Impl.Rsa.AArch64.Keys
