-- Copyright 2020-2021 The OpenSSL Project Authors. All Rights Reserved.
-- Copyright (c) 2020-2021, Intel Corporation. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# aws-lc's dual RSAZ gathers

rind's naked functions `low::x86_64::rsaz_avx512::extract_multiplier_2x30_win5`
and `extract_multiplier_2x40_win5`, aws-lc's `rsaz-3k-avx512.pl` and
`rsaz-4k-avx512.pl` gathers, in rind's model of x86_64:
`extract_multiplier_2xH_win5(r = rdi, table = rsi, i = rdx, j = rcx)`, `H` 30
or 40 limbs padded to 32 or 40 words. The table holds 32 entries of `2H`
words, a value for each of two moduli; the routine copies the first value of
entry `i` and the second of entry `j` to `r`, reading every entry. A counter
in every quadword of a vector steps from 0 by the static `ones`; each entry's
`vpcmpq` sets an opmask register's low four bits where the counter is the
index, and `vpblendmq` takes the entry's quadwords under it.

`x30` keeps the whole pair in sixteen registers through one pass, the first
value under `k1` and the second under `k2`; `x40` makes two passes of ten,
one per value, restoring `rsi` from `r10` between them.

`admin/prove lean` checks that `function x30 repRet` and `function x40
repRet` are the functions' bytes and relocations as rind's Linux release
build emits them, from aws-lc's text, which the blocks below follow line for
line, and that the static `ones` begins with `ones`' words.
-/

namespace Rind.X86_64.RsazGatherX2

open VG VG.X86_64

/-- The static the counter steps by. -/
def onesName : String := "ones"

/-- `ones`: 1 in each quadword of its first 32 bytes, then the zeros the
products read. -/
def ones : List (BitVec 64) := [1, 1, 1, 1, 0, 0, 0, 0]

def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- The registers that hold the gathered quadwords, in order. -/
def regs : List VReg :=
  [.lo .xmm0, .lo .xmm1, .lo .xmm2, .lo .xmm3, .lo .xmm4, .lo .xmm5,
   .hi .xmm16, .hi .xmm17, .hi .xmm18, .hi .xmm19, .hi .xmm20, .hi .xmm21,
   .hi .xmm22, .hi .xmm23, .hi .xmm24, .hi .xmm25]

/-- Each register of `rs` from `off`, 32 bytes apart, blended from the
entry at `rsi` under `k`, through `tmp`. -/
def blends (tmp : VReg) (k : KReg) (off : Nat) : List VReg → List Instr
  | [] => []
  | r :: rs => .vg (.evLoad tmp (m .rsi off)) :: .vpblendmq r k r tmp :: blends tmp k (off + 32) rs

/-- Each register of `rs` stored from `off`, 32 bytes apart, to `rdi`. -/
def stores (off : Nat) : List VReg → List Instr
  | [] => []
  | r :: rs => .vg (.evStore (m .rdi off) r) :: stores (off + 32) rs

/-- Each register of `rs` copied from `ymm0`. -/
def zeros (rs : List VReg) : List Instr := rs.map fun r => .vg (.eop (.vmovdqa64 r (.lo .xmm0)))

/-- The counter steps by `ones`, `rsi` moves to the next entry, and the loop
runs until it reaches `rax`. -/
def step (count onesReg : VReg) (bytes : Nat) : List Instr :=
  [.vg (.eop (.bin .vpaddq count count onesReg)),
   .vg (.alu .add .rsi (.imm (BitVec.ofNat 32 bytes))),
   .vg (.alu .cmp .rax (.reg .rsi))]

/-- The loop over the 32 entries, aligned to 32 bytes. -/
def pass (body : List Instr) : Prog isa := .loop (.seq (.block [.align 32]) (.block body)) (.vg .ne)

/-- `extract_multiplier_2x30_win5`'s setup: the step in `ymm30`, `i` in each
quadword of `ymm28` and `j` of `ymm29`, the table's end in `rax`, and the
counter in `ymm27` and the registers zeroed. -/
def init30 : List Instr :=
  [.endbr64,
   .rip (.vmovdqa64 (.hi .xmm30)) onesName ones,
   .vpbroadcastqR (.hi .xmm28) .rdx,
   .vpbroadcastqR (.hi .xmm29) .rcx,
   .lea .rax (m .rsi 16384),
   .vg (.vop (.vbin .vpxor .l128 .xmm0 .xmm0 .xmm0))] ++
  zeros (.hi .xmm27 :: regs.drop 1)

/-- Its loop's body: the first value's 8 vectors under `k1`, the second's
under `k2`, each through `ymm26`. -/
def body30 : List Instr :=
  [.vpcmpqEq .k1 (.hi .xmm28) (.hi .xmm27), .vpcmpqEq .k2 (.hi .xmm29) (.hi .xmm27)] ++
  blends (.hi .xmm26) .k1 0 (regs.take 8) ++ blends (.hi .xmm26) .k2 256 (regs.drop 8) ++
  step (.hi .xmm27) (.hi .xmm30) 512

/-- `extract_multiplier_2x30_win5` but for its `ret`: entries of 512 bytes. -/
def x30 : Prog isa := .seq (.block init30) (.seq (pass body30) (.block (stores 0 regs)))

/-- The registers `extract_multiplier_2x40_win5` gathers each value into. -/
def regs40 : List VReg := regs.take 10

/-- `extract_multiplier_2x40_win5`'s setup: the step in `ymm24`, `i` in each
quadword of `ymm22` and `j` of `ymm23`, the table's end in `rax` and its
start in `r10`, and the registers and the counter in `ymm21` zeroed. -/
def init40 : List Instr :=
  [.endbr64,
   .rip (.vmovdqa64 (.hi .xmm24)) onesName ones,
   .vpbroadcastqR (.hi .xmm22) .rdx,
   .vpbroadcastqR (.hi .xmm23) .rcx,
   .lea .rax (m .rsi 20480),
   .vg (.mov .r10 (.reg .rsi)),
   .vg (.vop (.vbin .vpxor .l128 .xmm0 .xmm0 .xmm0))] ++
  zeros (regs40.drop 1) ++
  [.vg (.eop (.bin .vpxorq (.hi .xmm21) (.hi .xmm21) (.hi .xmm21)))]

/-- A loop's body: the value at `off` in each entry, under `k1` from the
index in `index`, through `ymm20`. -/
def body40 (index : VReg) (off : Nat) : List Instr :=
  [.vpcmpqEq .k1 index (.hi .xmm21)] ++ blends (.hi .xmm20) .k1 off regs40 ++ step (.hi .xmm21) (.hi .xmm24) 640

/-- Between the passes: `rsi` back to the table's start, and the counter zeroed. -/
def mid40 : List Instr := [.vg (.mov .rsi (.reg .r10)), .vg (.eop (.bin .vpxorq (.hi .xmm21) (.hi .xmm21) (.hi .xmm21)))]

/-- `extract_multiplier_2x40_win5` but for its `ret`: entries of 640 bytes,
the first value from `i` in `ymm22`, then the second from `j` in `ymm23`. -/
def x40 : Prog isa :=
  .seq (.block init40)
    (.seq (pass (body40 (.hi .xmm22) 0))
      (.seq (.block (stores 0 regs40))
        (.seq (.block mid40)
          (.seq (pass (body40 (.hi .xmm23) 320)) (.block (stores 320 regs40))))))

end Rind.X86_64.RsazGatherX2
