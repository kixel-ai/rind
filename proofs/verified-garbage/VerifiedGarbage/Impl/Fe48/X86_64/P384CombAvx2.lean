module

public import VerifiedGarbage.Impl.Fe48.X86_64.CombAvx2
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TComb

/-!
# P-384 on x86-64 with AVX2: multiples of the generator

`[k]G` for a secret `k`, with elements of eight limbs of 48 bits (`P384Avx2.lean`), from the comb's table
(`VG_P384_COMB`), by its 55 Booth digits of the odd one of `k` and `n - k`, one at a time (`CombAvx2.lean`): no addition
is then of a point to itself or to its negative.

The table is in Montgomery's form, whose elements are `x R` for `R = 2^384`. The accumulator has `ZZ / R` and `ZZZ / R`
for its `ZZ` and `ZZZ`, so that an entry needs no product of its own: it starts as the first entry `(x R, y R)` by
`[1, 1, y R, x R] / R`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.Avx2.Comb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.P384.Comb (RX RY RZ DX S1 KS)

/-! ## The working space

The constants (`knum .avx2`) and the mask that keeps the accumulator at `KC + 224`; the entry selected; the odd scalar
between two words of zeros, so that Booth's digit `j` is the byte at bit `7 j + 63`; and `1 / R` at `P384.RI`. -/

def KC : Nat := 3296
def EN : Nat := 3648
def KD : Nat := 3776

/-! ## The entries -/

/-- The point of digit `rbx` into slot `SE`, as `(x, y, 0, 0)`: its entry selected to `EN` (zeros for a digit of zero), and
its limbs. -/
def pointCode : List Instr :=
  Fe48.X86_64.Comb.booth KD ++ CombAvx2.index ++ P384.Comb.table ++ selPassY EN 64 96 3 (qY 6) ++
    ([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ limbsV .avx2 ++ saveE .avx2

def point : Prog isa := .call "vg_p384_comb_point_avx2" (.block pointCode)

/-! ## The loop -/

/-- `[1, 1, y, x]` from slot `SE`, and `1 / R` as the second factors. -/
def set1 : List Instr :=
  ([.alu32 .xor .rax (.reg .rax)] : List Instr) ++ ((List.range 7).map fun i => .store (sc (la SE 3 (i + 1))) .rax) ++
    ([.mov32 .rax (.imm 1), .store (sc (la SE 3 0)) .rax] : List Instr) ++
    ((List.range 8).flatMap fun i => [Vec.avx2.lds 8 SLOTS i SE i, Vec.avx2.prm i i 3 3 1 0]) ++ riY .avx2

/-- The accumulator and the mask that keeps it, for an addition that only makes `R` and `P` for the next point. -/
def set2 : List Instr :=
  ((List.range 8).flatMap fun i => [Vec.avx2.sts 8 SLOTS SA i i, Vec.avx2.sts 8 SLOTS SB i i]) ++
    ([.alu32 .xor .r12 (.reg .r12), .alu .sub .r12 (.imm 1)] : List Instr)

/-- The accumulator `(x, y)`, with `ZZ = ZZZ = 1`, from the entry `(x R, y R)` in slot `SE`. -/
def set : Prog isa := .seq (.block set1) <| .seq (mul4 .avx2) (.block set2)

def step : Prog isa := CombAvx2.step 8 SLOTS 224 55 point (mul4 .avx2)

/-- The odd scalar, the constants and the first digit. -/
def init : List Instr :=
  ([.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax, .store (sc (KD + 56)) .rax] : List Instr) ++ copy 6 (KD + 8) KS ++
    oddScalar 6 Spec.P384.curve.n (KD + 8) S1 ++ setConst 8 P384.RI (limbWords rInv) ++ setConst 28 KC (knum .avx2) ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `R` from the sum, which has `Z⁵ / R²`, `1 / R` of it, as its last coordinate. -/
def toR (M : Mod) : Prog isa :=
  .seq (.block (carE .avx2 ++ save ST .avx2 ++ ([.vop .vzeroupper] : List Instr) ++ pack M 0 RX ++ pack M 1 RY ++ pack M 2 RZ ++
    setConst 6 DX (2 ^ 768 % Spec.P384.p)))
    (fprogB M [.mul RZ RZ DX])

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <|
  .seq point <| .seq set <| .seq (.loop step .ne) <| .seq (.block (CombAvx2.out 8 SLOTS)) <| .seq (mul4 .avx2) <| .seq (toR M) <|
  .block (Mont.X86_64.sub M S1 208 RY ++ Fe48.X86_64.Comb.parity KS ++ sel 6 RY RY S1)

end VG.Impl.Fe48.X86_64.P384.Avx2.Comb
