module

public import VerifiedGarbage.Impl.Fe48.X86_64.Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Spec.P384

/-!
# P-384 on x86-64 with AVX512_IFMA: multiples of the generator

`[k]G` for a secret `k`, in vectors (`P384.lean`), from the comb's table
(`VG_P384_COMB`), by 55 digits (`Comb.lean`, with `D = 27`).

The table is in Montgomery's form, whose elements are `x R` for `R = 2^384`.
The accumulators have `ZZ / R` and `ZZZ / R` for their `ZZ` and `ZZZ`, so that an
entry needs no product of its own.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.Comb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb

/-! ## The working space

The constants; the odd scalar and two between two words of zeros, so that Booth's
digit `j` is the byte at bit `7 j + 63`; the entry selected; the two entries from
which it is selected; and `1 / R`, for the accumulators. -/

def KC : Nat := 3296
def KD : Nat := 3968
def EN : Nat := 3648
def E2 : Nat := 3776
def RI : Nat := 4096

/-- The slots of two vectors. -/
def WIDE : Nat := 4160

/-- The point's coordinates, the scalar, and two elements' space. -/
def RX : Nat := 736
def RY : Nat := 784
def RZ : Nat := 832
def DX : Nat := 880
def S1 : Nat := 1024
def KS : Nat := 1552

/-! ## The entries -/

/-- `rdx` at the digit's table. -/
def table : List Instr :=
  [.mov .rax (.reg .rbx), .mov32 .rcx (.imm 6144), .mul .rcx, .leaSym .rdx "VG_P384_COMB", .alu .add .rdx (.reg .rax)]

/-- The two entries that the high bits choose to `E2`, then the one that the low bit does to `EN`. -/
def select : Prog isa :=
  .seq (rows 1 3 E2) <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 E2))] : List Instr) ++
    ([32, 0].flatMap fun c => tree 96 10 1 c 0 ++ ([.vmovdqu32Store (sc (EN + c)) .xmm0] : List Instr)) ++ ([.vop .vzeroupper] : List Instr))

/-- The point of digit `rbx`, as `(x, y, 0, 0)`. -/
def point : Prog isa := .call "vg_p384_comb_point_ifma" <|
  .seq (.block (booth KD ++ index ++ table)) <| .seq select <|
  .block (([.mov .rdx (.reg .rdi), .alu .add .rdx (.imm (BitVec.ofNat 32 EN))] : List Instr) ++ limbsV)

/-! ## The loop -/

/-- Products of two vectors in each half. -/
def mul8 : Prog isa := .call "vg_p384_mul8_ifma" (.block (car2Z ++ mulZ))

/-- The first points: the first digit's, and `-2 G`. -/
def first : Prog isa :=
  .seq point <|
  .block (saveH 8 WIDE ST 0 ++ ([.leaSym .rdx "VG_P384_COMB", .alu .add .rdx (.imm 96), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.imm 1)] : List Instr) ++
    limbsV ++ saveH 8 WIDE ST 1 ++ ([.alu .add .rbx (.imm 1)] : List Instr))

/-- The accumulators, and the points after the first. -/
def set : Prog isa :=
  .seq (pair 8 WIDE 27 point) <| .seq (.block (start1 8 WIDE ++ rhoZ 8 RI)) <| .seq mul8 (.block (rhoZ 8 RI ++ start2 8 WIDE))

/-- The odd scalar and two, and the constants. -/
def init : List Instr :=
  ([.alu32 .xor .rax (.reg .rax), .store (sc KD) .rax, .store (sc (KD + 56)) .rax] : List Instr) ++ copy 6 (KD + 8) KS ++
    oddScalar 6 Spec.P384.curve.n (KD + 8) S1 ++ setConst 6 S1 2 ++ chainW .add .adc 6 (KD + 8) (KD + 8) S1 ++ setConst 8 RI (limbWords rInv) ++ setConst 30 KC knum ++
    ([.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 KC)), .alu32 .xor .rbx (.reg .rbx)] : List Instr)

/-- `R` from the sum, which has `Z⁵`, `1 / R` of it, as its last coordinate. -/
def toR (M : Mod) : Prog isa :=
  .seq (.block (carI ++ save ST ++ ([.vop .vzeroupper] : List Instr) ++ pack M 0 RX ++ pack M 1 RY ++ pack M 2 RZ ++ setConst 6 DX (2 ^ 768 % Spec.P384.p)))
    (fprogB M [.mul RZ RZ DX])

/-- `[k]G` into `R`, in projective coordinates, for the `k` at `KS`, below the order and not zero. -/
def comb (M : Mod) : Prog isa :=
  .seq (.block init) <|
  .seq first <| .seq set <| .seq (.loop (stepD 8 WIDE 27 point mul8) .ne) <| .seq (sum 8 SLOTS mul4 WIDE RI) <| .seq (toR M) <|
  .block (Mont.X86_64.sub M S1 208 RY ++ parity KS ++ sel 6 RY RY S1)

end VG.Impl.Fe48.X86_64.P384.Comb
