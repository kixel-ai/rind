module

public import VerifiedGarbage.Impl.Fe48.X86_64.Pts
public import VerifiedGarbage.Impl.Mont.X86_64

/-!
# Multiples of the generator in vectors, on x86-64 with AVX512_IFMA

What the combs of P-384 (`P384Comb.lean`) and P-521 (`P521Comb.lean`) share.
`[k]G` for a secret `k` is the sum of Booth digits of 7 bits, each added to the
accumulator as an entry of its own table of 64 points, none of which is read
more than another. The digits are those of `o + 2` for the odd one `o` of `k` and
`n - k`, in two sums: the lower `D + 1` of the `2 D + 1` digits, and `-2 G` and the
other `D`. No addition is then of a point to itself or to its negative, and the
two sums take the halves of `zmm` registers and are added at the end.

An accumulator is `(X, Y)` with `ZZ = Z²` and `ZZZ = Z³`, in slot `SA` as
`[ZZ, ZZZ, Y, X]`. An addition of `(x, y)` is 12 products, in three vectors:
its first two, `ZZ x` and `ZZZ y`, are done with the addition before, which
leaves `[_, _, R, P]` for `P = ZZ x - X` and `R = ZZZ y - Y` in slot `SB`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.Comb

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Impl.Mont.X86_64 (sc)

/-! ## Instructions

On `ymm` registers, or (`z`) on `zmm` registers, whose halves are two accumulators' vectors: each limb is then in 64
bytes of a slot. -/

open VG.Impl.P256.X86_64.Ifma (ebin eperm eblend emov eload estore econst)

section
variable (z : Bool)

def ad (d a b : Nat) : Instr := ebin z .vpaddq (v d) (v a) (v b)
def su (d a b : Nat) : Instr := ebin z .vpsubq (v d) (v a) (v b)
def pm (d a i0 i1 i2 i3 : Nat) : Instr := eperm z (v d) (v a) (BitVec.ofNat 8 (i0 + 4 * i1 + 16 * i2 + 64 * i3))
/-- `d`, with the lanes of the mask in `m` from `a`. -/
def bd (d a m : Nat) : Instr := eblend z (v d) (v a) (v m)
def mv (d a : Nat) : Instr := emov z (v d) (v a)
/-- The mask of the lanes `m`. -/
def ms (r m : Nat) : Instr := econst z (v r) (at_ .r10 (128 + 8 * maskAt m))
/-- The mask at `r10 + 240`, all ones if the digit before was zero, into register 30. -/
def keep : Instr := eload z (v 30) (at_ .r10 240)

variable (n base : Nat)

def slz (f i : Nat) : MemOp := at_ .rdi (base + (64 * n * f + 64 * i))
def ld (d f i : Nat) : Instr := eload z (v d) (match z with | false => sl n base f i | true => slz n base f i)
def st (f i r : Nat) : Instr := estore z (match z with | false => sl n base f i | true => slz n base f i) (v r)

end

/-! ## The addition, for elements of `n` limbs and slots from `base` -/

section
variable (n base : Nat) (z : Bool := false)

/-- `[ZZ, ZZZ, R, P]` by `[x', y', R, P]`, for the next entry `(x', y')` in slot `SE`. -/
def madd1 : List Instr := limbs n [ms z 29 12] fun i => let t := (2 * n + ·)
  [ld z n base i SA i, ld z n base (t 0) SB i, ld z n base (n + i) SE i, bd z i (t 0) 29, bd z (n + i) (t 0) 29]

/-- After `[ZZ x', ZZZ y', R², P²]`: `[ZZ x', ZZ, X, P]` by `P²`. -/
def madd2 : List Instr := limbs n [ms z 31 1, ms z 30 8] fun i => let t := (2 * n + ·)
  [st z n base SE i i, pm z (n + i) i 3 3 3 3, ld z n base (t 0) SA i, pm z (t 0) (t 0) 0 0 3 0, ld z n base (t 1) SB i, bd z (t 0) (t 1) 30, bd z (t 0) i 31, mv z i (t 0)]

/-- After `[ZZ' x', ZZ', X P², P³]`: `[ZZZ, ZZZ y', R, Y]` by `[P³, P³, X P² - X', P³]`. -/
def madd3 : List Instr := limbs n [ms z 29 2, ms z 30 4] fun i => let t := (2 * n + ·)
  [pm z (n + i) i 3 3 3 3, ad z (t 0) i i, ad z (t 0) (t 0) (n + i), ld z n base (t 1) SE i, su z (t 0) (t 1) (t 0), su z (t 2) i (t 0),
    bd z (n + i) (t 2) 30, bd z i (t 0) 30, st z n base ST i i, ld z n base (t 0) SA i, pm z (t 0) (t 0) 1 1 1 2, bd z (t 0) (t 1) 29, ld z n base (t 2) SB i, bd z (t 0) (t 2) 30,
    mv z i (t 0)]

/-- After `[ZZZ', ZZZ' y', R (X P² - X'), Y P³]`: the sum, or the accumulator before by the mask, and its `[_, _, R', P']` for `(x', y')`. -/
def madd4 : List Instr := limbs n [ms z 27 2, ms z 28 4, ms z 29 1, keep z] fun i => let t := (2 * n + ·)
  [ld z n base (t 0) ST i, mv z (t 1) (t 0), bd z (t 1) i 29, pm z (t 1) (t 1) 1 0 2 2, pm z (t 2) i 3 3 3 3, su z (t 2) i (t 2), bd z (t 1) (t 2) 28,
    ld z n base (t 2) SA i, bd z (t 1) (t 2) 30, st z n base SA i (t 1), bd z (t 0) i 27, ld z n base (t 2) SE i, bd z (t 0) (t 2) 30, pm z (t 0) (t 0) 1 1 1 0,
    su z (t 0) (t 0) (t 1), st z n base SB i (t 0)]

def madd (mul4 : Prog isa) : Prog isa :=
  .seq (.block (madd1 n base z)) <| .seq mul4 <| .seq (.block (madd2 n base z)) <| .seq mul4 <| .seq (.block (madd3 n base z)) <| .seq mul4 (.block (madd4 n base z))

end

/-! ## The sum of the two accumulators

Of `[ZZ₁, ZZZ₁, Y₁, X₁]` in slot `SA` and `[ZZ₂, ZZZ₂, Y₂, X₂]` in slot `SB`, with each `ZZ` and `ZZZ` times `ρ`. With
`U₁ = X₁ ZZ₂`, `S₁ = Y₁ ZZZ₂`, `U₂ = X₂ ZZ₁` and `S₂ = Y₂ ZZZ₁`, `P = U₂ - U₁` and `R = S₂ - S₁`, it is
`X = ρ R² - P³ - 2 U₁ P²`, `Y = R (U₁ P² - X) - S₁ P³`, `ZZ = ZZ₁ ZZ₂ P²` and `ZZZ = ZZZ₁ ZZZ₂ P³`. -/

section
variable (n base : Nat)

/-- The accumulators in the halves of slot `SA` from `w`, in slots of their own. -/
def part2 (w : Nat) : List Instr :=
  ((List.range n).map fun i => ld true n w i SA i) ++
    (List.range n).flatMap fun i => [sts n base SA i i, .e5ExtractStore (sl n base SB i) (v i) 1]

/-- `[X₁, Y₁, X₂, Y₂]` by `[ZZ₂, ZZZ₂, ZZ₁, ZZZ₁]`. -/
def sum0 : List Instr := limbs n [mk 31 12] fun i => let t := (2 * n + ·)
  [lds n base i SA i, lds n base (t 0) SB i, prm (n + i) (t 0) 0 1 0 1, prm (t 1) i 0 1 0 1, bl (n + i) (t 1) 31, prm i i 3 2 3 2, prm (t 0) (t 0) 3 2 3 2,
    bl i (t 0) 31]

/-- After `[U₁, S₁, U₂, S₂]`: `[P, R, ZZ₁, ZZZ₁]` by `[P, R, ZZ₂, ZZZ₂]`. -/
def sum1 : List Instr := limbs n [mk 31 12] fun i => let t := (2 * n + ·)
  [sts n base ST i i, prm (t 0) i 2 3 2 3, psb i (t 0) i, sts n base SE i i, lds n base (t 0) SA i, prm (t 0) (t 0) 0 1 0 1, lds n base (t 1) SB i,
    prm (t 1) (t 1) 0 1 0 1, mov (n + i) i, bl (n + i) (t 1) 31, bl i (t 0) 31]

/-- After `[P², R², ZZ₁ ZZ₂, ZZZ₁ ZZZ₂]`, with `ρ` in the second vector: `[P, R², U₁, ZZ₁ ZZ₂]` by `[P², ρ, P², P²]`. -/
def sum2 : List Instr := limbs n [mk 29 1, mk 30 2, mk 31 4] fun i => let t := (2 * n + ·)
  [sts n base SA i i, prm (t 0) i 0 0 0 0, bl (t 0) (n + i) 30, mov (n + i) (t 0), prm i i 1 1 1 2, lds n base (t 0) SE i, bl i (t 0) 29, lds n base (t 1) ST i,
    prm (t 1) (t 1) 0 0 0 0, bl i (t 1) 31]

/-- After `[P³, ρ R², U₁ P², ZZ]`: `[R, S₁, ZZZ₁ ZZZ₂, _]` by `[U₁ P² - X, P³, P³, _]`. -/
def sum3 : List Instr := limbs n [mk 29 1, mk 30 2, mk 31 4] fun i => let t := (2 * n + ·)
  [prm (t 0) i 1 1 1 1, prm (t 1) i 2 2 2 2, prm (n + i) i 0 0 0 0, psb (t 0) (t 0) (n + i), psb (t 0) (t 0) (t 1), psb (t 0) (t 0) (t 1), psb (t 1) (t 1) (t 0),
    bl (n + i) (t 1) 29, bl i (t 0) 29, sts n base SB i i, lds n base i SE i, prm i i 1 1 1 1, lds n base (t 0) ST i, bl i (t 0) 30, lds n base (t 1) SA i,
    prm (t 1) (t 1) 3 3 3 3, bl i (t 1) 31]

/-- After `[R (U₁ P² - X), S₁ P³, ZZZ, _]`: projective coordinates, `[X, Y, ZZ, _]` by `[ZZZ, ZZ, ZZZ, _]`. -/
def sum4 : List Instr := limbs n [mk 29 1, mk 30 2] fun i => let t := (2 * n + ·)
  [prm (t 0) i 0 0 0 0, psb (t 0) (t 0) i, prm (n + i) i 2 2 2 2, lds n base (t 1) SB i, prm i (t 1) 3 3 3 3, bl (n + i) i 30, bl i (t 1) 29, bl i (t 0) 30]

/-- The limbs at `d`, each in all lanes, into the second vector. -/
def rhoV (d : Nat) : List Instr := (List.range n).map fun i => .evBroadcastLoad (v (n + i)) (sc (d + 8 * i))

def sum (mul4 : Prog isa) (w d : Nat) : Prog isa :=
  .seq (.block (part2 n base w ++ sum0 n base)) <| .seq mul4 <| .seq (.block (sum1 n base)) <| .seq mul4 <| .seq (.block (rhoV n d ++ sum2 n base)) <| .seq mul4 <|
  .seq (.block (sum3 n base)) <| .seq mul4 <| .seq (.block (sum4 n base)) mul4

end

/-! ## The entries -/

/-- Booth's digit `rbx`, of the number after a word of zeros at `d`: its magnitude in `rax`, and `r9` all ones if it is negative. -/
def booth (d : Nat) : List Instr :=
  [.mov .rcx (.reg .rbx), .shift .shl .rcx 3, .alu .sub .rcx (.reg .rbx), .alu .add .rcx (.imm 63), .mov .rdx (.reg .rcx), .shift .shr .rdx 3,
    .alu .add .rdx (.reg .rdi), .mov .rax (.mem (at_ .rdx d)), .alu .and .rcx (.imm 7), .shiftCl .shr .rax, .alu .and .rax (.imm 255),
    .mov .rdx (.reg .rax), .shift .shr .rdx 7, .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .rdx), .alu .xor .rax (.reg .r9), .alu .and .rax (.imm 255), .alu .add .rax (.imm 1), .shift .shr .rax 1]

/-- The entry less one in `r8`, and `r12` all ones if the digit is zero. -/
def index : List Instr := [.mov .r8 (.reg .rax), .alu .sub .r8 (.imm 1), .alu .sbb .r12 (.reg .r12)]

def xr (i : Nat) : XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15].getD i .xmm0

/-- Bit `b` of `r8` in all of `zmm (10 + b)`. -/
def mask (b : Nat) : List Instr :=
  [.mov .rax (.reg .r8), .shift .shl .rax (63 - b), .shift .shr .rax 63, .alu32 .xor .rcx (.reg .rcx), .alu .sub .rcx (.reg .rax), .vop (.vmovq (xr (10 + b)) .rcx),
    .zop (.vpbroadcastq (xr (10 + b)) (xr (10 + b)))]

/-- The 64 bytes at `rdx + o` of the one of `2^l` values of `len` bytes that the bits from `zmm m` on choose, into `zmm r`. -/
def tree (len m : Nat) : Nat → Nat → Nat → List Instr
  | 0, o, r => [.vmovdqu32Load (xr r) (at_ .rdx o)]
  | l + 1, o, r => tree len m l o r ++ tree len m l (o + 2 ^ l * len) (r + 1) ++ [.zop (.vpternlogd (xr r) (xr (r + 1)) (xr (m + l)) 0xD8)]

/-- The `64 c` bytes at `rdx` to `d`, from those of each group of `2^a` entries that the high bits of `r8` choose. -/
def rows (a c d : Nat) : Prog isa :=
  .seq (.block ((List.range 6).flatMap mask ++ ([.mov .r11 (.reg .rdi), .alu .add .r11 (.imm (BitVec.ofNat 32 d)), .mov32 .rcx (.imm (BitVec.ofNat 32 c))] : List Instr))) <|
  .loop (.block (tree (64 * c) (10 + a) (6 - a) 0 0 ++ ([.vmovdqu32Store (at_ .r11 0) .xmm0, .alu .add .rdx (.imm 64), .alu .add .r11 (.imm 64), .alu .sub .rcx (.imm 1)] : List Instr))) .ne

/-- The masks for the next additions, from `r13` and `r12`. -/
def putKeep : List Instr :=
  ((List.range 4).map fun i => .store (at_ .r10 (240 + 8 * i)) .r13) ++ (List.range 4).map fun i => .store (at_ .r10 (272 + 8 * i)) .r12

/-- `rcx` all ones if the number at `k` is even, else zero. -/
def parity (k : Nat) : List Instr := [.mov .rcx (.mem (sc k)), .alu .and .rcx (.imm 1), .alu .sub .rcx (.imm 1)]

/-! ## The loop

The first accumulator takes the digits below `D + 1`, the second those from there, from `-2 G`. -/

section
variable (n base D : Nat)

/-- The vector in half `h` of slot `f`. -/
def saveH (f h : Nat) : List Instr := (List.range n).map fun i => .evStore (at_ .rdi (base + (64 * n * f + 64 * i) + 32 * h)) (v i)

/-- The points of digits `rbx` and `rbx + D` into slot `SE`, by `ent`, which makes one. -/
def pair (ent : Prog isa) : Prog isa :=
  .seq ent <| .seq (.block (saveH n base SE 0 ++ ([.mov .r13 (.reg .r12), .alu .add .rbx (.imm (BitVec.ofNat 32 D))] : List Instr))) <|
  .seq ent (.block (saveH n base SE 1 ++ ([.alu .sub .rbx (.imm (BitVec.ofNat 32 D))] : List Instr)))

/-- The points of digits `rbx` and `rbx + D` added, and the next ones selected, if there are any. -/
def stepD (ent mul8 : Prog isa) : Prog isa :=
  .seq (.block (putKeep ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 (D + 1)))] : List Instr))) <|
  .seq (.ite .e (.block []) (pair n base D ent)) <| .seq (madd n base true mul8) (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 (D + 1)))])

/-- `ρ`'s limbs, at `d`, each in all lanes, into the second vector. -/
def rhoZ (d : Nat) : List Instr := (List.range n).flatMap fun i =>
  [.evBroadcastLoad (v (n + i)) (sc (d + 8 * i)), .e5op (.vinserti64x4 (v (n + i)) (v (n + i)) (v (n + i)) 1)]

/-- `[x', y', y, x]`, for the first points `(x, y)` in slot `ST` and the next ones in slot `SE`. -/
def start1 : List Instr := limbs n [ms true 31 12] fun i =>
  [ld true n base i SE i, ld true n base (2 * n) ST i, pm true (2 * n) (2 * n) 0 0 1 0, bd true i (2 * n) 31]

/-- The accumulators, with `ZZ = ZZZ = ρ`, and `R` and `P` for the next points, from those by `ρ`. -/
def start2 : List Instr := limbs n [ms true 31 3] fun i => [pm true (2 * n) i 1 1 1 0, su true (2 * n) (2 * n) i, st true n base SB i (2 * n), bd true i (n + i) 31, st true n base SA i i]

end

end VG.Impl.Fe48.X86_64.Comb
