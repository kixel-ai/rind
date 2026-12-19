module

public import VerifiedGarbage.Impl.Fe48.X86_64.Pts

/-!
# Multiples of the generator in vectors, on x86-64 with AVX2

What the combs of P-384 (`P384CombAvx2.lean`) and P-521 (`P521CombAvx2.lean`) share: the addition of an entry to the
accumulator, for elements of `n` limbs in slots from `base`, and the constants at `r10`, the mask that keeps the
accumulator after them at `r10 + ko`.

The accumulator is `(X, Y)` with `ZZ = Z²` and `ZZZ = Z³`, in slot `SA` as `[ZZ, ZZZ, Y, X]`. An addition of `(x, y)` is
12 products, in three vectors, as with AVX512_IFMA (`Comb.lean`): its first two, `ZZ x` and `ZZZ y`, are done with the
addition before, which leaves `[_, _, R, P]` for `P = ZZ x - X` and `R = ZZZ y - Y` in slot `SB`. The second factors of
products are in the product's slots (`Vec.avx2`), and the mask that keeps the accumulator for a digit of zero is applied
as `a + ((b - a) & mask)`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.CombAvx2

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64

section
variable (n base ko : Nat)

/-- A limb of the second factor, the registers a block has for a while, and the mask. -/
def y : Nat := n
def t (k : Nat) : Nat := n + 1 + k
def km : Nat := n + 4

/-- `a`, with the bits of the mask of `x - a` added: `x` where the mask is all ones, else `a`. -/
def keepIn (a x : Nat) : List Instr :=
  [Vec.avx2.psb (t n 2) x a, .vop (.vbin .vpand .l256 (yr (t n 2)) (yr (t n 2)) (yr (km n))), Vec.avx2.pad a a (t n 2)]

/-- `[ZZ, ZZZ, R, P]` by `[x', y', R, P]`, for the next entry `(x', y')` in slot `SE`. -/
def madd1 : List Instr := Vec.avx2.limbsY n [(29, 12)] fun bl i =>
  [Vec.avx2.lds n base i SA i, Vec.avx2.lds n base (t n 0) SB i, Vec.avx2.lds n base (y n) SE i, bl i (t n 0) 29, bl (y n) (t n 0) 29]

/-- After `[ZZ x', ZZZ y', R², P²]`: `[ZZ x', ZZ, X, P]` by `P²`. -/
def madd2 : List Instr := Vec.avx2.limbsY n [(31, 1), (30, 8)] fun bl i =>
  [Vec.avx2.sts n base SE i i, Vec.avx2.prm (y n) i 3 3 3 3, Vec.avx2.lds n base (t n 0) SA i, Vec.avx2.prm (t n 0) (t n 0) 0 0 3 0,
    Vec.avx2.lds n base (t n 1) SB i, bl (t n 0) (t n 1) 30, bl (t n 0) i 31, Vec.avx2.mov i (t n 0)]

/-- After `[ZZ' x', ZZ', X P², P³]`: `[ZZZ, ZZZ y', R, Y]` by `[P³, P³, X P² - X', P³]`. -/
def madd3 : List Instr := Vec.avx2.limbsY n [(29, 2), (30, 4)] fun bl i =>
  [Vec.avx2.prm (y n) i 3 3 3 3, Vec.avx2.pad (t n 0) i i, Vec.avx2.pad (t n 0) (t n 0) (y n), Vec.avx2.lds n base (t n 1) SE i,
    Vec.avx2.psb (t n 0) (t n 1) (t n 0), Vec.avx2.psb (t n 2) i (t n 0), bl (y n) (t n 2) 30, bl i (t n 0) 30, Vec.avx2.sts n base ST i i,
    Vec.avx2.lds n base (t n 0) SA i, Vec.avx2.prm (t n 0) (t n 0) 1 1 1 2, bl (t n 0) (t n 1) 29, Vec.avx2.lds n base (t n 2) SB i,
    bl (t n 0) (t n 2) 30, Vec.avx2.mov i (t n 0)]

/-- After `[ZZZ', ZZZ' y', R (X P² - X'), Y P³]`: the sum, or the accumulator before by the mask at `r10 + ko`, and its
`[_, _, R', P']` for `(x', y')`. -/
def madd4 : List Instr := .vmovdquLoad .l256 (yr (km n)) (at_ .r10 ko) :: Vec.avx2.limbs n [(27, 2), (28, 4), (29, 1)] fun bl _ i =>
  [Vec.avx2.lds n base (t n 0) ST i, Vec.avx2.mov (t n 1) (t n 0), bl (t n 1) i 29, Vec.avx2.prm (t n 1) (t n 1) 1 0 2 2,
    Vec.avx2.prm (t n 2) i 3 3 3 3, Vec.avx2.psb (t n 2) i (t n 2), bl (t n 1) (t n 2) 28, Vec.avx2.lds n base (t n 2) SA i] ++
  keepIn n (t n 1) (t n 2) ++ [Vec.avx2.sts n base SA i (t n 1), bl (t n 0) i 27, Vec.avx2.lds n base (t n 2) SE i] ++ keepIn n (t n 0) (t n 2) ++
  [Vec.avx2.prm (t n 0) (t n 0) 1 1 1 0, Vec.avx2.psb (t n 0) (t n 0) (t n 1), Vec.avx2.sts n base SB i (t n 0)]

/-- The addition, with the products of `mul4`. -/
def madd (mul4 : Prog isa) : Prog isa :=
  .seq (.block (madd1 n base)) <| .seq mul4 <| .seq (.block (madd2 n base)) <| .seq mul4 <| .seq (.block (madd3 n base)) <|
  .seq mul4 (.block (madd4 n base ko))

/-- `[X, Y, ZZ, _]` by `[ZZZ, ZZ, ZZZ, _]`: projective coordinates. -/
def out : List Instr := Vec.avx2.limbsY n [] fun _ i =>
  [Vec.avx2.lds n base i SA i, Vec.avx2.prm (y n) i 1 0 1 1, Vec.avx2.prm i i 3 2 0 0]

/-- The magnitude in `r8`, and `r12` all ones if it is zero. -/
def index : List Instr := [.mov .r8 (.reg .rax), .alu .cmp .r8 (.imm 1), .alu .sbb .r12 (.reg .r12)]

/-- The mask for the next addition from `r12`. -/
def putKeep : List Instr := (List.range 4).map fun i => .store (at_ .r10 (ko + 8 * i)) .r12

/-- The point of digit `rbx` added, and the next one selected by `point`, if there is one of the `d` digits. -/
def step (d : BitVec 32) (point mul4 : Prog isa) : Prog isa :=
  .seq (.block (putKeep ko ++ ([.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm d)] : List Instr))) <|
  .seq (.ite .e (.block []) point) <| .seq (madd n base ko mul4) (.block [.alu .cmp .rbx (.imm d)])

end

end VG.Impl.Fe48.X86_64.CombAvx2
