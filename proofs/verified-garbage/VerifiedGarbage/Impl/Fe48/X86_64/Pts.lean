module

public import VerifiedGarbage.Impl.P256.X86_64.Ifma.Vec

/-!
# Points in vectors of four field elements, on x86-64 with AVX512_IFMA or AVX2

What P-384 (`P384.lean`) and P-521 (`P521.lean`) share, whose elements have
`n` limbs: everything between the products. A vector of four elements is `n`
`ymm` registers, or a slot of the working space, each with a limb of each, and
the blocks here are additions, subtractions and choices of lanes, a limb at a
time.

The accumulator `(X, Y, Z)` in Jacobian coordinates is in three slots (`SA`,
`SB` and `ST`) as `[Z, ·, Z², -X]`, `[·, 2 Y, -M, M]` and `[·, ·, ·, X²]`, for
`M = 3 (X² - Z⁴)`, and as `[2 Y + Z, 2 Y, M, 2 Y]` in the registers. A doubling
is three squares of four elements, which gives `(4 X', 8 Y', 2 Z')` of the double
`(X', Y', Z')`, and the addition of a point in affine coordinates four
products.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

/-- The operations of a block, and the values it leaves. -/
def blk (f : B (List Nat)) : List Op × List Nat := let r := f.run ⟨0, []⟩; (r.2.ops.reverse, r.1)

/-- Where a program has its vectors: slots `SA`, `SB`, `ST` (for what it needs for a while) and `SE` (an entry), from
`base` of the working space. -/
def SA : Nat := 1
def SB : Nat := 2
def ST : Nat := 3
def SE : Nat := 0

/-- The quadwords in which the masks of lanes are. -/
def maskWords : List Nat := [0, 0, 1, 0, 0, 0, 1, 1, 0, 0].map fun b => if b = 1 then 2 ^ 64 - 1 else 0

/-- Where in them the mask of the lanes `m` is. -/
def maskAt (m : Nat) : Nat := match m with
  | 4 => 0 | 2 => 1 | 1 => 2 | 8 => 3 | 12 => 4 | 6 => 5 | _ => 6

abbrev v (r : Nat) : VReg := vreg r
def pad (d a b : Nat) : Instr := .eop (.bin .vpaddq (v d) (v a) (v b))
def psb (d a b : Nat) : Instr := .eop (.bin .vpsubq (v d) (v a) (v b))
def pan (d a b : Nat) : Instr := .eop (.bin .vpandq (v d) (v a) (v b))
def pxr (d : Nat) : Instr := .eop (.bin .vpxorq (v d) (v d) (v d))
def psl (d a n : Nat) : Instr := .eop (.shift .vpsllq (v d) (v a) (BitVec.ofNat 8 n))
def prm (d a i0 i1 i2 i3 : Nat) : Instr := .eop (.vpermq (v d) (v a) (BitVec.ofNat 8 (i0 + 4 * i1 + 16 * i2 + 64 * i3)))
/-- `d`, with the lanes of the mask in `m` from `a`. -/
def bl (d a m : Nat) : Instr := .eop (.vpternlogq (v d) (v a) (v m) 0xD8)
def mov (d a : Nat) : Instr := .eop (.vmovdqa64 (v d) (v a))
/-- The mask of the lanes `m` into `ymm r`. -/
def mk (r m : Nat) : Instr := .evLoad (v r) (at_ .r10 (128 + 8 * maskAt m))

/-- A block: what `f` is for each of the `n` limbs, after `pre`. -/
def limbs (n : Nat) (pre : List Instr) (f : Nat → List Instr) : List Instr := pre ++ (List.range n).flatMap f

/-- The instructions that the blocks are of: AVX512_IFMA's, or AVX2's, for which the second factors of products are in `n`
slots from `YS n` in the working space. -/
inductive Vec where
  | ifma
  | avx2

def YS (n : Nat) : Nat := if n = 9 then 5056 else 992

/-- `ymm r`, below 16. -/
def yr (r : Nat) : XReg := match vreg r with | .lo x => x | .hi _ => .xmm0

section
variable (a : Vec)

/-- Where a second factor's limb `i` is made, and the other registers of a block that makes one. -/
def Vec.yl (n i : Nat) : Nat := match a with | .ifma => n + i | .avx2 => n
def Vec.tl (n i : Nat) : Nat := match a with | .ifma => 2 * n + i | .avx2 => n + 1 + i

/-- Where products take a second factor's first limb: a register, or 32 and the slot's number from the start of the working space. -/
def Vec.yp (n : Nat) : Nat := match a with | .ifma => n | .avx2 => 32 + YS n / 32

def Vec.pbin (o : EBinOp) (p : VBinOp) (d x y : Nat) : Instr :=
  match a with | .ifma => .eop (.bin o (v d) (v x) (v y)) | .avx2 => .vop (.vbin p .l256 (yr d) (yr x) (yr y))
def Vec.pad (d x y : Nat) : Instr := a.pbin .vpaddq .vpaddq d x y
def Vec.psb (d x y : Nat) : Instr := a.pbin .vpsubq .vpsubq d x y
def Vec.pxr (d : Nat) : Instr := a.pbin .vpxorq .vpxor d d d
def Vec.psl (d x n : Nat) : Instr :=
  match a with
  | .ifma => Fe48.X86_64.psl d x n
  | .avx2 => .vop (.vshift .psllq .l256 (yr d) (yr x) (BitVec.ofNat 8 n))
def Vec.prm (d x i0 i1 i2 i3 : Nat) : Instr :=
  match a with
  | .ifma => Fe48.X86_64.prm d x i0 i1 i2 i3
  | .avx2 => .vop (.vpermq (yr d) (yr x) (BitVec.ofNat 8 (i0 + 4 * i1 + 16 * i2 + 64 * i3)))
def Vec.mov (d x : Nat) : Instr := match a with | .ifma => Fe48.X86_64.mov d x | .avx2 => .vop (.vmovdqa .l256 (yr d) (yr x))
def Vec.ldm (d : Nat) (m : MemOp) : Instr := match a with | .ifma => .evLoad (v d) m | .avx2 => .vmovdquLoad .l256 (yr d) m
def Vec.stm (m : MemOp) (r : Nat) : Instr := match a with | .ifma => .evStore m (v r) | .avx2 => .vmovdquStore .l256 m (yr r)
/-- A quadword in all lanes. -/
def Vec.bcm (d : Nat) (m : MemOp) : Instr := match a with | .ifma => .evBroadcastLoad (v d) m | .avx2 => .vpbroadcastqLoad (yr d) m
/-- Where four of the constants are that are above `2^61` and below `2^62`. -/
def Vec.kc : Nat := match a with | .ifma => 32 | .avx2 => 96
/-- A register for copies, which no factor of a product is in. -/
def Vec.cp : Nat := match a with | .ifma => 22 | .avx2 => 15

/-- The lanes of the mask in `ymm r`, which is one of `ms`, and those for `vpblendd`. -/
def lanes (ms : List (Nat × Nat)) (r : Nat) : Nat := ((ms.find? fun m => m.1 == r).map (·.2)).getD 0
def lanesD (ms : List (Nat × Nat)) (r : Nat) : BitVec 8 := BitVec.ofNat 8 (((List.range 4).map fun k => if (lanes ms r).testBit k then 3 * 4 ^ k else 0).sum)

/-- `d`, with the lanes of the mask in `m` from `x`; and those lanes of `x`, and zeros. -/
def Vec.bl (ms : List (Nat × Nat)) (d x m : Nat) : Instr :=
  match a with | .ifma => Fe48.X86_64.bl d x m | .avx2 => .vop (.vpblendd .l256 (yr d) (yr d) (yr x) (lanesD ms m))
def Vec.pan (ms : List (Nat × Nat)) (d x m : Nat) : Instr :=
  match a with | .ifma => Fe48.X86_64.pan d x m | .avx2 => .vop (.vpblendd .l256 (yr d) .xmm15 (yr x) (lanesD ms m))
/-- The masks of lanes into their registers, or zero for `pan`. -/
def Vec.pre (ms : List (Nat × Nat)) : List Instr :=
  match a with
  | .ifma => ms.map fun m => mk m.1 m.2
  | .avx2 => if ms.isEmpty then [] else [.vop (.vbin .vpxor .l256 .xmm15 .xmm15 .xmm15)]
/-- A second factor's limb `i` to where products take it. -/
def Vec.yst (n i : Nat) : List Instr := match a with | .ifma => [] | .avx2 => [.vmovdquStore .l256 (at_ .rdi (YS n + 32 * i)) (yr n)]

end

/-- A block: what `f` is for each of the `n` limbs, with the masks `ms` of lanes. -/
def Vec.limbs (a : Vec) (n : Nat) (ms : List (Nat × Nat)) (f : (Nat → Nat → Nat → Instr) → (Nat → Nat → Nat → Instr) → Nat → List Instr) : List Instr :=
  a.pre ms ++ (List.range n).flatMap (f (a.bl ms) (a.pan ms))
/-- A block that makes second factors. -/
def Vec.limbsY (a : Vec) (n : Nat) (ms : List (Nat × Nat)) (f : (Nat → Nat → Nat → Instr) → Nat → List Instr) : List Instr :=
  a.pre ms ++ (List.range n).flatMap fun i => f (a.bl ms) i ++ a.yst n i

section
variable (n base : Nat)

def sl (f i : Nat) : MemOp := at_ .rdi (base + (32 * n * f + 32 * i))
def lds (d f i : Nat) : Instr := .evLoad (v d) (sl n base f i)
def sts (f i r : Nat) : Instr := .evStore (sl n base f i) (v r)
def Vec.lds (a : Vec) (d f i : Nat) : Instr := a.ldm d (sl n base f i)
def Vec.sts (a : Vec) (f i r : Nat) : Instr := a.stm (sl n base f i) r

/-- Lane `k` of a slot's limb. -/
def lk (f i k : Nat) : MemOp := at_ .rdi (base + (32 * n * f + 32 * i) + 8 * k)

/-! A doubling's blocks are of AVX2's instructions, on registers below 16. -/

def ldq (d f i k : Nat) : Instr := .vmovqLoad (yr d) (lk n base f i k)
def ldx (d f i k : Nat) : Instr := .vmovdquLoad .l128 (yr d) (lk n base f i k)
def stx (f i r : Nat) : Instr := .vmovdquStore .l128 (lk n base f i 0) (yr r)
def bcq (d f i k : Nat) : Instr := .vpbroadcastqLoad (yr d) (lk n base f i k)
def padx (d a b : Nat) : Instr := .vop (.vbin .vpaddq .l128 (yr d) (yr a) (yr b))
def ld2 (d f i : Nat) : Instr := Vec.avx2.lds n base d f i
def st2 (f i r : Nat) : Instr := Vec.avx2.sts n base f i r
def pad2 (d a b : Nat) : Instr := Vec.avx2.pad d a b
def psb2 (d a b : Nat) : Instr := Vec.avx2.psb d a b
def psl2 (d a n : Nat) : Instr := Vec.avx2.psl d a n
def prm2 (d a i0 i1 i2 i3 : Nat) : Instr := Vec.avx2.prm d a i0 i1 i2 i3
def sllv (d a b : Nat) : Instr := .vop (.vvar .vpsllvq .l256 (yr d) (yr a) (yr b))
/-- `a`, the quadwords of each half in the other order. -/
def swp (d a : Nat) : Instr := .vop (.vpshufd .l256 (yr d) (yr a) 78)

/-- The accumulator into the registers, for a doubling. -/
def load : List Instr := limbs n [] fun i => [ld2 n base i SB i, ldq n base n SA i 0, prm2 i i 1 1 3 1, pad2 i i n]

/-- After a doubling's first squares. -/
def dbl1 : List Instr := limbs n [] fun i => let t := (n + ·)
  [.vop (.vshift .psrldq .l128 (yr (t 0)) (yr i) 8), ldx n base (t 1) SA i 2, psb2 i i (t 0), psb2 i i (t 1), st2 n base SA i i, stx n base SB i i]

/-- After its second. -/
def dbl2 : List Instr := limbs n [] fun i => let t := (n + ·)
  [prm2 (t 0) i 1 1 0 1, prm2 (t 1) i 3 3 3 3, psl2 i i 3, bcq n base (t 2) ST i 3, psb2 (t 1) (t 0) (t 1), st2 n base ST i i,
    bcq n base (t 3) SA i 2, psb2 (t 1) (t 1) (t 2), psb2 (t 3) (t 1) (t 3), padx (t 1) (t 1) (t 1), psl2 (t 3) (t 3) 2,
    ldx n base (t 2) SB i 2, pad2 (t 1) (t 1) (t 2), pad2 (t 3) (t 3) (t 1), .vop (.vpblendd .l256 (yr i) (yr (t 3)) (yr (t 0)) 48),
    st2 n base SA i i]

variable (a : Vec := .ifma)

/-- `[c, c, 1, 1]` into `ymm (n + 3)`, for a `c` by which a shift gives zero. -/
def cnts : List Instr :=
  [.vmovdquLoad .l256 (yr (n + 3)) (at_ .r10 a.kc), .vop (.vshift .psrlq .l256 (yr (n + 2)) (yr (n + 3)) 61),
    .vop (.vpblendd .l256 (yr (n + 3)) (yr (n + 3)) (yr (n + 2)) 0xF0)]

/-- After its third. The first two lanes of a shift are zero. -/
def dbl3 : List Instr := let t := (n + ·)
  limbs n (cnts n a) fun i =>
  [swp (t 0) i, ldx n base (t 1) ST i 2, st2 n base ST i i, psb2 i i (t 0), sllv (t 0) i (t 3), ldq n base (t 2) SB i 0, psb2 i i (t 1),
    stx n base SA i (t 2), pad2 i i (t 0), st2 n base SB i i, prm2 i i 1 1 3 1, pad2 i i (t 2)]

def Vec.bcs (a : Vec) (d f i k : Nat) : Instr := a.bcm d (lk n base f i k)

/-- The factors of an addition's first products. -/
def add1 : List Instr := a.limbsY n [] fun _ i => [a.bcs n base i SA i 2, a.lds n base (a.yl n i) SE i]

/-- Those of its second. -/
def add2 : List Instr := a.limbsY n [(30, 2), (29, 6)] fun bl i => let y := a.yl n i; let t := a.tl n
  [a.prm (t 0) i 0 0 0 0, a.bcs n base (t 1) SA i 3, a.pad (t 0) (t 0) (t 1), a.bcs n base (t 2) SA i 0, a.sts n base ST i (t 0),
    a.pad (t 0) (t 0) (t 0), a.mov y (t 0), bl (t 0) i 30, bl y (t 2) 29, a.mov i (t 0)]

/-- Those of its third. -/
def add3 : List Instr := a.limbsY n [(30, 2), (31, 1), (28, 8)] fun bl i => let y := a.yl n i; let t := a.tl n
  [a.pad (t 0) i i, a.bcs n base (t 1) SB i 1, a.psb (t 0) (t 0) (t 1), bl i (t 0) 30, a.lds n base (t 2) ST i, a.mov y i,
    a.lds n base (t 3) SA i, a.sts n base ST i i, bl i (t 2) 31, bl i (t 3) 28]

/-- Those of its fourth. -/
def add4 : List Instr := a.limbsY n [(30, 2), (31, 1), (28, 8), (27, 4)] fun bl i => let y := a.yl n i; let t := a.tl n
  [a.prm (t 0) i 0 0 0 0, a.prm (t 1) i 1 1 1 1, a.prm (t 2) i 3 3 3 3, a.psb (t 0) (t 0) (t 1), a.pad (t 1) (t 2) (t 2), a.pxr (t 3),
    bl (t 3) (t 2) 30, a.psb (t 0) (t 0) (t 1), a.lds n base (t 4) ST i, a.psb (t 0) (t 0) (t 3), a.mov y i, bl y (t 4) 30, bl y (t 0) 28,
    a.bcs n base (t 2) SB i 1, bl (t 0) i 27, bl (t 0) (t 2) 31, a.sts n base SA i (t 0), a.mov i (t 0)]

/-- After its fourth. The last two lanes are shifted as a doubling's are, and the first two not. -/
def add5 : List Instr := let t := (n + ·)
  limbs n (cnts n a ++ ([.vop (.vbin .vpxor .l256 (yr (t 2)) (yr (t 2)) (yr (t 2))),
    .vop (.vpblendd .l256 (yr (t 3)) (yr (t 2)) (yr (t 3)) 0xF0)] : List Instr)) fun i =>
  [swp (t 0) i, ldq n base (t 2) ST i 2, st2 n base ST i i, psb2 i i (t 0), sllv (t 0) i (t 3), stx n base SA i (t 2), pad2 i i (t 0),
    st2 n base SB i i, prm2 i i 1 1 3 1, pad2 i i (t 2)]

/-! The table of odd multiples of `P = (x, y)`, from `(x, y, 0, 1)` in slot `SE`: `2 P` and `P` with one `Z`, then
`2 P` added to the multiple before by co-Z additions. Between them the points are `(X₁, Y₁, Z)`, which is `2 P`, and
`(X₁ - u, Y₁ - v, Z)`, with the factors of the next addition's first products `[v², X₁ u², u u², Z u]` in registers,
`[v, X₁, u, Z]` in slot `SA` and `Y₁` in slot `SB`. -/

/-- After the square of `(x, y, 0, 1)`: the factors of `[x y², y⁴, M²]`, for `M = 3 (x² - 1)`. -/
def tdbl1 : List Instr := a.limbsY n [(29, 1), (30, 4)] fun bl i => let y := a.yl n i; let t := a.tl n
  [a.lds n base (t 0) SE i, a.prm (t 1) i 0 0 0 0, a.prm (t 2) (t 0) 3 3 3 3, a.psb (t 1) (t 1) (t 2), a.pad (t 2) (t 1) (t 1),
    a.pad (t 1) (t 1) (t 2), a.prm (t 3) i 1 1 1 1, a.mov y (t 3), bl y (t 1) 30, bl (t 3) (t 0) 29, bl (t 3) (t 1) 30,
    a.mov i (t 3), a.sts n base ST i (t 1)]

/-- Those of `[M u, u²]`: `2 P` has `X₁ = M² - 8 x y²`, and `P` has `4 x y²`. -/
def tdbl2 : List Instr := a.limbsY n [(29, 1), (30, 2), (31, 4)] fun bl i => let y := a.yl n i; let t := a.tl n
  [a.prm (t 0) i 0 0 0 0, a.psl (t 1) (t 0) 2, a.prm (t 2) i 2 2 2 2, a.psb (t 2) (t 2) (t 1), a.psb (t 2) (t 2) (t 1),
    a.psb (t 3) (t 2) (t 1), a.prm (t 4) i 1 1 1 1, a.mov y (t 3), a.lds n base (t 5) ST i, bl (t 3) (t 5) 29, a.mov i (t 3),
    a.psl (t 4) (t 4) 3, bl (t 4) (t 2) 30, bl (t 4) y 31, a.sts n base SA i (t 4)]

/-- The first addition's factors. -/
def tdbl3 : List Instr := a.limbsY n [(28, 8), (29, 1), (30, 2), (31, 6)] fun bl i => let y := a.yl n i; let t := a.tl n
  [a.lds n base (t 0) SA i, a.prm (t 1) i 0 0 0 0, a.prm (t 2) (t 0) 0 0 0 0, a.pad (t 3) (t 1) (t 2), a.pxr y,
    a.psb (t 3) y (t 3), a.psb y (t 3) (t 2), a.sts n base SB i (t 3), a.lds n base (t 4) SE i, a.prm (t 4) (t 4) 1 1 1 1,
    a.pad (t 4) (t 4) (t 4), a.prm (t 1) i 1 1 1 1, a.prm (t 2) (t 0) 2 2 2 2, bl (t 0) y 29, bl (t 0) (t 4) 28,
    a.sts n base SA i (t 0), a.mov i (t 0), bl y (t 1) 31, bl y (t 2) 28]

/-- After an addition's first products: the factors of `[Y₁ u³, v u', u'²]`. The sum's `X` and `u` are in slot `ST`. -/
def tadd1 : List Instr := a.limbsY n [(29, 1), (30, 4)] fun bl i => let y := a.yl n i; let t := a.tl n
  [a.prm (t 0) i 1 1 1 1, a.prm (t 1) i 2 2 2 2, a.prm (t 2) i 0 0 0 0, a.psb (t 2) (t 2) (t 0), a.psb (t 2) (t 2) (t 0),
    a.pad (t 2) (t 2) (t 1), a.psb y (t 0) (t 2), bl i y 30, a.lds n base (t 3) SA i, a.sts n base SA i i,
    a.prm i (t 3) 0 0 0 0, a.lds n base (t 4) SB i, bl i (t 4) 29, bl i y 30, bl y (t 1) 29, bl (t 3) (t 2) 29,
    a.sts n base ST i (t 3)]

/-- After its second: the next addition's factors, and the sum as `[X, Y, u, _]` in slot `ST`. -/
def tadd2 : List Instr := a.limbsY n [(28, 8), (29, 1), (30, 2)] fun bl i => let y := a.yl n i; let t := a.tl n
  [a.prm (t 0) i 0 0 0 0, a.prm (t 1) i 1 1 1 1, a.prm y i 2 2 2 2, a.psb (t 1) (t 1) (t 0), a.psb (t 2) (t 0) (t 1),
    a.lds n base (t 3) ST i, bl (t 3) (t 1) 30, a.sts n base ST i (t 3), a.lds n base i SA i, bl i (t 2) 29, a.sts n base SA i i,
    a.prm (t 3) i 2 2 2 2, bl y (t 2) 29, bl y (t 3) 28, a.sts n base SB i (t 0)]

/-- The last sum's `Z`. -/
def tz : List Instr := a.limbs n [] fun _ _ i => [a.lds n base i SA i, a.prm i i 3 3 3 3]

/-- The factors of `[w², Y w, u w]`, for a point `[X, Y, u, _]` in slot `ST` and the inverse `w` of its `Z` in lane 0 of `SE`. -/
def tback1 : List Instr := a.limbsY n [(29, 1)] fun bl i => let y := a.yl n i
  [a.lds n base i SE i, a.prm i i 0 0 0 0, a.lds n base y ST i, bl y i 29]

/-- Those of `[X w², Y w³]`. The inverse of the `Z` before is left in slot `SE`. -/
def tback2 : List Instr := a.limbsY n [(29, 1)] fun bl i => let y := a.yl n i; let t := a.tl n
  [a.prm (t 0) i 2 2 2 2, a.sts n base SE i (t 0), a.lds n base (t 1) ST i, a.prm y i 0 0 0 0, bl i (t 1) 29]

/-- After the square of the first entry `(x, y, 0, 1)`: the accumulator. -/
def set1 : List Instr := a.limbs n [(30, 2), (28, 8)] fun bl _ i => let t := a.tl n
  [a.lds n base (t 0) SE i, a.prm (t 1) (t 0) 0 0 0 0, a.pxr (t 2), a.psb (t 1) (t 2) (t 1), a.prm (t 3) (t 0) 3 3 3 3, a.prm i i 0 0 0 0,
    a.sts n base ST i i, a.psb i i (t 3), bl (t 3) (t 1) 28, a.sts n base SA i (t 3), a.pad (t 1) i i, a.pad (t 1) (t 1) i,
    a.psb (t 2) (t 2) (t 1), bl (t 2) (t 1) 28, a.prm (t 0) (t 0) 1 1 1 1, a.pad (t 0) (t 0) (t 0), bl (t 2) (t 0) 30,
    a.sts n base SB i (t 2)]

/-- `(2 X, 4 Y, Z, Z)`. -/
def out1 : List Instr := a.limbs n [(31, 1), (30, 2)] fun bl _ i => let t := a.tl n
  [a.bcs n base i SA i 0, a.bcs n base (t 0) SA i 3, a.pxr (t 1), a.psb (t 1) (t 1) (t 0), a.pad (t 1) (t 1) (t 1), a.bcs n base (t 2) SB i 1,
    a.pad (t 2) (t 2) (t 2), bl i (t 1) 31, bl i (t 2) 30]

end

/-- The magnitude of the digit in `r8`, of `w` bits, and `r9` all ones if it is below zero, else zero. -/
def signMag (w : Nat) : List Instr :=
  [.mov .rax (.reg .r8), .shift .shr .rax (w - 1), .alu32 .xor .r9 (.reg .r9), .alu .sub .r9 (.reg .rax),
    .alu .xor .r8 (.reg .r9), .alu .sub .r8 (.reg .r9), .alu .and .r8 (.imm (BitVec.ofNat 32 (2 ^ w - 1)))]

end VG.Impl.Fe48.X86_64
