module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384

/-!
# P-384 on x86-64 with AVX2: products of four field elements

As `P384.lean`, with the limbs in `ymm` registers or slots, but `vpmuludq`
multiplies numbers of 32 bits: a product first splits its operands' limbs into
halves of 24 bits (the limbs' carries, and then the halves' bits, are in them
too), and adds the halves' products in 31 columns, of which it makes 16 columns
of 48 bits. These are reduced modulo `p` as `red` does.

Between the products `x` is in `ymm0`–`ymm7` and `y` in eight of 42 slots of 32
bytes, which are wherever the working space has room and have the temporaries.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.Avx2

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

/-- `ymm n`. -/
def yr (n : Nat) : XReg := match vreg n with | .lo x => x | .hi _ => .xmm0

def bin (op : VBinOp) (d a b : Nat) : Instr := .vop (.vbin op .l256 (yr d) (yr a) (yr b))
def add (d a b : Nat) : Instr := bin .vpaddq d a b
def sub (d a b : Nat) : Instr := bin .vpsubq d a b
def and (d a b : Nat) : Instr := bin .vpand d a b
def shl (d a n : Nat) : Instr := .vop (.vshift .psllq .l256 (yr d) (yr a) (BitVec.ofNat 8 n))
def shr (d a n : Nat) : Instr := .vop (.vshift .psrlq .l256 (yr d) (yr a) (BitVec.ofNat 8 n))
def mv (d a : Nat) : Instr := .vop (.vmovdqa .l256 (yr d) (yr a))
def ld (d : Nat) (m : MemOp) : Instr := .vmovdquLoad .l256 (yr d) m
def st (m : MemOp) (r : Nat) : Instr := .vmovdquStore .l256 m (yr r)
def addM (d a : Nat) (m : MemOp) : Instr := .vbinLoad .vpaddq .l256 (yr d) (yr a) m
def mulM (d a : Nat) (m : MemOp) : Instr := .vbinLoad .vpmuludq .l256 (yr d) (yr a) m

/-- The constants, 32 bytes each, at `r10`: masks, `bias`, and what makes a number positive before it is shifted right
and is taken off after it (`2^62` and `2^46`). -/
def pool : List K4 :=
  [M48, K4.all (2 ^ 24 - 1), K4.all (bias 0), K4.all (bias 1), K4.all (bias 2), K4.all (2 ^ 62), K4.all (2 ^ 46)]

def kM48 : MemOp := at_ .r10 0
def kM24 : MemOp := at_ .r10 32
def kBias (i : Nat) : MemOp := at_ .r10 (if i = 0 then 64 else if i = 2 then 128 else 96)
def k62 : MemOp := at_ .r10 160
def k46 : MemOp := at_ .r10 192

/-- The parts of the working space with the slots: where each starts, and its length. -/
def zones : List (Nat × Nat) := [(640, 96), (832, 704), (1792, 96), (1952, 32), (2048, 64), (3264, 32), (3968, 64), (7936, 256)]

/-- Where the slots are. -/
def slots : List Nat := zones.flatMap fun z => (List.range (z.2 / 32)).map fun i => z.1 + 32 * i

def sl (j : Nat) : MemOp := at_ .rdi (slots.getD j 0)
/-- Half `j` of `y`, or twice that of `x`, for a square. -/
def yh (j : Nat) : MemOp := sl j
/-- Half `8 + j` of `x`. -/
def xh (j : Nat) : MemOp := sl (16 + j)
/-- The first sums of column `k`, from 8 to 22. -/
def part (k : Nat) : MemOp := sl (16 + k)

/-- `x`'s halves: the first eight into `ymm0`–`ymm7`, and `half` of each. -/
def splitX (half : Nat → Nat → List Instr) : List Instr :=
  (List.range 8).map (fun i => addM i i (kBias i)) ++
  [shr 8 7 48, shl 9 8 32, add 0 0 8, sub 0 0 9, add 2 2 8, add 2 2 9] ++
  (List.range 8).flatMap fun j =>
    let i := 7 - j
    let a := if i < 4 then 2 * i else 10
    let b := if i < 4 then 2 * i + 1 else 11
    [shr 12 i 24, and 13 i 15, and b 12 15] ++ (if i = 0 then [mv a 13] else [shr 14 (i - 1) 48, add a 13 14]) ++
      half (2 * i) a ++ half (2 * i + 1) b

/-- `y`'s halves in their slots, from its limbs in the last eight. -/
def splitY : List Instr :=
  [ld 8 (yh 15), addM 8 8 (kBias 7), st (yh 15) 8, shr 8 8 48, shl 9 8 32] ++
  (List.range 8).flatMap fun i =>
    let v := 10 + i % 2
    ld v (yh (8 + i)) :: (if i = 7 then [] else [addM v v (kBias i)]) ++ (if i = 0 then [sub v v 9, add v v 8] else if i = 2 then [add v v 9, add v v 8] else []) ++
      [and 12 v 15, shr 13 v 24, and 13 13 15] ++ (if i = 0 then [] else [add 12 12 (10 + (i + 1) % 2)]) ++
      [st (yh (2 * i)) 12, st (yh (2 * i + 1)) 13] ++ (if i = 7 then [] else [shr v v 48])

/-- Where column `i` of 48 bits is while the products are added: a register, or a slot that is not needed anymore. -/
def colR (i : Nat) : Option Nat := if 1 ≤ i ∧ i < 4 then some (11 + i) else none
def colM (i : Nat) : MemOp := if i = 0 then sl 39 else if i < 4 then xh (i + 4) else if i < 11 then part (2 * i + 1) else xh (i - 11)

/-- Column `k` of the halves' products, in `ymm8`, into the 48-bit columns. -/
def emit (k : Nat) : List Instr :=
  if k % 2 = 0 then (if k = 0 then [mv 10 8] else [add 10 8 11])
  else [and 9 8 15, shr 11 8 24, shl 9 9 24] ++ (match colR (k / 2) with
    | some r => [add r 10 9]
    | none => [add 10 10 9, st (colM (k / 2)) 10])

/-- The sum in `ymm8` of the products of registers and slots (or a register with itself). -/
def col (l : List (Nat × Option MemOp)) : List Instr :=
  l.zipIdx.flatMap fun (p, n) =>
    let d := if n = 0 then 8 else 9
    (match p.2 with | some m => mulM d p.1 m | none => bin .vpmuludq d p.1 p.1) :: (if n = 0 then [] else [add 8 8 9])

/-- The 16 columns: `f t k` are the products of column `k` with halves `8 t`, …, `8 t + 7` of `x`. -/
def tiles (f : Nat → Nat → List (Nat × Option MemOp)) : List Instr :=
  (List.range 23).flatMap (fun k => col (f 0 k) ++ if k < 8 then emit k else [st (part k) 8]) ++
  (List.range 8).map (fun i => ld i (xh i)) ++
  (List.range 23).flatMap fun j =>
    let k := 8 + j
    (if (f 1 k).isEmpty then [ld 8 (part k)] else col (f 1 k) ++ if k < 23 then [addM 8 8 (part k)] else []) ++
      if k < 30 then emit k else [add 10 8 11, st (colM 15) 10]

/-- The columns modulo `p`, in `ymm0`–`ymm7`. -/
def reduce : List Instr :=
  [1, 2, 3].map (fun i => st (colM i) (11 + i)) ++ [ld 15 kM48] ++
  (List.range 8).flatMap (fun i =>
    let h := if i % 2 = 0 then 8 else 12
    let hp := if i % 2 = 0 then 12 else 8
    let u := 10 + i % 2
    [ld h (colM (8 + i)), shl 9 h 32, and 9 9 15] ++ (if i = 0 then [] else [shr hp hp 16, add 9 9 hp]) ++
      [add 13 h 9, sub 9 h 9, addM i 9 (colM i)] ++ (if i < 2 then [] else [add i i u]) ++ [mv u 13]) ++
  [shr 12 12 16, sub 10 10 12,
    addM 13 10 k62, shl 9 13 32, and 9 9 15, add 0 0 10, sub 0 0 9, add 2 2 10, add 2 2 9, shr 13 13 16, ld 8 k46, sub 13 13 8,
    shl 9 11 32, and 9 9 15, add 9 9 13, add 1 1 11, sub 1 1 9, add 3 3 11, add 3 3 9,
    shr 13 11 16, shl 9 12 32, and 9 9 15, add 9 9 13, add 2 2 12, sub 2 2 9, add 4 4 12, add 4 4 9,
    shr 13 12 16, sub 3 3 13, add 5 5 13]

/-- `ymm0`–`ymm7`, carried, as `P384.car` does. -/
def car : List Instr :=
  (List.range 8).map (fun i => addM i i (kBias i)) ++ [shr 8 7 48, shl 9 8 32, add 0 0 8, sub 0 0 9, add 2 2 8, add 2 2 9, ld 15 kM48] ++
  ((List.range 7).flatMap fun j => [and (7 - j) (7 - j) 15, shr 10 (6 - j) 48, add (7 - j) (7 - j) 10]) ++ [and 0 0 15]

/-- The halves of `ymm0`–`ymm7` and of `y`. -/
def mulSplit : List Instr :=
  ld 15 kM24 :: splitX (fun h r => if 8 ≤ h then [st (xh (h - 8)) r] else []) ++ splitY
/-- Their product. -/
def mulTiles : List Instr :=
  tiles (fun t k => (List.range 8).filterMap fun i => let a := 8 * t + i; if a ≤ k ∧ k < a + 16 then some (i, some (yh (k - a))) else none) ++ reduce

/-- The halves of `ymm0`–`ymm7`. -/
def sqrSplit : List Instr :=
  ld 15 kM24 :: splitX fun h r => (if 8 ≤ h then [st (xh (h - 8)) r] else []) ++ if h = 0 then [] else [shl 9 r 1, st (yh h) 9]
/-- Their square. -/
def sqrTiles : List Instr :=
  tiles (fun t k => (List.range 8).filterMap fun i => let a := 8 * t + i
    if 2 * a = k then some (i, none) else if 2 * a < k ∧ k < a + 16 then some (i, some (yh (k - a))) else none) ++ reduce

end VG.Impl.Fe48.X86_64.P384.Avx2
