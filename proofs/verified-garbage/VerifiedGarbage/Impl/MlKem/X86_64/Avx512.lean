module

public import VerifiedGarbage.Impl.MlKem.X86_64.Ntt

/-!
# ML-KEM on x86-64: the transforms and products of K-PKE with AVX-512

A polynomial is in eight registers, 32 signed words in each, in `(-b q, b q)`
for a `b` that grows with the layers. A word `x` times the zeta `ζ` is a
Montgomery product with `z = ζ · 2¹⁶ mod q` and `z' = z · q⁻¹ mod 2¹⁶` from the
table (`zTab`, whose address is in `r9`), in `(-q, q)` (`mt`).

* `len ≥ 32`: the words of each butterfly are at the same place of two
  registers, with one zeta in all of a register.
* `len < 32`: a layer permutes the doublewords of each two registers so that
  its butterflies are between doublewords at the same place of both. The same
  permutation (`rot`), five times, puts the 64 words back in order. `NTT⁻¹`
  permutes them the other way, with the two halves of every butterfly
  exchanged, so that it takes the rows of zetas of `NTT`, backwards.

The product of a pair of coefficients `f₀ + f₁ X` of a matrix's entry with
`g₀ + g₁ X` of `ĝ` is two `vpmaddwd` of `(f₀, f₁)`, with `(g₀, g₁ γ)` and
`(g₁, g₀)`, which `nttG` stores, times `2¹⁶`. The doublewords of a row are
summed before one reduction of each.
-/

@[expose] public section

namespace VG.Impl.MlKem.X86_64.Z

open VG VG.X86_64

/-! ## The table -/

/-- `2¹⁶ mod q`. -/
def R : Nat := 2285

/-- `γ` of the pair of coefficients `t`, times `2¹⁶`. -/
def gam (t : Nat) : Nat := if t % 2 = 0 then zmTab (64 + t / 2) else 3329 - zmTab (64 + t / 2)

/-- Constant `k`, times `2¹⁶`, modulo `q`: zeta `k` for `k < 128`, then 1,
`128⁻¹`, `128⁻¹` times zeta 1, `2¹⁶`, and `2¹⁶ γ` of each pair of coefficients. -/
def zc (k : Nat) : Nat :=
  if k < 128 then zmTab k else if k = 128 then R else if k = 129 then 3303 * R % 3329
  else if k = 130 then 3303 * zmTab 1 % 3329 else if k = 131 then R * R % 3329 else R * gam (k - 132) % 3329

/-- What a word of the table is. -/
inductive Cst
  /-- The word `v`. -/
  | w (v : Nat)
  /-- Constant `k`, times `2¹⁶`, and that times `q⁻¹ mod 2¹⁶`. -/
  | z (k : Nat)
  | zn (k : Nat)
  deriving DecidableEq, Inhabited

def Cst.val : Cst → Nat
  | .w v => v
  | .z k => zc k
  | .zn k => zc k * 62209 % 65536

/-- The place of the doubleword that a layer of `NTT` puts at place `p` of two registers. -/
def rot (p : Nat) : Nat := p / 2 + 16 * (p % 2)

/-- The place of the one that a layer of `NTT⁻¹` puts at `p`. -/
def unrot (p : Nat) : Nat := 2 * p % 32 + p / 16

/-- A row of the table. -/
def row32w (f : Nat → Cst) : List Cst := (List.range 32).map f

/-- The two rows of the indices of the permutation `f` of two registers' doublewords. -/
def ixrows (f : Nat → Nat) : List (List Cst) :=
  [row32w fun i => .w (if i % 2 = 0 then f (i / 2) else 0), row32w fun i => .w (if i % 2 = 0 then f (16 + i / 2) else 0)]

/-- The two rows of the constants `f`. -/
def zrows (f : Nat → Nat) : List (List Cst) := [row32w fun i => .z (f i), row32w fun i => .zn (f i)]

/-- The rows that find 32 values of `d` bits in 64 bytes, the first in word
`o`: the words with their first bits, the next ones, the places of the first
bits, and what moves the bits in the next ones up to them (`fld`). -/
def frows (d o : Nat) : List (List Cst) :=
  [row32w fun i => .w (o + d * i / 16), row32w fun i => .w ((o + d * i / 16 + 1) % 32), row32w fun i => .w (d * i % 16),
    row32w fun i => .w (if 16 < d * i % 16 + d then 2 ^ (16 - d * i % 16) else 0)]

/-- `Decompress_d` of the low `d` bits of each place. -/
def drow (d : Nat) : List Cst := row32w fun y => .w ((3329 * (y % 2 ^ d) + 2 ^ (d - 1)) / 2 ^ d)

/-- The rows that put values of `w` bits next to each other, of which word `p i` holds the `i`-th: how far down the first
one in each word is moved, what moves the next two up, and the places of the three (`pack`). -/
def prows (w : Nat) (p : Nat → Nat) : List (List Cst) :=
  let b := fun j => w * (16 * j / w + 1) - 16 * j
  [row32w fun j => .w (16 * j % w), row32w fun j => .w (if b j < 16 then 2 ^ b j else 0),
    row32w fun j => .w (if b j + w < 16 then 2 ^ (b j + w) else 0)] ++
  (List.range 3).map fun i => row32w fun j => .w (p (16 * j / w + i) % 32)

/-- The rows of `Compress_d`: `1664 · 2⁻ᵈ`, `2ᵈ` times `2¹⁶` and that times `q⁻¹`, and a mask. -/
def crows (d : Nat) : List (List Cst) :=
  let z := 2 ^ d * R % 3329
  [row32w fun _ => .w (1664 * 1665 ^ d % 3329), row32w fun _ => .w z, row32w fun _ => .w (z * 62209 % 65536),
    row32w fun _ => .w (2 ^ d - 1)]

/-- Where byte `i` of 12 comes from, the first three of each doubleword (`put12`). -/
def shuf12 (i : Nat) : Nat := if i < 12 then i / 3 * 4 + i % 3 else 128

/-- The rows of the table, 32 words each:
* 0: `q`;
* 1, 3, 5, 7: the permutations of `NTT`, and of `NTT⁻¹`: its first layer's,
  its last's, and its others';
* 9: 1; 11: `2¹⁶`; 13: `128⁻¹`, and 15: times zeta 1;
* 17 to 30: zetas 1 to 7;
* 31 to 62: the zetas of the layers with `len` of 16, 8, 4 and 2, for each two registers;
* 63 to 78: what each register of `ĝ` is multiplied by for `(g₀, g₁ γ)`;
* 79: 1664; 80: 2; 81: 1665; 82: ones; 83: `q⁻¹ mod 2¹⁶`; 84: `q` in doublewords;
* 85, 90, 95 and 100: values of 10, 11, 4 and 5 bits (`frows`), each with
  `2¹⁶⁻ᵈ` or `Decompress_d`; 105: of 12 bits, and 109: the first two of these
  rows for the last 48 of 64 bytes;
* 111: `2q`; 112: `2¹⁵`; 113: `2¹² - 1`; 114 and 115: what `Compress₁` compares
  with; 116 and 117: the places of the bits of `m`, and their masks;
* 118, 128, 138 and 148: `Compress_d` of 10, 11, 4 and 5 bits (`crows`), and what puts its values next to each
  other (`prows`); 158 and 159: 1 and `2ᵈ`, for pairs of those of 4 and of 5 bits;
* 160 and 161: the words of `m` with each bit, and what moves it to the top;
* 162: 1 and `2¹²`, for pairs of coefficients; 163 and 164: what puts these next to each other;
* 165 to 167: the word with each nibble, how far down it is moved, and the coefficient of `SamplePolyCBD₂` it gives. -/
def rows : List (List Cst) :=
  [row32w fun _ => .w 3329] ++ ixrows rot ++ ixrows (fun p => unrot (31 - p)) ++ ixrows (fun p => 31 - unrot p) ++
  ixrows unrot ++ zrows (fun _ => 128) ++ zrows (fun _ => 131) ++ zrows (fun _ => 129) ++ zrows (fun _ => 130) ++
  (List.range 7).flatMap (fun k => zrows fun _ => k + 1) ++
  (List.range 4).flatMap (fun l => (List.range 4).flatMap fun j =>
    zrows fun i => 8 * 2 ^ l + 2 * 2 ^ l * j + i / 2 % (2 * 2 ^ l)) ++
  (List.range 8).flatMap (fun b => zrows fun i => if i % 2 = 0 then 131 else 132 + 16 * b + i / 2) ++
  [row32w fun _ => .w 1664, row32w fun _ => .w 2, row32w fun _ => .w 1665,
    row32w fun _ => .w 1, row32w fun _ => .w 62209, row32w fun i => .w (if i % 2 = 0 then 3329 else 0)] ++
  frows 10 0 ++ [row32w fun _ => .w 64] ++ frows 11 0 ++ [row32w fun _ => .w 32] ++ frows 4 24 ++ [drow 4] ++
  frows 5 22 ++ [drow 5] ++ frows 12 0 ++ (frows 12 8).take 2 ++
  [row32w fun _ => .w 6658, row32w fun _ => .w 32768, row32w fun _ => .w 4095, row32w fun _ => .w 832, row32w fun _ => .w 2497,
    row32w fun e => .w (e / 2 + 16 * (e % 2)), row32w fun e => .w (2 ^ (e / 2))] ++
  crows 10 ++ prows 10 id ++ crows 11 ++ prows 11 id ++ crows 4 ++ prows 8 (2 * ·) ++ crows 5 ++ prows 10 (2 * ·) ++
  [row32w fun e => .w (if e % 2 = 0 then 1 else 16), row32w fun e => .w (if e % 2 = 0 then 1 else 32),
    row32w fun e => .w (e / 16), row32w fun e => .w (2 ^ (15 - e % 16)),
    row32w fun e => .w (if e % 2 = 0 then 1 else 4096), row32w fun e => .w (shuf12 (2 * (e % 8)) + 256 * shuf12 (2 * (e % 8) + 1)),
    row32w fun e => .w (if e < 24 then e / 6 * 8 + e % 6 else 31),
    row32w fun e => .w (e / 4), row32w fun e => .w (4 * (e % 4)),
    row32w fun e => .w ((e % 2 + e / 2 % 2 + 3329 - (e / 4 % 2 + e / 8 % 2)) % 3329)]

/-- The table. -/
def zTab : List (BitVec 64) := rows.flatMap fun r => (List.range 8).map fun j =>
  BitVec.ofNat 64 ((r.getD (4 * j) default).val + 2 ^ 16 * (r.getD (4 * j + 1) default).val +
    2 ^ 32 * (r.getD (4 * j + 2) default).val + 2 ^ 48 * (r.getD (4 * j + 3) default).val)

/-- The name of the table. -/
def zTbl : String := "VG_MLKEM_ZETAS_AVX512"

/-! ## Instructions -/

def zb (op : ZBinOp) (d a b : XReg) : Instr := .zop (.zbin op d a b)
def zmov (d a : XReg) : Instr := .zop (.vmovdqa64 d a)

/-- Row `k` of the table to `d`. -/
def zrow (d : XReg) (k : Nat) : Instr := .vmovdqu32Tbl d { base := .r9, disp := 64 * k } zTbl zTab

/-- `b ← b · ζ`, with `t` as a temporary. -/
def mt (b t z zn : XReg) : List Instr :=
  [zb .vpmullw t b zn, zb .vpmulhw b b z, zb .vpmulhw t t .xmm15, zb .vpsubw b b t]

/-- `x`, `y` ← the doublewords of the registers `x`, `y` that the indices in
`xmm13` and `xmm14` choose; the second is in `t`, and `y` is free. -/
def perm (x y t : XReg) : List Instr :=
  [zmov t x, .zop (.vpermt2d t .xmm14 y), .zop (.vpermt2d x .xmm13 y)]

/-- The registers of the eight of a polynomial, and one that is free. -/
abbrev Regs := List XReg

def Regs.at (m : Regs) (i : Nat) : XReg := m.getD i .xmm0

/-- Butterflies of `NTT` of registers `i` and `j`: the difference is in the free one. -/
def bf (m : Regs) (i j : Nat) : List Instr × Regs :=
  (mt (m.at j) (m.at 8) .xmm11 .xmm12 ++
    [zb .vpsubw (m.at 8) (m.at i) (m.at j), zb .vpaddw (m.at i) (m.at i) (m.at j)],
    (m.set j (m.at 8)).set 8 (m.at j))

/-- Those of `NTT⁻¹`: the sum is in `i`. -/
def gs (m : Regs) (i j : Nat) : List Instr × Regs :=
  ([zb .vpsubw (m.at 8) (m.at j) (m.at i), zb .vpaddw (m.at i) (m.at i) (m.at j)] ++
    mt (m.at 8) (m.at j) .xmm11 .xmm12, (m.set j (m.at 8)).set 8 (m.at j))

/-- Code that renames the registers, piece by piece. -/
def pieces (m : Regs) : List (Regs → List Instr × Regs) → List Instr × Regs
  | [] => ([], m)
  | f :: fs => ((f m).1 ++ (pieces (f m).2 fs).1, (pieces (f m).2 fs).2)

/-- Code that leaves them. -/
def keep (c : List Instr) (m : Regs) : List Instr × Regs := (c, m)

/-- The zetas of row `k`. -/
def zz (k : Nat) : Regs → List Instr × Regs := keep [zrow .xmm11 k, zrow .xmm12 (k + 1)]

/-- The indices of row `k`. -/
def ix (k : Nat) : Regs → List Instr × Regs := keep [zrow .xmm13 k, zrow .xmm14 (k + 1)]

/-! ## `NTT` -/

/-- Registers `2j` and `2j + 1` in the layer whose zetas are in row `k`. -/
def fwd (j k : Nat) (m : Regs) : List Instr × Regs :=
  let x := m.at (2 * j); let y := m.at (2 * j + 1); let t := m.at 8
  (perm x y t ++ [zrow .xmm11 k, zrow .xmm12 (k + 1)] ++ mt t y .xmm11 .xmm12 ++
    [zb .vpsubw y x t, zb .vpaddw x x t], m)

/-- Registers `2j` and `2j + 1` in order again. -/
def last (j : Nat) (m : Regs) : List Instr × Regs :=
  (perm (m.at (2 * j)) (m.at (2 * j + 1)) (m.at 8), (m.set (2 * j + 1) (m.at 8)).set 8 (m.at (2 * j + 1)))

/-- The eight registers, and the free one. -/
def regs0 : Regs := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm8]

/-- The seven layers. -/
def nttL : List (Regs → List Instr × Regs) :=
  [zz 17, (bf · 0 4), (bf · 1 5), (bf · 2 6), (bf · 3 7),
    zz 19, (bf · 0 2), (bf · 1 3), zz 21, (bf · 4 6), (bf · 5 7),
    zz 23, (bf · 0 1), zz 25, (bf · 2 3), zz 27, (bf · 4 5), zz 29, (bf · 6 7), ix 1] ++
  (List.range 4).flatMap (fun l => (List.range 4).map fun j => fwd j (31 + 8 * l + 2 * j)) ++
  (List.range 4).map last

/-- Register `b` of `ĝ`: `(g₀, g₁ γ)` and `(g₁, g₀)`, times `2¹⁶`, to `o` and
`o + 512`. -/
def outG (o : Reg) (b : Nat) (m : Regs) : List Instr × Regs :=
  let x := m.at b
  (keep ([zrow .xmm11 (63 + 2 * b), zrow .xmm12 (64 + 2 * b), zmov .xmm9 x] ++ mt .xmm9 .xmm10 .xmm11 .xmm12 ++
    mt x .xmm10 .xmm13 .xmm14 ++ [.zop (.vprold x x 16), .vmovdqu32Store (at_ o (64 * b)) .xmm9,
      .vmovdqu32Store (at_ o (512 + 64 * b)) x]) m)

/-- The eight registers from `[p]`. -/
def load8 (p : Reg) : List Instr := (List.range 8).map fun b => .vmovdqu32Load (regs0.at b) (at_ p (64 * b))

/-- The address of the table, and `q`. -/
def pro : List Instr := [.leaSym .r9 zTbl, zrow .xmm15 0]

/-- `NTT` of the polynomial of words at `p`, as the second factor of products
(1024 bytes), to `o`. -/
def nttG (p o : Reg) : List Instr :=
  load8 p ++ (pieces regs0 (nttL ++ [keep [zrow .xmm13 11, zrow .xmm14 12]] ++ (List.range 8).map (outG o))).1

/-! ## `NTT⁻¹` -/

/-- Registers `2j` and `2j + 1` in a layer whose zetas are in row `k`, with the sums reduced if `r`. -/
def inv (r : Bool) (j k : Nat) (m : Regs) : List Instr × Regs :=
  let x := m.at (2 * j); let y := m.at (2 * j + 1); let t := m.at 8
  (perm x y t ++ [zb .vpsubw y x t, zb .vpaddw t t x, zrow .xmm11 k, zrow .xmm12 (k + 1)] ++ mt y x .xmm11 .xmm12 ++
    (if r then [zrow .xmm11 9, zrow .xmm12 10] ++ mt t x .xmm11 .xmm12 else []),
    ((m.set (2 * j) y).set (2 * j + 1) t).set 8 x)

/-- Register `i` reduced. -/
def red (i : Nat) (m : Regs) : List Instr × Regs :=
  ([zrow .xmm11 9, zrow .xmm12 10] ++ mt (m.at i) (m.at 8) .xmm11 .xmm12, m)

/-- The last layer, of registers `i` and `i + 4`, with the scaling by `128⁻¹` (`z` and `zn` in `xmm11` and `xmm12`,
and times zeta 1 in `xmm13` and `xmm14`). -/
def fin (i : Nat) (m : Regs) : List Instr × Regs :=
  let a := m.at i; let b := m.at (i + 4); let t := m.at 8
  ([zb .vpsubw t b a, zb .vpaddw a a b] ++ mt a b .xmm11 .xmm12 ++ mt t b .xmm13 .xmm14,
    (m.set (i + 4) t).set 8 b)

/-- The seven layers. -/
def nttInvL : List (Regs → List Instr × Regs) :=
  [ix 3] ++ (List.range 4).map (fun j => inv false j (55 + 2 * (3 - j))) ++ [ix 7] ++
  (List.range 4).map (fun j => inv false j (47 + 2 * (3 - j))) ++
  (List.range 4).map (fun j => inv true j (39 + 2 * (3 - j))) ++
  (List.range 4).map (fun j => inv false j (31 + 2 * (3 - j))) ++ [ix 5] ++ (List.range 4).map last ++
  [zz 29, (gs · 0 1), zz 27, (gs · 2 3), zz 25, (gs · 4 5), zz 23, (gs · 6 7),
   zz 21, (gs · 0 2), (gs · 1 3), zz 19, (gs · 4 6), (gs · 5 7), red 0, zz 13, ix 15] ++
  (List.range 4).map fin

/-! ## Products -/

/-- `[b + rax + d]`. -/
def ax (b : Reg) (d : Nat) : MemOp := { base := b, index := some .rax, disp := d }

/-- A term of a row, the products of `xmm0` and the factor at `g` (`nttG`), added to the sums in
`xmm3` and `xmm4`, or stored there. -/
def term (g : Reg) (o : Nat) (first : Bool) : List Instr :=
  [.vmovdqu32Load .xmm1 (ax g o), .vmovdqu32Load .xmm2 (ax g (o + 512))] ++
    if first then [zb .vpmaddwd .xmm3 .xmm0 .xmm1, zb .vpmaddwd .xmm4 .xmm0 .xmm2]
    else [zb .vpmaddwd .xmm1 .xmm0 .xmm1, zb .vpmaddwd .xmm2 .xmm0 .xmm2, zb .vpaddd .xmm3 .xmm3 .xmm1,
      zb .vpaddd .xmm4 .xmm4 .xmm2]

/-- The sums reduced, to `[p + rax]`. -/
def sumOut (p : Reg) : List Instr :=
  [zb .vpmullw .xmm1 .xmm3 .xmm13, zb .vpmullw .xmm2 .xmm4 .xmm13, zb .vpmaddwd .xmm1 .xmm1 .xmm14,
    zb .vpmaddwd .xmm2 .xmm2 .xmm14, zb .vpsubd .xmm3 .xmm3 .xmm1, zb .vpsubd .xmm4 .xmm4 .xmm2,
    .zop (.vprold .xmm3 .xmm3 16), zb .vporq .xmm3 .xmm3 .xmm4, .vmovdqu32Store (ax p 0) .xmm3]

/-- The eight registers of a row. -/
def rowLoop (body : List Instr) : Prog isa :=
  .seq (.block [.mov32 .rax (.imm 0)]) (rcxLoop 8 (body ++ [.alu .add .rax (.imm 64)]))

/-- The sum of the products of the `k` polynomials of words from `rsi`, `sa` bytes apart, and the
factors from `r8`, to `[rdi]`. -/
def row (sa k : Nat) : Prog isa :=
  rowLoop ((List.range k).flatMap (fun j => .vmovdqu32Load .xmm0 (ax .rsi (sa * j)) :: term .r8 (1024 * j) (j == 0)) ++
    sumOut .rdi)

/-- A loop of `n` iterations, counted in `r10`. -/
def r10Loop (n : Nat) (c : Prog isa) : Prog isa :=
  .seq (.block [.mov32 .r10 (.imm (BitVec.ofNat 32 n))]) (.loop (.seq c (.block [.alu .sub .r10 (.imm 1)])) .ne)

/-- A polynomial of words at `[rcx]` to its factor at `[r11]`, and the next ones. -/
def nttGB : Prog isa := .block (nttG .rcx .r11 ++ [.alu .add .rcx (.imm 512), .alu .add .r11 (.imm 1024)])

end VG.Impl.MlKem.X86_64.Z
