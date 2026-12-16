module

public import VerifiedGarbage.Impl.AArch64Sh
public import VerifiedGarbage.Impl.Weierstrass.AArch64

/-!
# Short Weierstrass curves on AArch64: inversion by divsteps

`[acc] = [base]^(p - 2)` for a prime `p` (`InvCfg.inv`), as the inverse of
`[base]` (zero for zero) by Bernstein–Yang divsteps in batches of `N = 59`
(`Proof/Divstep/Tc.lean`'s `invRun`), then one Montgomery multiplication by
a constant. Nothing depends on the numbers but through masks.

* `f`, `g`: `n + 1` words each (two's complement), from `(p, x)`.
* `a`, `b`: `n + 1` words each (two's complement) in `(-p, 2p)`, from
  `(0, 1)`; `f ≡ x a K`, `g ≡ x b K` modulo `p` (`Proof/Divstep/TcS.lean`'s
  `invRunS`).
* a batch: `d` in `x1` and the low words of `f` and `g`, `N` packed
  divsteps in chunks (`pwords`, `Proof/Divstep/PackedDef.lean`'s `pstep`)
  give the matrix `(u, v, q, r)` (`x4`–`x7`); `(f, g) := (u f + v g, q f + r g) / 2^N`
  exactly, `(a, b) := (u a + v b, q a + r b) / 2^64` by one word of
  Montgomery reduction (`mredS`), which stays in `(-p, 2p)` as `|u| + |v| ≤ 2^N`.
* the end: `a` into `[0, p)` (`normC`), `f = ±1`, `res = ±a ≡ x⁻¹ 2^(-5 B)`,
  and `acc = res C / R` for `C = 2^(5 B) R³ mod p`.

The batches with `a`, `b` in `[0, p)` of `n` words (`batch`, reducing them
fully, `mredC`) remain for the P-256 inversions built on them.

The words of `f`, `g`, `a`, `b` and the temporaries are in the table area of
the powers' configuration (`tbl`, `9 n` words).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

/-! ## The word divstep

`d` in `x1`, the words of `f` and `g` in `x2`, `x3`, the matrix `u, v, q, r`
in `x4`–`x7`; `x11 = 1`, `x12 = 0`; through `x8`–`x10`. -/

/-! ## Packed divsteps

A batch's `59` divsteps run in chunks of `n ≤ 15` steps (`15, 15, 15, 14`),
each from the low words of `f` and `g` in `x2` and `x3`: with
`P = f mod 2^15 + 2^31` and `Q = g mod 2^15 + 2^47` (`pset`), the rows
`u P + v Q` and `q P + r Q` of the chunk's matrix, modulo `2^64`, in `x8`
and the `g` row's register (`x9` and `x10` in turn), are updated as
`(f, g)` would be, doubled rather than halved (`pstepCode`), as
`Proof/Divstep/PackedDef.lean`'s `pstep`. Their bits below 15 are `2^j f_j`
and `2^j g_j`'s, so step `j`'s parity is bit `j` of the `g` row, tested
with the mask `2^j` in `x12`, and their bits from 31 and 47 are `u` and `v`
(`q` and `r`) plus `2^14` once `2^30 + 2^45 + 2^61` is added (`pext`).
`~d` is in `x1`. Each chunk's matrix updates the low words (`plow`) and
multiplies the batch's so far in `x4`–`x7` (`pcomp`). -/

/-- A divstep of a chunk: `~d` in `x1`, the rows in `x8` and `g`, the mask
`2^j` of step `j`'s parity in `x12`; the next `g` row into `t`. The `ccmp`
leaves `mi` for an odd `g` and `d ≥ 0` (the sign bit of `~d` set), the swap:
`t` is `g`, `g + f`, or on a swap `g - f`, `f` becomes `g` on a swap and is
doubled, `~d` becomes `~(2 - d)` on a swap and `~(d + 2)` if not, and the
mask is doubled. -/
def pstepCode (g t : Reg) : List Instr :=
  [.add .x t g .x8, .sub .x .x11 g .x8, .tst .x g .x12, .cselc .x t t g .ne,
    .ccmp .x .x1 0 0 .ne, .cselc .x t .x11 t .mi, .add .x .x16 g g, .add .x .x8 .x8 .x8,
    .cselc .x .x8 .x16 .x8 .mi, .addImm .x .x13 .x1 4, .subImm .x .x1 .x1 2, .csneg .x .x1 .x1 .x13 .pl,
    .add .x .x12 .x12 .x12]

/-- The `g` row's register before step `j`: `x9` and `x10` in turn. -/
def gReg (j : Nat) : Reg := if j % 2 = 0 then .x9 else .x10

/-- Steps `0 … n - 1`. -/
def pstepsCode (n : Nat) : List Instr :=
  (List.range n).flatMap fun j => pstepCode (gReg j) (gReg (j + 1))

/-- The rows' start: `x8 = x2 mod 2^15 + 2^31`, `x9 = x3 mod 2^15 + 2^47`,
and the mask `x12 = 1`. -/
def pset : List Instr :=
  [.movz .x .x13 0x7fff 0, .logic .and .x .x8 .x2 .x13, .logic .and .x .x9 .x3 .x13,
    .movz .x .x16 0x8000 1, .add .x .x8 .x8 .x16, .movz .x .x16 0x8000 2, .add .x .x9 .x9 .x16,
    .movz .x .x12 1 0]

/-- `x13 = 2^30 + 2^45 + 2^61`, `x17 = 2^14`. -/
def pextK : List Instr :=
  [.movz .x .x13 0x4000 1, .movk .x .x13 0x2000 2, .movk .x .x13 0x2000 3, .movz .x .x17 0x4000 0]

/-- The matrix `u, v, q, r` into `x8`, `x11`, `g`, `g'`, from the rows in
`x8` and `g`: what makes their fields nonnegative in `x13` and `2^14` in
`x17` (`pextK`). -/
def pext (g g' : Reg) : List Instr :=
  pextK ++ [.add .x .x8 .x8 .x13, .add .x g g .x13,
    .lsr .x .x11 .x8 47, .sub .x .x11 .x11 .x17, .lsl .x .x8 .x8 17, .lsr .x .x8 .x8 48, .sub .x .x8 .x8 .x17,
    .lsr .x g' g 47, .sub .x g' g' .x17, .lsl .x g g 17, .lsr .x g g 48, .sub .x g g .x17]

/-- `x2 = (u x2 + v x3) >> n`, `x3 = (q x2 + r x3) >> n` (modulo `2^64`). -/
def plow (n : Nat) (g g' : Reg) : List Instr :=
  [.mul .x .x13 .x2 .x8, .madd .x .x13 .x3 .x11 .x13, .mul .x .x16 .x2 g, .madd .x .x16 .x3 g' .x16,
    .lsr .x .x2 .x13 n, .lsr .x .x3 .x16 n]

/-- The first chunk's matrix is the batch's so far. -/
def pfirst (g g' : Reg) : List Instr :=
  [.logic .orr .x .x4 .x8 .x8, .logic .orr .x .x5 .x11 .x11, .logic .orr .x .x6 g g,
    .logic .orr .x .x7 g' g']

/-- The batch's matrix times the chunk's: `(x4, x6) = (u x4 + v x6, q x4 + r x6)`
and `(x5, x7)` alike. -/
def pcomp (g g' : Reg) : List Instr :=
  [.mul .x .x13 .x8 .x4, .madd .x .x13 .x11 .x6 .x13, .mul .x .x16 g .x4, .madd .x .x6 g' .x6 .x16,
    .mul .x .x17 .x8 .x5, .madd .x .x17 .x11 .x7 .x17, .mul .x .x16 g .x5, .madd .x .x7 g' .x7 .x16,
    .logic .orr .x .x4 .x13 .x13, .logic .orr .x .x5 .x17 .x17]

/-- A chunk of `n` steps: the low words updated unless it is the last, and
the matrix the batch's if it is the first. -/
def pchunk (n : Nat) (first last : Bool) : List Instr :=
  pset ++ pstepsCode n ++ pext (gReg n) (gReg (n + 1)) ++
    (if last then [] else plow n (gReg n) (gReg (n + 1))) ++
    (if first then pfirst (gReg n) (gReg (n + 1)) else pcomp (gReg n) (gReg (n + 1)))

/-- `x1 = -1 - x1` (`~x1`), through `x13`. -/
def notD : List Instr := [.movz .x .x13 0 0, .sub .x .x1 .x13 .x1, .subImm .x .x1 .x1 1]

/-- A batch's `59` divsteps from `d` in `x1` and the low words of `f` and
`g` in `x2`, `x3`: `d` back in `x1` and the matrix in `x4`–`x7`. -/
def pwords : List Instr :=
  notD ++ pchunk 15 true false ++ pchunk 15 false false ++ pchunk 15 false false ++ pchunk 14 false true ++ notD

/-- `pwords`, called: every inversion by divsteps of `59` steps a batch shares it. `x30` is kept in
`v31` meanwhile. -/
def divsteps : Prog isa := linked .v31 (.call "vg_divsteps59" (.block pwords))

/-! ## Numbers of several words in memory

At byte offsets of `x0`, little-endian; through `x2`, `x3`, `x8`–`x10`, with
`x12 = 0`. -/

/-- `[dst] = 0` (`k` words). -/
def zerosW (dst k : Nat) : List Instr := (List.range k).map fun i => st .x12 (dst + 8 * i)

/-- Word `i` of `w [src]`: `x10` the high word carried. -/
def mulwStep (w : Reg) (dst src i : Nat) : List Instr :=
  if i = 0 then [ld .x2 src, .mul .x .x8 w .x2, .umulh .x10 w .x2, st .x8 dst]
  else [ld .x2 (src + 8 * i), .mul .x .x8 w .x2, .umulh .x9 w .x2, .adds .x .x8 .x8 .x10,
    .adc .x .x10 .x9 .x12, st .x8 (dst + 8 * i)]

/-- `[dst] = w [src] mod 2^(64 K)` (`[dst]` of `K` words, `[src]` of `1 ≤ k ≤ K`):
`x10` carries the high word. -/
def mulw (w : Reg) (dst src k K : Nat) : List Instr :=
  (List.range k).flatMap (mulwStep w dst src) ++
  (if k < K then st .x10 (dst + 8 * k) :: zerosW (dst + 8 * (k + 1)) (K - k - 1) else [])

/-- Word `i` of `[dst] += w [src]`: `x10` the high word carried. -/
def mulAddStep (w : Reg) (dst src i : Nat) : List Instr :=
  [ld .x2 (src + 8 * i), .mul .x .x8 w .x2, .umulh .x9 w .x2, .adds .x .x8 .x8 .x10,
    .adc .x .x9 .x9 .x12, ld .x3 (dst + 8 * i), .adds .x .x3 .x3 .x8, .adc .x .x10 .x9 .x12,
    st .x3 (dst + 8 * i)]

/-- Word `k + 1 + i` of the carry's propagation. -/
def carryStep (dst k i : Nat) : List Instr :=
  [ld .x3 (dst + 8 * (k + 1 + i)), .adcs .x .x3 .x3 .x12, st .x3 (dst + 8 * (k + 1 + i))]

/-- `[dst] += w [src] mod 2^(64 K)` (`[dst]` of `K` words, `[src]` of `k ≤ K`):
`x10` carries the high word. -/
def mulAdd (w : Reg) (dst src k K : Nat) : List Instr :=
  [.movz .x .x10 0 0] ++ (List.range k).flatMap (mulAddStep w dst src) ++
  (if k < K then
    [ld .x3 (dst + 8 * k), .adds .x .x3 .x3 .x10, st .x3 (dst + 8 * k)] ++
    (List.range (K - k - 1)).flatMap (carryStep dst k)
  else [])

/-- Word `i + 1` of `[dst] -= 2^64 ([src] & m)`. -/
def subShStep (m : Reg) (dst src i : Nat) : List Instr :=
  [ld .x3 (dst + 8 * (i + 1)), ld .x2 (src + 8 * i), .logic .and .x .x2 .x2 m,
    if i = 0 then .subs .x .x3 .x3 .x2 else .sbcs .x .x3 .x3 .x2, st .x3 (dst + 8 * (i + 1))]

/-- `[dst] -= 2^64 ([src] & m) mod 2^(64 K)` (`[dst]` of `K ≥ 2` words, words
`0 … K - 2` of `[src]`; the mask `m` all ones or zero). -/
def subSh (m : Reg) (dst src K : Nat) : List Instr :=
  (List.range (K - 1)).flatMap (subShStep m dst src)

/-- `d = -(src >> 63)`, the mask of `src`'s sign (`x12 = 0`). -/
def maskOf (d src : Reg) : List Instr := [.lsr .x d src 63, .sub .x d .x12 d]

/-- `x9 = -(x3 >> 63)`, the mask of `x3`'s sign. -/
def sgnMask : List Instr := [.lsr .x .x9 .x3 63, .sub .x .x9 .x12 .x9]

/-- Word `i` of `[src] / 2^59`, from words `i` and `i + 1`. -/
def shrStep (dst src i : Nat) : List Instr :=
  [ld .x2 (src + 8 * i), ld .x3 (src + 8 * (i + 1)), .extr .x .x8 .x3 .x2 59, st .x8 (dst + 8 * i)]

/-- `[dst] = [src] / 2^59` (arithmetic, `L` words each). -/
def shr59 (dst src L : Nat) : List Instr :=
  (List.range (L - 1)).flatMap (shrStep dst src) ++
  [ld .x3 (src + 8 * (L - 1))] ++ sgnMask ++
  [.extr .x .x8 .x9 .x3 59, st .x8 (dst + 8 * (L - 1))]

/-- `[t] = w [x] + w' [y]`, signed, modulo `2^(64 K)`: unsigned products, less
`2^64 [x]` for a negative `w` (mask `mw`) and `2^64 [y]` for a negative `w'`. -/
def lin (w w' mw mw' : Reg) (t x y k K : Nat) : List Instr :=
  mulw w t x k K ++ mulAdd w' t y k K ++ subSh mw t x K ++ subSh mw' t y K

/-- Word `i` of a copy. -/
def copyStep (dst src i : Nat) : List Instr := [ld .x2 (src + 8 * i), st .x2 (dst + 8 * i)]

/-- `[dst] = [src]` (`k` words) through `x2`. -/
def copyW (dst src k : Nat) : List Instr := (List.range k).flatMap (copyStep dst src)

/-- Word `i` of `p & m` (`m` a mask, or none), `0` for `i = n`, into `x2`. -/
def opnd (m : Option Reg) (mo n i : Nat) : List Instr :=
  if i < n then ld .x2 (mo + 8 * i) :: (match m with | some r => [.logic .and .x .x2 .x2 r] | none => [])
  else [.add .x .x2 .x12 .x12]

/-- Word `i` of `[d] ± (p & m)`. -/
def chainStep (sub : Bool) (m : Option Reg) (d mo n i : Nat) : List Instr :=
  [ld .x3 (d + 8 * i)] ++ opnd m mo n i ++
  [if sub then (if i = 0 then .subs .x .x3 .x3 .x2 else .sbcs .x .x3 .x3 .x2)
    else (if i = 0 then .adds .x .x3 .x3 .x2 else .adcs .x .x3 .x3 .x2), st .x3 (d + 8 * i)]

/-- `[d] = [d] ± (p & m) mod 2^(64 (n + 1))` (`n + 1` words; `p` the `n` words at `mo`). -/
def chain (sub : Bool) (m : Option Reg) (d mo n : Nat) : List Instr :=
  (List.range (n + 1)).flatMap (chainStep sub m d mo n)

/-- `m = -p⁻¹ mod 2^64` into `x17`: a constant, or the word the caller stored at `md`. -/
def minvCode (M : Mod) (md : Option Nat) : List Instr :=
  match md with
  | none => const64 .x17 M.minv
  | some d => [ld .x17 d]

/-- `k = t₀ m mod 2^64` into `x16`, and `[t]` sign-extended to `n + 2` words. -/
def mredHead (M : Mod) (t : Nat) (md : Option Nat := none) : List Instr :=
  [ld .x2 t] ++ minvCode M md ++ [.mul .x .x16 .x2 .x17, ld .x3 (t + 8 * M.n)] ++ sgnMask ++
  [st .x9 (t + 8 * (M.n + 1))]

/-- `[t + 8]` (`n + 1` words, signed, in `(-p, 2p)`) brought into `[0, p)`:
plus `p` if negative, less `p`, and plus `p` if that is negative. -/
def normC (M : Mod) (t : Nat) : List Instr :=
  ([ld .x3 (t + 8 * (M.n + 1))] ++ sgnMask) ++ chain false (some .x9) (t + 8) M.mo M.n ++
  chain true none (t + 8) M.mo M.n ++
  ([ld .x3 (t + 8 * (M.n + 1))] ++ sgnMask) ++ chain false (some .x9) (t + 8) M.mo M.n

/-- `[dst] = mred [t]` (`n` words; `[t]` of `n + 1` words, signed, with room
for one more): `[t] += k p` for `k = t₀ m mod 2^64` (`[t]` sign-extended to
`n + 2` words), then `r =` words `1 … n + 1` brought into `[0, p)` (`normC`). -/
def mredC (M : Mod) (dst t : Nat) : List Instr :=
  mredHead M t ++ mulAdd .x16 t M.mo M.n (M.n + 2) ++ normC M t ++ copyW dst (t + 8) M.n

/-- `[dst] = mredRaw [t]` (`n + 1` words, signed; `[t]` of `n + 1` words,
signed, with room for one more): `[t] += k p` for `k = t₀ m mod 2^64`, then
its words `1 … n + 1`. -/
def mredS (M : Mod) (dst t : Nat) (md : Option Nat := none) : List Instr :=
  mredHead M t md ++ mulAdd .x16 t M.mo M.n (M.n + 2) ++ copyW dst (t + 8) (M.n + 1)

/-! ## The linear combinations, called

`[T] = w [x] + w' [y]` for signed `w`, `w'` in `x4`, `x5`, word by word at any number of words: one
function for every inversion. Each word adds the two products of unsigned words, less `2^64` times
the words for a negative `w` or `w'`, and the signed carry in `x13`. -/

/-- The masks of `x4`'s and `x5`'s signs, and no carry. -/
def linHead : List Instr := maskOf .x10 .x4 ++ maskOf .x11 .x5 ++ [.movz .x .x13 0 0]

/-- The words' combination: `x14`, `x15` the words, the result's in `x16`, the carry in `x13`. -/
def linWord : List Instr :=
  [.mul .x .x16 .x4 .x14, .umulh .x17 .x4 .x14, .logic .and .x .x14 .x14 .x10, .sub .x .x17 .x17 .x14] ++
  [.mul .x .x14 .x5 .x15, .adds .x .x16 .x16 .x14, .umulh .x14 .x5 .x15, .logic .and .x .x15 .x15 .x11,
    .sub .x .x14 .x14 .x15, .adc .x .x17 .x17 .x14] ++
  [.lsr .x .x14 .x13 63, .sub .x .x17 .x17 .x14, .adds .x .x16 .x16 .x13, .adc .x .x13 .x17 .x12]

/-- A word: from `x2` and `x3` to `x8`, the pointers and the count in `x9` stepped. -/
def linStep : List Instr :=
  [.ldr .x .x14 .x2 0, .ldr .x .x15 .x3 0] ++ linWord ++
  [.str .x .x16 .x8 0, .addImm .x .x2 .x2 8, .addImm .x .x3 .x3 8, .addImm .x .x8 .x8 8, .subImm .x .x9 .x9 1]

/-- `x9` words at `x8` from those at `x2` and `x3` (`x12 = 0`). -/
def linFn : Prog isa := .seq (.block linHead) (.loop (.block linStep) (.nonzero .x .x9))

/-- `r = x0 + o`. -/
def ptrTo (r : Reg) (o : Nat) : List Instr :=
  if o < 4096 then [.addImm .x r .x0 o] else [.movz .x r (BitVec.ofNat 16 o) 0, .add .x r r .x0]

/-- The matrix's rows exchanged. -/
def swapRows : List Instr :=
  [.logic .orr .x .x16 .x4 .x4, .logic .orr .x .x17 .x5 .x5, .logic .orr .x .x4 .x6 .x6,
    .logic .orr .x .x5 .x7 .x7, .logic .orr .x .x6 .x16 .x16, .logic .orr .x .x7 .x17 .x17]

/-- The exchange for the second row. -/
def rowSel (sw : Bool) : List Instr := if sw then swapRows else []

/-- The arguments of `linFn`. -/
def linArgs (T x y K : Nat) : List Instr :=
  ptrTo .x2 x ++ ptrTo .x3 y ++ ptrTo .x8 T ++ [.movz .x .x9 (BitVec.ofNat 16 K) 0]

/-- `[T] = w [x] + w' [y]` (`K` words), by the matrix's first or second row. -/
def linP (sw : Bool) (T x y K : Nat) : Prog isa :=
  .seq (.block (rowSel sw)) (.seq (.block (linArgs T x y K))
    (.seq (linked .v31 (.call "vg_inv_lin" linFn)) (.block (rowSel sw))))

/-! ## The configuration -/

/-- Inversion's configuration: the field, the result and input slots, the
table area of `9 n` words, the number of batches, and the final constant; for
an inversion that several curves share (`seed`), where the caller has stored
the constants it needs: the seed `2^(5 B) R² mod m` (`n` words) and
`-m⁻¹ mod 2⁶⁴`, whose code names no constant of the modulus. -/
structure InvCfg where
  M : Mod
  acc : Nat
  base : Nat
  tbl : Nat
  B : Nat
  C : Nat
  Cn : Nat
  seed : Option (Nat × Nat) := none

namespace InvCfg

variable (P : InvCfg)

/-- Words of `f`, `g` (`n + 1`). -/
def L : Nat := P.M.n + 1

/-- The slots (byte offsets): `f`, `g`, `a`, `b`, the staging `f'`, `g'`, the
temporary `t` (`n + 2` words), and the constant `C`. -/
def sF : Nat := P.tbl
def sG : Nat := P.tbl + 8 * P.L
def sA : Nat := P.tbl + 16 * P.L
def sB : Nat := P.sA + 8 * P.M.n
def sNF : Nat := P.sB + 8 * P.M.n
def sNG : Nat := P.sNF + 8 * P.L
def sT : Nat := P.sNG + 8 * P.L
def sC : Nat := P.sNF

/-- `x11 = 1`, `x12 = 0`, `x1 = d = 1`, `x19 = B`; `f = p`, `g = x`, `a = 0`, `b = 1`. -/
def init : List Instr :=
  [.movz .x .x11 1 0, .movz .x .x12 0 0, .movz .x .x1 1 0,
    .movz .x .x19 (BitVec.ofNat 16 P.B) 0] ++
  copyW P.sF P.M.mo P.M.n ++ [st .x12 (P.sF + 8 * P.M.n)] ++
  copyW P.sG P.base P.M.n ++ [st .x12 (P.sG + 8 * P.M.n)] ++
  zerosW P.sA P.M.n ++ zerosW P.sB P.M.n ++ [st .x11 P.sB]

/-- A batch's start: the low words of `f`, `g` and the identity. -/
def batchStart : List Instr :=
  [decCounter, .movz .x .x11 1 0, .movz .x .x12 0 0, ld .x2 P.sF, ld .x3 P.sG,
    .movz .x .x4 1 0, .movz .x .x5 0 0, .movz .x .x6 0 0, .movz .x .x7 1 0]

/-- `(f, g) := (u f + v g, q f + r g) / 2^59`, staged in `[nf]`, `[ng]`, through `[t]`. -/
def fgUpdateAt (nf ng t : Nat) : List Instr :=
  maskOf .x16 .x4 ++ maskOf .x17 .x5 ++ lin .x4 .x5 .x16 .x17 t P.sF P.sG P.L P.L ++
    shr59 nf t P.L ++
  maskOf .x16 .x6 ++ maskOf .x17 .x7 ++ lin .x6 .x7 .x16 .x17 t P.sF P.sG P.L P.L ++
    shr59 ng t P.L ++
  copyW P.sF nf P.L ++ copyW P.sG ng P.L

/-- `(f, g) := (u f + v g, q f + r g) / 2^59`. -/
def fgUpdate : List Instr := P.fgUpdateAt P.sNF P.sNG P.sT

/-- `(a, b) := (u a + v b, q a + r b) / 2^64 mod p`; `a` staged in `f'`. -/
def abUpdate : List Instr :=
  maskOf .x16 .x4 ++ maskOf .x17 .x5 ++ lin .x4 .x5 .x16 .x17 P.sT P.sA P.sB P.M.n P.L ++
    mredC P.M P.sNF P.sT ++
  maskOf .x16 .x6 ++ maskOf .x17 .x7 ++ lin .x6 .x7 .x16 .x17 P.sT P.sA P.sB P.M.n P.L ++
    mredC P.M P.sB P.sT ++
  copyW P.sA P.sNF P.M.n

/-- A batch. -/
def batch : Prog isa :=
  .seq (.block P.batchStart) (.seq (.block pwords) (.block ((.movz .x .x12 0 0 :: P.fgUpdate) ++ P.abUpdate)))

/-- The end: `f = ±1`; `[c] = C` if `f > 0`, else `Cn = p - C`, and `acc = a [c] / R`. -/
def finishAt (c : Nat) : List Instr :=
  [.movz .x .x12 0 0, ld .x3 P.sF] ++ sgnMask ++
  ((List.range P.M.n).flatMap fun i =>
    const64 .x2 (BitVec.ofNat 64 (P.C >>> (64 * i))) ++ const64 .x3 (BitVec.ofNat 64 (P.Cn >>> (64 * i))) ++
    [.logic .eor .x .x3 .x3 .x2, .logic .and .x .x3 .x3 .x9, .logic .eor .x .x2 .x2 .x3, st .x2 (c + 8 * i)]) ++
  Mont.AArch64.mul P.M P.acc P.sA c

/-- The end, the constant in `[sC]`. -/
def finish : List Instr := P.finishAt P.sC

/-- The inversion modulo `m` (`n ≤ 8` words, or `m ≤ 2^521`): `10` batches for up to 256
bits, `13` for 320, `15` for 384, `20` for 512 and `21` for 521 (`Proof/Divstep/Iter.lean`'s
`divsteps_words`), and `C = 2^(5 B) R³ mod m`. -/
def ofMod (M : Mod) (acc base tbl m : Nat) : InvCfg :=
  let B := if M.n ≤ 4 then 10 else if M.n ≤ 5 then 13 else if M.n ≤ 6 then 15 else if M.n ≤ 8 then 20 else 21
  let C := 2 ^ (5 * B) * (2 ^ (64 * M.n)) ^ 3 % m
  { M, acc, base, tbl, B, C, Cn := m - C }

/-! ## Signed `a`, `b`

`inv` keeps `a`, `b` signed in `n + 1` words, in `(-p, 2p)` (`Proof/Divstep/TcS.lean`'s
`invRunS`): a batch reduces them by one word of Montgomery reduction (`mredS`),
which keeps them there as `|u| + |v| ≤ 2^59`, and only the end brings `a` into
`[0, p)` (`normC`). Its slots: `f`, `g`, `a`, `b`, `f'`, `g'` of `n + 1` words
each, then the temporary `t` (`n + 2`), `7 n + 8` words of the table's `9 n`;
the constant `C` in `f'`'s place. The batches of `batch` (`a`, `b` in `[0, p)`
of `n` words) remain for the P-256 inversions built on them. -/

def sBS : Nat := P.sA + 8 * P.L
def sNFS : Nat := P.sBS + 8 * P.L
def sNGS : Nat := P.sNFS + 8 * P.L
def sTS : Nat := P.sNGS + 8 * P.L

/-- Where `-m⁻¹ mod 2⁶⁴` is, for a seeded inversion. -/
def md : Option Nat := P.seed.map Prod.snd

/-- `a = 0`, and `b = 1`, or the seed (`n + 1` words each). -/
def initAB : List Instr :=
  zerosW P.sA P.L ++
  match P.seed with
  | none => zerosW P.sBS P.L ++ [st .x11 P.sBS]
  | some (sd, _) => copyW P.sBS sd P.M.n ++ [st .x12 (P.sBS + 8 * P.M.n)]

/-- `x11 = 1`, `x12 = 0`, `x1 = d = 1`, `x19 = B`; `f = p`, `g = x`, `a = 0`, and
`b = 1`, or the seed (`n + 1` words each). -/
def initS : List Instr :=
  [.movz .x .x11 1 0, .movz .x .x12 0 0, .movz .x .x1 1 0,
    .movz .x .x19 (BitVec.ofNat 16 P.B) 0] ++
  copyW P.sF P.M.mo P.M.n ++ [st .x12 (P.sF + 8 * P.M.n)] ++
  copyW P.sG P.base P.M.n ++ [st .x12 (P.sG + 8 * P.M.n)] ++
  P.initAB

/-- `(f, g) := (u f + v g, q f + r g) / 2^59`, staged in `[nf]`, `[ng]`, through `[t]`, the
combinations called. -/
def fgUpdateP (nf ng t : Nat) : Prog isa :=
  .seq (.seq (linP false t P.sF P.sG P.L) (.block (shr59 nf t P.L)))
    (.seq (.seq (linP true t P.sF P.sG P.L) (.block (shr59 ng t P.L)))
      (.block (copyW P.sF nf P.L ++ copyW P.sG ng P.L)))

/-- `(a, b) := (u a + v b, q a + r b) / 2^64`, congruent modulo `p`, in `(-p, 2p)`;
`a` staged in `f'`. -/
def abUpdateS : Prog isa :=
  .seq (.seq (linP false P.sTS P.sA P.sBS P.L) (.block (mredS P.M P.sNFS P.sTS P.md)))
    (.seq (.seq (linP true P.sTS P.sA P.sBS P.L) (.block (mredS P.M P.sBS P.sTS P.md)))
      (.block (copyW P.sA P.sNFS P.L)))

/-- A batch, `a`, `b` signed. -/
def batchS : Prog isa :=
  .seq (.block P.batchStart)
    (.seq divsteps (.seq (.block [.movz .x .x12 0 0]) (.seq (P.fgUpdateP P.sNFS P.sNGS P.sTS) P.abUpdateS)))

/-- A seeded inversion's end: `acc = a`, below `p`, or `-a mod p` if `f < 0`. -/
def finishSeed : List Instr :=
  zerosW P.sG P.M.n ++ (Mont.AArch64.sub P.M P.acc P.sG P.sA ++
    ([.movz .x .x12 0 0] ++ ([ld .x3 (P.sF + 8 * P.M.n)] ++ (maskOf .x3 .x3 ++ sel P.M.n P.acc P.sA P.acc))))

/-- The end: `a` into `[0, p)`, then `finish` with the constant in `f'`'s place.
A seeded inversion's `a` is already the result up to the sign of `f` (`f = p` for
`x = 0`, whose top word is zero): `acc = -a mod p`, then `a` selected instead if `f ≥ 0`. -/
def finishS : List Instr :=
  .movz .x .x12 0 0 :: normC P.M (P.sA - 8) ++
  match P.seed with
  | none => P.finishAt P.sNFS
  | some _ => P.finishSeed

/-- The seed of a shared inversion modulo `m`: `2^(5 B) R² mod m`, the factor
`b` starts at so that `a` ends as the result (`finish`'s `C / R`). -/
def seedOf (m : Nat) : Nat := 2 ^ (5 * P.B) * (2 ^ (64 * P.M.n)) ^ 2 % m

/-- `ofMod`, for an inversion that several curves share: the constants it
reads at `sd` (the seed, `n` words) and `md` (`-m⁻¹ mod 2⁶⁴`). -/
def ofModS (M : Mod) (acc base tbl m sd md : Nat) : InvCfg :=
  { ofMod M acc base tbl m with seed := some (sd, md) }

/-- `[acc] = [base]^(p - 2)`. -/
def inv : Prog isa :=
  .seq (.block P.initS) (.seq (.loop P.batchS (.nonzero .x .x19)) (.block P.finishS))

end InvCfg

end VG.Impl.Weierstrass.AArch64
