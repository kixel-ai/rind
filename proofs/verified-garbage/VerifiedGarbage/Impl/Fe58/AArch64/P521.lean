module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# P-521's field on AArch64 in nine limbs of 58 bits

An element is nine words, the limbs of a number of `522` bits or a little more, modulo `2^522 - 2`, which is twice the prime:
limbs below `2^59` (`slot`s), and below `2^61` as operands of a product. Sums and differences are so made without carries, and
a product is 45 multiplications: each pair `i < j` of limbs gives `(a_i + a_j) (b_i + b_j)`, from which the products `a_i b_i`
are subtracted once for all pairs of a column.

The code works in an area that `x0` points to: first what products need (`SCR`, `VAD`), and then slots.
-/

@[expose] public section

namespace VG.Impl.Fe58.AArch64

open VG VG.AArch64

/-! ## Registers -/

/-- The operands. -/
def A (i : Nat) : Reg := [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9].getD i .x1
def B (i : Nat) : Reg := [.x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21].getD i .x10
/-- A column's sum. -/
abbrev AL : Reg := .x22
abbrev AH : Reg := .x23
/-- What goes to the next column. -/
abbrev PE : Reg := .x25
abbrev HP : Reg := .x26
abbrev T0 : Reg := .x16
abbrev T1 : Reg := .x17
abbrev T2 : Reg := .x24
/-- Where the result goes. -/
abbrev OP : Reg := .x27
/-- `2^58 - 1`. -/
abbrev MK : Reg := .x28

/-! ## The area -/

/-- The products `a_i b_i`, and after them what is subtracted from each column. -/
def SCR : Nat := 0
def SUB : Nat := 144
/-- A number that is added to a product. -/
def VAD : Nat := 864

/-! ## Products -/

/-- `AH:AL += x y`. -/
def mac (x y : Reg) : List Instr := [.mul .x T2 x y, .umulh T1 x y, .adds .x AL AL T2, .adc .x AH AH T1]

/-- `AH:AL += (a_i + a_j) (b_i + b_j)`. -/
def mac2 (p : Nat × Nat) : List Instr :=
  [.add .x T0 (A p.1) (A p.2), .add .x T1 (B p.1) (B p.2)] ++ mac T0 T1

/-- `AH:AL *= 2`. -/
def dbl : List Instr := [.extr .x AH AH AL 63, .lsl .x AL AL 1]

/-- The pairs `i < j` with `i + j = k`. -/
def pairs (k : Nat) : List (Nat × Nat) := ((List.range 9).map fun i => (i, k - i)).filter fun p => p.1 < p.2 && p.2 < 9 && p.1 + p.2 == k

/-- The product `a_i b_i` that column `k` has. -/
def mid (k : Nat) : Nat := if k % 2 = 0 then k / 2 else (k + 9) / 2

/-- The products `a_i b_i`, and their sum in `HP:PE`. -/
def prods : List Instr :=
  [.mul .x PE (A 0) (B 0), .umulh HP (A 0) (B 0), .stp PE HP .x0 SCR] ++
  (List.range 8).flatMap fun i => [.mul .x T0 (A (i + 1)) (B (i + 1)), .umulh T1 (A (i + 1)) (B (i + 1)), .stp T0 T1 .x0 (SCR + 16 * (i + 1)),
    .adds .x PE PE T0, .adc .x HP HP T1]

/-- What is subtracted from each column: twice the sum, without the products of the columns up to it. -/
def subs : List Instr :=
  [.adds .x PE PE PE, .adc .x HP HP HP] ++
  (List.range 9).flatMap fun k => [.ldp T0 T1 .x0 (SCR + 16 * k), .subs .x PE PE T0, .sbc .x HP HP T1, .stp PE HP .x0 (SUB + 16 * k)]

/-- Column `k` of the product. -/
def colM (k : Nat) : List Instr :=
  [.ldp AL AH .x0 (SCR + 16 * mid k)] ++ (if k % 2 = 0 then [] else dbl) ++ (pairs (k + 9)).flatMap mac2 ++ dbl ++ (pairs k).flatMap mac2 ++
  [.ldp T0 T1 .x0 (SUB + 16 * k), .subs .x AL AL T0, .sbc .x AH AH T1]

/-- The operands of the square's products: `2 a_i` is in `B i`. -/
def colS (k : Nat) : List (Reg × Reg) :=
  (pairs k).map (fun p => (B p.1, A p.2)) ++ (pairs (k + 9)).map (fun p => (B p.1, B p.2)) ++
  [if k % 2 = 0 then (A (k / 2), A (k / 2)) else (B ((k + 9) / 2), A ((k + 9) / 2))]

/-- Column `k`'s sum, with what came from the column before and, for `ad`, a word of `VAD`, into limb `k` of the result, at
`[P, #o]`. -/
def carry (ad : Bool) (k : Nat) (P : Reg := OP) (o : Nat := 0) : List Instr :=
  (if ad then [.ldr .x T0 .x0 (VAD + 8 * k), .movz .x T1 0 0, .adds .x AL AL T0, .adc .x AH AH T1] else []) ++
  (if k = 0 then [] else [.adds .x AL AL PE, .adc .x AH AH HP]) ++
  [.logic .and .x T0 AL MK, .extr .x PE AH AL 58, .str .x T0 P (o + 8 * k), .lsr .x HP AH 58]

/-- Twice what the last column leaves, into limbs 0 and 1. -/
def wrap (P : Reg := OP) (o : Nat := 0) : List Instr :=
  [.ldp T0 T1 P o, .extr .x HP HP PE 57, .lsl .x PE PE 1, .logic .and .x PE PE MK, .add .x T0 T0 PE, .add .x T1 T1 HP, .stp T0 T1 P o]

/-- The product of `A` and `B`, and for `ad` the number at `VAD`, to `[P, #o]`: where `OP` is, by default. -/
def mulC (ad : Bool) (P : Reg := OP) (o : Nat := 0) : List Instr :=
  prods ++ subs ++ ((List.range 9).flatMap fun k => colM k ++ carry ad k P o) ++ wrap P o

/-- The square of `A`. -/
def sqrC (ad : Bool) (P : Reg := OP) (o : Nat := 0) : List Instr :=
  (List.range 9).map (fun i => .add .x (B i) (A i) (A i)) ++
  ((List.range 9).flatMap fun k => (match colS k with
    | [] => []
    | p :: ps => ([.mul .x AL p.1 p.2, .umulh AH p.1 p.2] : List Instr) ++ ps.flatMap fun p => mac p.1 p.2) ++ carry ad k P o) ++ wrap P o

/-! ## Steps

The area's slot `n` is its nine words from `72 n`. Products use slots 0 to 3 and 12. -/

/-- An operand: a multiple of a slot, or two slots' sum or difference. -/
inductive Fo where
  | sc (c n : Nat)
  | sum (n k : Nat)
  | diff (n k : Nat)
  deriving DecidableEq, Repr

/-- What is added to a product: nothing, or minus a multiple of a slot, or of two. -/
inductive Ad where
  | no
  | one (c n : Nat)
  | two (c n d k : Nat)
  deriving DecidableEq, Repr

/-- `o = e f + ad`, or `o = e^2 + ad`. -/
structure Step where
  o : Nat
  e : Fo
  f : Option Fo
  ad : Ad := .no
  deriving DecidableEq, Repr

/-- Nine words at `[p, #o]` in the registers `X`. -/
def ld9 (X : Nat → Reg) (p : Reg) (o : Nat) : List Instr :=
  (List.range 4).map (fun i => .ldp (X (2 * i)) (X (2 * i + 1)) p (o + 8 * (2 * i))) ++ [.ldr .x (X 8) p (o + 8 * 8)]

/-- The registers `A` to `[p, #o]`. -/
def st9 (p : Reg) (o : Nat) : List Instr :=
  (List.range 4).map (fun i => .stp (A (2 * i)) (A (2 * i + 1)) p (o + 8 * (2 * i))) ++ [.str .x (A 8) p (o + 8 * 8)]

/-- Slot `n` in the registers `X`. -/
def lod (X : Nat → Reg) (n : Nat) : List Instr := .addImm .x OP .x0 (72 * n) :: ld9 X OP 0

/-- The registers `A` to slot `n`. -/
def sto (n : Nat) : List Instr := .addImm .x OP .x0 (72 * n) :: st9 OP 0

/-- Slot `n` to slot `o`. -/
def cp (n o : Nat) : List Instr := lod A n ++ sto o

/-- Slot `n` to slot `c` from where `T1` is. -/
def toT (n c : Nat) : List Instr := lod A n ++ st9 T1 (72 * c)

/-- Slot `c` from where `T1` is to slot `n`. -/
def ofT (c n : Nat) : List Instr := ld9 A T1 (72 * c) ++ sto n

/-- A register times `c`, from 1 to 4. -/
def times (c : Nat) (r : Reg) : List Instr :=
  match c with
  | 2 => [.lsl .x r r 1]
  | 3 => [.lsl .x T0 r 1, .add .x r r T0]
  | 4 => [.lsl .x r r 2]
  | _ => []

/-- Limbs of `c` times `2^522 - 2`, for `c = 4` and `h = 12`, and `c = 8` and `h = 13`: limb 0 in `AL`, the others in `AH`. -/
def bias (c h : Nat) : List Instr :=
  [.movn .x AL (BitVec.ofNat 16 (2 * c - 1)) 0, .movk .x AL (BitVec.ofNat 16 (2 ^ h - 1)) 3,
    .movn .x AH (BitVec.ofNat 16 (c - 1)) 0, .movk .x AH (BitVec.ofNat 16 (2 ^ h - 1)) 3]

/-- The bias of limb `i`. -/
def biasR (i : Nat) : Reg := if i = 0 then AL else AH

/-- An operand in the registers `X`. -/
def form (X : Nat → Reg) : Fo → List Instr
  | .sc c n => lod X n ++ (List.range 9).flatMap fun i => times c (X i)
  | .sum n k => lod X n ++ (List.range 9).flatMap fun i => [.ldr .x T0 .x0 (72 * k + 8 * i), .add .x (X i) (X i) T0]
  | .diff n k => lod X n ++ bias 4 12 ++ (List.range 9).flatMap fun i => [.ldr .x T0 .x0 (72 * k + 8 * i), .add .x (X i) (X i) (biasR i), .sub .x (X i) (X i) T0]

/-- What is added, into slot 12. -/
def addend : Ad → List Instr
  | .no => []
  | .one c n => form A (.sc c n) ++ bias 8 13 ++ (List.range 9).flatMap fun i => [.sub .x T0 (biasR i) (A i), .str .x T0 .x0 (VAD + 8 * i)]
  | .two c n d k => form A (.sc c n) ++ form B (.sc d k) ++ bias 8 13 ++
      (List.range 9).flatMap fun i => [.sub .x T0 (biasR i) (A i), .sub .x T0 T0 (B i), .str .x T0 .x0 (VAD + 8 * i)]

/-- The functions: a product or a square, with a number added or without. -/
def fn (sq ad : Bool) : Prog isa :=
  .call (match sq, ad with
    | false, false => "vg_p521_mul58"
    | false, true => "vg_p521_mul58_add"
    | true, false => "vg_p521_sqr58"
    | true, true => "vg_p521_sqr58_add") (.block (if sq then sqrC ad else mulC ad))

def step (s : Step) : Prog isa :=
  .seq (.block (addend s.ad ++ (match s.f with | some f => form B f | none => []) ++ form A s.e ++ ([.addImm .x OP .x0 (72 * s.o)] : List Instr)))
    (fn s.f.isNone (s.ad != .no))

/-- Steps, one after the other. -/
def steps : List Step → Prog isa
  | [] => .block []
  | [s] => step s
  | s :: ss => .seq (step s) (steps ss)

/-! ## Points

The accumulator `(X, Y, Z)`, in Jacobian coordinates, is in slots 4 to 6, and slots 7 to 11 are temporaries. -/

/-- The accumulator doubled. -/
def dblS : List Step := [
  ⟨7, .sc 1 6, none, .no⟩,                       -- d = Z²
  ⟨8, .sc 1 5, none, .no⟩,                       -- g = Y²
  ⟨6, .sum 5 6, none, .two 1 8 1 7⟩,             -- Z = (Y + Z)² - g - d
  ⟨9, .diff 4 7, some (.sum 4 7), .no⟩,          -- a = (X - d) (X + d)
  ⟨10, .sc 1 4, some (.sc 4 8), .no⟩,            -- b = 4 X g
  ⟨11, .sc 2 8, none, .no⟩,                      -- s = 4 g²
  ⟨4, .sc 3 9, none, .one 2 10⟩,                 -- X = 9 a² - 2 b
  ⟨5, .sc 3 9, some (.diff 10 4), .one 2 11⟩]    -- Y = 3 a (b - X) - 2 s

/-- The affine point in slots `x` and `y` added to the accumulator, which is neither it nor its negative. -/
def maddS (x y : Nat) : List Step := [
  ⟨7, .sc 1 6, none, .no⟩,                       -- a = Z²
  ⟨8, .sc 1 6, some (.sc 1 7), .no⟩,             -- b = Z³
  ⟨7, .sc 1 x, some (.sc 1 7), .no⟩,             -- a = x Z²
  ⟨8, .sc 1 y, some (.sc 1 8), .no⟩,             -- b = y Z³
  ⟨6, .sc 1 6, some (.diff 7 4), .no⟩,           -- Z = Z h for h = a - X
  ⟨9, .diff 7 4, none, .no⟩,                     -- c = h²
  ⟨7, .diff 7 4, some (.sc 1 9), .no⟩,           -- a = h³
  ⟨9, .sc 1 4, some (.sc 1 9), .no⟩,             -- c = X h²
  ⟨4, .diff 8 5, none, .two 1 7 2 9⟩,            -- X = r² - a - 2 c for r = b - Y
  ⟨7, .sc 1 5, some (.sc 1 7), .no⟩,             -- a = Y h³
  ⟨5, .diff 8 5, some (.diff 9 4), .one 1 7⟩]    -- Y = r (c - X) - a

/-- After the doubling of an affine `(X, Y)`: that point with the doubled one's `Z`, in slots 10 and 11, and `Z (U - X)`, where
`(U, V)` is the doubled one. -/
def dblu : List Step := [
  ⟨11, .sc 2 8, some (.sc 4 8), .no⟩,            -- Y = 8 g²
  ⟨6, .sc 1 6, some (.diff 4 10), .no⟩]          -- Z = Z (U - X)

/-- The doubled point `(U, V)` and a sum `(X, Y)`, in slots 4, 5, 10 and 11, to their sum, and the doubled point with its `Z`, but
its `V` in slot 8. -/
def zadduS : List Step := [
  ⟨7, .diff 4 10, none, .no⟩,                    -- c = (U - X)²
  ⟨4, .sc 1 4, some (.sc 1 7), .no⟩,             -- U = U c
  ⟨7, .sc 1 10, some (.sc 1 7), .no⟩,            -- w = X c
  ⟨10, .diff 5 11, none, .two 1 4 1 7⟩,          -- X = (V - Y)² - U - w
  ⟨8, .sc 1 5, some (.diff 4 7), .no⟩,           -- v = V (U - w)
  ⟨11, .diff 5 11, some (.diff 4 10), .one 1 8⟩, -- Y = (V - Y) (U - X) - v
  ⟨6, .sc 1 6, some (.diff 4 10), .no⟩]          -- Z = Z (U - X)

/-- A sum `(X, Y)` in affine coordinates, from the inverse of `Z (U - X)` in slot 6, where that of `Z` is left. -/
def affS : List Step := [
  ⟨6, .sc 1 6, some (.diff 4 10), .no⟩,
  ⟨7, .sc 1 6, none, .no⟩,
  ⟨10, .sc 1 10, some (.sc 1 7), .no⟩,
  ⟨7, .sc 1 6, some (.sc 1 7), .no⟩,
  ⟨11, .sc 1 11, some (.sc 1 7), .no⟩]

/-! ## Between words and limbs

Montgomery's form is a number times `2^576`, which is `2^55`: its bits rotated by 55 places. -/

/-- The mask in `MK`. -/
def mask : List Instr := [.movn .x MK 0 0, .lsr .x MK MK 6]

/-- The registers `A`, nine words of a number below the prime in Montgomery's form, as its limbs. -/
def limbsA : List Instr :=
  [.lsl .x T0 (A 0) 9, .lsr .x T0 T0 7] ++
  (List.range 8).flatMap (fun i => [.extr .x (A i) (A (i + 1)) (A i) (55 - 6 * i), .logic .and .x (A i) (A i) MK]) ++
  [.lsr .x (A 8) (A 8) 7, .add .x (A 8) (A 8) T0]

/-- Slot `n`'s number as limbs in slot `o`. -/
def limbs (n o : Nat) : List Instr := lod A n ++ limbsA ++ sto o

/-- A word of the sum: limb `i` shifted left or right, or limb 8's lowest two bits. -/
inductive Sh where
  | l (i k : Nat)
  | r (i k : Nat)
  | low

def Sh.op : Sh → List Instr
  | .l i k => [.lsl .x T0 (A i) k]
  | .r i k => [.lsr .x T0 (A i) k]
  | .low => [.lsl .x T0 (A 8) 62, .lsr .x T0 T0 55]

/-- The even limbs, but for what is above `2^521`, and then the odd ones, with that. -/
def packs : List Sh := [.l 0 55, .r 0 9, .l 2 43, .r 2 21, .l 4 31, .r 4 33, .l 6 19, .r 6 45, .low,
  .r 8 2, .l 1 49, .r 1 15, .l 3 37, .r 3 27, .l 5 25, .r 5 39, .l 7 13, .r 7 51]

/-- Slot `n`'s element as two numbers below the prime, in slots `o` and `o + 1`, whose sum it is in Montgomery's form. -/
def words (n o : Nat) : List Instr :=
  lod A n ++ [.addImm .x OP .x0 (72 * o)] ++ (List.range 18).flatMap fun i => (packs.getD i .low).op ++ ([.str .x T0 OP (8 * i)] : List Instr)

/-! ## The table

Entry `i` is `(2 i + 1) P`, in slots `26 + 3 i` on: `x`, `y`, and until it is affine the doubled point's `U` with its `Z`. -/

/-- Steps as a function. -/
def stepsFn (name : String) (ss : List Step) : Prog isa := .call name <| .seq (.block [.vop (.ins .d2 .v31 0 .x30)]) <| .seq (steps ss) (.block [.umov .x .x30 .v31 0])

/-- The accumulator doubled. -/
def dbl1 : Prog isa := stepsFn "vg_p521_dbl58" dblS

/-- A loop's count, in lane 0 of `v30`. -/
def cnt (n : Nat) : List Instr := [.movz .x T0 (BitVec.ofNat 16 n) 0, .vop (.ins .d2 .v30 0 T0)]

/-- The count `L` of a table's sums, which its caller leaves in lane 0 of `v26` for the functions of the table: so that one
function serves tables of every size. -/
def setL (L : Nat) : List Instr := [.movz .x T0 (BitVec.ofNat 16 L) 0, .vop (.ins .d2 .v26 0 T0)]

/-- `L - 1`, for the `L` in lane 0 of `v26`, as a loop's count, in lane 0 of `v30`. -/
def cntL : List Instr := [.umov .x T0 .v26 0, .subImm .x T0 T0 1, .vop (.ins .d2 .v30 0 T0)]

/-- `T1` at the third slot of the entry that the count gives: entry `L - T0`, for the `L` in lane 0 of `v26`, or entry `T0`. -/
def tptr (up : Bool) : List Instr :=
  [.umov .x T0 .v30 0] ++ (if up then [.umov .x T1 .v26 0, .sub .x T0 T1 T0] else []) ++
  [.movz .x T1 216 0, .mul .x T0 T0 T1, .addImm .x T1 .x0 1872, .add .x T1 T1 T0]

/-- The count less one. -/
def next : List Instr := [.umov .x T0 .v30 0, .subImm .x T0 T0 1, .vop (.ins .d2 .v30 0 T0)]

/-- Slot `n` is `1`. -/
def one (n : Nat) : List Instr :=
  [.movz .x T0 0 0, .movz .x T1 1 0, .str .x T1 .x0 (72 * n)] ++ (List.range 8).map fun i => .str .x T0 .x0 (72 * n + 8 * (i + 1))

/-- The sums `3 P`, …, `(2 L - 1) P`, from `P` in slots 16 and 17, for the `L` in lane 0 of `v26`. The last one's `Z (U - X)`
is left in slots 16 and 17. -/
def tfwd : Prog isa :=
  .seq (.block (mask ++ limbs 16 4 ++ limbs 17 5 ++ cp 4 26 ++ cp 5 27 ++ one 6)) <| .seq dbl1 <| .seq (steps dblu) <|
  .seq (.block cntL) <|
  .seq (.loop (.seq (steps zadduS) (.block (tptr true ++ cp 8 5 ++ toT 10 0 ++ toT 11 1 ++ toT 4 2 ++ next)))
    (.nonzero .x T0)) (.block (words 6 16))

/-- The sums in affine coordinates, from the inverse in slot 16, for the `L` in lane 0 of `v26`. -/
def tback : Prog isa :=
  .seq (.block (mask ++ limbs 16 6 ++ cntL)) <|
  .loop (.seq (.block (tptr false ++ ofT 0 10 ++ ofT 1 11 ++ ofT 2 4)) <| .seq (steps affS)
    (.block (tptr false ++ toT 10 0 ++ toT 11 1 ++ next))) (.nonzero .x T0)

/-- `tfwd` as a function, which both variants of a function call: `x30` in lane 0 of `v24`, which it does not write. -/
def tfwdF : Prog isa :=
  .call "vg_p521_tfwd58" <| .seq (.block [.vop (.ins .d2 .v24 0 .x30)]) <| .seq tfwd (.block [.umov .x .x30 .v24 0])

/-- `tback` as a function, which both variants of a function call: `x30` in lane 0 of `v24`, which it does not write. -/
def tbackF : Prog isa :=
  .call "vg_p521_tback58" <| .seq (.block [.vop (.ins .d2 .v24 0 .x30)]) <| .seq tback (.block [.umov .x .x30 .v24 0])

/-- `tfwdF` for a table of `L` sums. -/
def tfwdL (L : Nat := 8) : Prog isa := .seq (.block (setL L)) tfwdF

/-- `tbackF` for a table of `L` sums. -/
def tbackL (L : Nat := 8) : Prog isa := .seq (.block (setL L)) tbackF

/-! ## The loop -/

/-- The registers `A` as a number, times `2^t`. -/
def shl (t : Nat) : List Instr := (List.range 8).map (fun i => .extr .x (A (8 - i)) (A (8 - i)) (A (7 - i)) (64 - t)) ++ [.lsl .x (A 0) (A 0) t]

/-- The scalar in slot `k`, or for an even one the order, in slot `n`, less it, times `2^t`, into slot `o`: for 55, the digits but the highest from the top. -/
def digits (k n : Nat) (t : Nat := 55) (o : Nat := 15) : List Instr :=
  lod A k ++ lod B n ++ (List.range 9).map (fun i => if i = 0 then .subs .x (B i) (B i) (A i) else .sbcs .x (B i) (B i) (A i)) ++
  [.movz .x T1 1 0, .logic .and .x T0 (A 0) T1, .subs .x T0 T0 T1] ++ (List.range 9).map (fun i => .csel .x (A i) (A i) (B i)) ++
  shl t ++ sto o

/-- The registers that a selection sums in. -/
def Q (i : Nat) : VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16].getD i .v0

/-- The next digit, `2 e - 31`: the entry's number in `v24`, and `e / 2` in `B 0`, at least 8 for a positive digit. -/
def digit : List Instr :=
  lod A 15 ++ [.lsr .x (B 0) (A 8) 59] ++ shl 5 ++ sto 15 ++
  [.lsr .x T1 (B 0) 4, .subImm .x T1 T1 1, .logic .eor .x T1 (B 0) T1, .movz .x T0 15 0, .logic .and .x T1 T1 T0, .vop (.dup .d2 .v24 T1),
    .lsr .x (B 0) (B 0) 1]

/-- The entry into slots 13 and 14. -/
def select : List Instr :=
  [.addImm .x T0 .x0 1872, .movz .x T1 1 0, .vop (.dup .d2 .v20 T1), .vop (.movi0 .v19)] ++ (List.range 9).map (fun i => .vop (.movi0 (Q i))) ++
  ((List.range 16).flatMap fun _ => ([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
    ((List.range 9).flatMap fun i => [.ldrq .v17 T0 (16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]) ++ ([.addImm .x T0 T0 216] : List Instr)) ++
  [.addImm .x T0 .x0 936] ++ (List.range 9).map fun i => .strq (Q i) T0 (16 * i)

/-- The entry's `y` negated if the digit is negative. -/
def neg : List Instr := lod A 14 ++ bias 4 12 ++ [.movz .x T1 8 0, .subs .x T0 (B 0) T1] ++ (List.range 9).flatMap (fun i => [.sub .x T0 (biasR i) (A i), .csel .x (A i) (A i) T0]) ++ sto 14

/-- The affine point in slots 13 and 14 added to the accumulator, in line. -/
def madd1 : Prog isa := steps (maddS 13 14)

/-- The next digit's entry, in slots 13 and 14: a function, which both variants of ECDH call. -/
def pick : Prog isa :=
  .call "vg_p521_ecdh_digit58"
    (.block ([.umov .x .x14 .v30 0, .umov .x .x15 .v30 1] ++ digit ++ select ++ neg ++ ([.vop (.ins .d2 .v30 0 .x14), .vop (.ins .d2 .v30 1 .x15)] : List Instr)))

/-- 32 times the accumulator, by the doubling `D`, and the next digit's multiple of `P`, by the mixed addition `A`. -/
def body (D : Prog isa := dbl1) (A : Prog isa := madd1) : Prog isa :=
  .seq pick <|
  .seq D <| .seq D <| .seq D <| .seq D <| .seq D <| .seq A (.block next)

/-- `k P` for the scalar in slot 18 and the order in slot 19, or its negative: its `X` as the sum of slots 16 and 17, and of slots 18 and 19 its `Z²`. -/
def mult (D : Prog isa := dbl1) (A : Prog isa := madd1) : Prog isa :=
  .seq (.block (digits 18 19 ++ cp 26 4 ++ cp 27 5 ++ one 6 ++ cnt 104)) <| .seq (.loop (body D A) (.nonzero .x T0)) <|
  .seq (steps [⟨7, .sc 1 6, none, .no⟩]) (.block (words 4 16 ++ words 7 18))

end VG.Impl.Fe58.AArch64

/-! ## The area in the working space of ECDH and ECDSA: its second half -/

namespace VG.Impl.Fe58.AArch64.Area

open VG VG.AArch64

/-- Slot `n` of the area. -/
def at_ (n : Nat) : Nat := 4096 + 72 * n

/-- `x0` at the area, and the registers it writes that its callers need in its words from `w`, or in `v30`, where the output's
address stays public. -/
def enter (w : Nat := 495) : List Instr :=
  [.addImm .x .x0 .x0 2048, .addImm .x .x0 .x0 2048, .str .x .x26 .x0 (8 * w), .str .x .x27 .x0 (8 * w + 8), .str .x .x28 .x0 (8 * w + 16),
    .vop (.ins .d2 .v30 1 .x20)]
def leave (w : Nat := 495) : List Instr :=
  [.umov .x .x20 .v30 1, .ldr .x .x26 .x0 (8 * w), .ldr .x .x27 .x0 (8 * w + 8), .ldr .x .x28 .x0 (8 * w + 16), .subImm .x .x0 .x0 2048,
    .subImm .x .x0 .x0 2048]

/-- `q` on the area. -/
def near (q : Prog isa) (w : Nat := 495) : Prog isa := .seq (.block (enter w)) (.seq q (.block (leave w)))

end VG.Impl.Fe58.AArch64.Area
