module

public import VerifiedGarbage.Impl.Mont.AArch64.P256Square
public import VerifiedGarbage.Impl.Mont.AArch64.RegMod
public import VerifiedGarbage.Impl.Weierstrass.AArch64.Mont
public import VerifiedGarbage.Impl.Weierstrass.AArch64.P521
public import VerifiedGarbage.Impl.Weierstrass.Rcb0

/-!
# Short Weierstrass curves on AArch64: points and scalar multiplication

Code for any curve `y² = x³ + ax + b` over a prime field of `n` 64-bit
words, with the Montgomery arithmetic of `Impl/Mont/AArch64.lean`. Field
elements are in Montgomery form (`x R mod p`, `R = 2^(64 n)`) in slots of
the working space, whose base is in `x0`; a point is three slots, projective
coordinates `(X : Y : Z)`.

* `fprog`: field operations on slots (`FOp`, `Impl/Weierstrass/Slots.lean`),
  such as the complete addition `rcb`, one after the other.
* `ladder`: `[k]G` by double-and-add from the top bit, 256 times (or as many
  bits as the table has): `D = R + R`, `S = D + G` and `R = D` or `S` by a
  mask of the bit, so every iteration does the same.
* powers are by chains of the exponent (`AArch64/Chain.lean`).
* `bits`: the bits of a little-endian number in a slot, one byte each.

The loops count down in `x19`. The only branches are on it, and every
address is `x0` plus a constant, or plus the counter: nothing but `x0` may
affect timing.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

/-- The code of a field operation. -/
def opCode (M : Mod) : FOp → List Instr
  | .mul o a b => if a == b && P256Square.supported M then
      P256Square.square M o a else Mont.AArch64.mul M o a b
  | .add o a b => if P521.supported M then Mont.AArch64.P521.add o a b else Mont.AArch64.add M o a b
  | .sub o a b => if P521.supported M then Mont.AArch64.P521.sub o a b else Mont.AArch64.sub M o a b

/-! ## The shared product of a Brainpool field

The Brainpool curves' field programs (`fprogB` with `share`) call one
product for each field, through three pointers, which their caller
computes: a call is then three additions, a `bl` and a `ret` beside the
product. The program keeps the link and the pointers' registers in lanes,
once for all of its calls. -/

/-- A modulus whose programs share a product: its words, `-m⁻¹ mod 2⁶⁴`, where it is
and the product's name. -/
structure ProdField where
  n : Nat
  minv : Nat
  mo : Nat
  name : String

/-- The moduli whose programs share a product. -/
def prodFields : List ProdField :=
  [⟨4, 16306726568708391169, 64, "vg_brainpoolp224r1_prod"⟩, ⟨4, 14314504021056784825, 64, "vg_brainpoolp256r1_prod"⟩,
   ⟨5, 4404128606415658601, 64, "vg_brainpoolp320r1_prod"⟩, ⟨6, 11128018014536910885, 64, "vg_brainpoolp384r1_prod"⟩,
   ⟨8, 9483228555485245381, 64, "vg_brainpoolp512r1_prod"⟩, ⟨5, 7873107118627373583, 104, "vg_brainpoolp320r1_prod_n"⟩]

/-- The modulus of the product (no product reads the temporary area). -/
def prodMod (P : ProdField) (tmp : Nat) : Mod :=
  { n := P.n, mo := P.mo, tmp := tmp, minv := BitVec.ofNat 64 P.minv, tight := true }

/-- Whether the modulus is the field's; every field affecting the product is fixed. -/
def prodLayout (M : Mod) (P : ProdField) : Bool :=
  M.n == P.n && M.mo == P.mo && M.minv == BitVec.ofNat 64 P.minv &&
  (match M.red with | .general => true | .friendly _ => false) &&
  M.tight && !M.adx && !M.sparse && !M.inl && !M.fnN && M.fnMod.isNone && M.fn.isNone

/-- The field whose product a modulus' programs share, if any. -/
def prodField? (M : Mod) : Option (ProdField) := prodFields.find? (prodLayout M)

/-- The pointers to a product's result and factors: registers the product of
`n` words does not write (but `x24`, once it has read the second factor). -/
def prodO (n : Nat) : Reg := if n ≤ 6 then .x21 else .x23
def prodA (n : Nat) : Reg := if n ≤ 6 then .x22 else .x25
def prodB (n : Nat) : Reg := if n ≤ 6 then .x23 else .x24

/-- The registers of the modulus's first words, as many as the product of `n`
words leaves. -/
def prodM (n : Nat) : List Reg :=
  if n = 4 then [.x14, .x15, .x24, .x25] else if n = 5 then [.x15, .x24, .x25] else if n = 6 then [.x24, .x25] else []

/-- `vg_<curve>_prod`: `[o] = [a] [b] R⁻¹ mod p`, through the pointers; of four words, with the
modulus and its constant in registers (`prodLoad`). -/
def prodBody (P : ProdField) : Prog isa :=
  .block (if P.n = 4 then mulHeld (prodMod P 0) (prodA P.n) (prodB P.n) (prodO P.n) (prodM P.n) 0 0 0
    else mulKeep (prodMod P 0) (prodA P.n) (prodB P.n) (prodO P.n) (prodM P.n) 0 0 0)

/-- What a program loads once for its products of four words: the modulus's words, and its constant.
Its sums and differences write none of these registers. -/
def prodLoad (P : ProdField) : List Instr :=
  if P.n = 4 then loadsR .x0 (prodM P.n) P.mo ++ const64 .x6 (BitVec.ofNat 64 P.minv) else []

/-- The registers of `prodLoad`. -/
def prodHeld (n : Nat) : List Reg := if n = 4 then .x6 :: prodM n else []

/-- A call of the product. -/
def prodCall (P : ProdField) (o a b : Nat) : Prog isa :=
  .seq (.block [.addImm .x (prodO P.n) .x0 o, .addImm .x (prodA P.n) .x0 a, .addImm .x (prodB P.n) .x0 b])
    (.call P.name (prodBody P))

/-- `vg_add<n>_mod`: `[o] = [a] + [b] mod m`, through the pointers (of no one field: the modulus
is read from its slot). -/
def sumBody (P : ProdField) : Prog isa := .block (addR (prodMod P 0) (prodO P.n) (prodA P.n) (prodB P.n))

/-- `vg_sub<n>_mod`: `[o] = [a] - [b] mod m`, as `sumBody`. -/
def diffBody (P : ProdField) : Prog isa := .block (subR (prodMod P 0) (prodO P.n) (prodA P.n) (prodB P.n))

/-- The names of `sumBody` and `diffBody`. -/
def sumName (P : ProdField) : String :=
  if P.mo = 64 then
    if P.n = 4 then "vg_add4_mod" else if P.n = 5 then "vg_add5_mod" else if P.n = 6 then "vg_add6_mod" else "vg_add8_mod"
  else "vg_add5_mod_n"
def diffName (P : ProdField) : String :=
  if P.mo = 64 then
    if P.n = 4 then "vg_sub4_mod" else if P.n = 5 then "vg_sub5_mod" else if P.n = 6 then "vg_sub6_mod" else "vg_sub8_mod"
  else "vg_sub5_mod_n"

/-- A call of `sumBody` or `diffBody`. -/
def sumCall (P : ProdField) (o a b : Nat) : Prog isa :=
  .seq (.block [.addImm .x (prodO P.n) .x0 o, .addImm .x (prodA P.n) .x0 a, .addImm .x (prodB P.n) .x0 b])
    (.call (sumName P) (sumBody P))
def diffCall (P : ProdField) (o a b : Nat) : Prog isa :=
  .seq (.block [.addImm .x (prodO P.n) .x0 o, .addImm .x (prodA P.n) .x0 a, .addImm .x (prodB P.n) .x0 b])
    (.call (diffName P) (diffBody P))

/-- Whether a sum's offsets are immediates of additions. -/
def sumFits (o a b : Nat) : Bool := decide (o < 4096) && decide (a < 4096) && decide (b < 4096)

/-- A field operation, a call for a product, and for a sum or difference at offsets a call can take. -/
def opShared (P : ProdField) (M : Mod) : FOp → Prog isa
  | .mul o a b => prodCall P o a b
  | .add o a b => if sumFits o a b then sumCall P o a b else .block (opCode M (.add o a b))
  | .sub o a b => if sumFits o a b then diffCall P o a b else .block (opCode M (.sub o a b))

/-- Whether the offsets of a program's products are immediates of additions. -/
def prodSlots (ops : List FOp) : Bool := ops.all fun
  | .mul o a b => decide (o < 4096) && decide (a < 4096) && decide (b < 4096)
  | _ => true

/-- The registers a shared program's calls change that its other operations
do not, and the lanes it keeps them in. -/
def prodKept (n : Nat) : List (Reg × VReg × Nat) :=
  [(.x30, .v31, 1), (prodO n, .v31, 0), (prodA n, .v30, 0), (prodB n, .v30, 1)] ++
    if n ≤ 6 then [(.x24, .v27, 0), (.x25, .v27, 1)] else []

/-- A straight-line sequence of field operations. -/
def fprog (M : Mod) (ops : List FOp) : List Instr := ops.flatMap (opCode M)

/-- A call of the function `f`, whose code is `code`, on the working space
at `x0` and the offsets `o`, `a` and `b`: `x30`, which the call changes, is
kept in `v29`, which the function does not write, and the offsets are the
arguments (below `2¹⁶`). -/
def callProg (f : String) (code : Prog isa) (o a b : Nat) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .movz .x .x1 (BitVec.ofNat 16 o) 0,
      .movz .x .x2 (BitVec.ofNat 16 a) 0, .movz .x .x3 (BitVec.ofNat 16 b) 0]) <|
    .seq (.call f code) (.block [.umov .x .x30 .v29 0])

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of the function `f`, whose code is
`Mont.mulFn n m`. -/
def mulCall (f : String) (n m o a b : Nat) : Prog isa := callProg f (Mont.mulFn n m) o a b

/-- The product of four words through `x14` and `x15`, left in registers. -/
def mulRegsFn (M : Mod) : Prog isa := .block (Mont.AArch64.mulRegs M .x14 .x15 0 0)

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of the function `f`, whose code is `mulRegsFn M`:
`x30`, which the call changes, is kept in `v29`, which the function does not write, the
operands' addresses are its arguments, and its result is stored here. -/
def mulRegsCall (f : String) (M : Mod) (o a b : Nat) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .addImm .x .x14 .x0 a, .addImm .x .x15 .x0 b]) <|
    .seq (.call f (mulRegsFn M))
      (.block (.umov .x .x30 .v29 0 :: Mont.AArch64.storesR .x0 ((List.range M.n).map (win M.n M.n)) o))

/-- `mulRegsCall` that does not keep `x30`, for code that keeps it around several. -/
def mulRegsBare (f : String) (M : Mod) (o a b : Nat) : Prog isa :=
  .seq (.block [.addImm .x .x14 .x0 a, .addImm .x .x15 .x0 b])
    (.seq (.call f (mulRegsFn M))
      (.block (Mont.AArch64.storesR .x0 ((List.range M.n).map (win M.n M.n)) o)))

/-- `[o] = [a]^2 R⁻¹ mod p` by a call of `vg_p384_sqr_mod_p`. -/
def sqrCall (o a : Nat) : Prog isa :=
  callProg (Impl.Weierstrass.Mont.p384p.fn "sqr") Mont.sqrFn384 o a a

/-- `[o] = [a] [b] R⁻¹ mod p`, or the square where `a` is `b`, by a call of
P-521's field functions. -/
def fieldCall521 (o a b : Nat) : Prog isa :=
  if a == b then callProg (Impl.Weierstrass.Mont.p521p.fn "sqr") P521.sqrFn o a a
  else callProg (Impl.Weierstrass.Mont.p521p.fn "prod") P521.prodFn o a b

/-- The code of a field operation: a call for a product modulo a modulus
whose products are functions (`Mont.callOf`), using the dedicated square for
P-384's field prime when both input slots agree, and P-521's field functions,
else `opCode`. -/
def opProg (M : Mod) (op : FOp) : Prog isa :=
  match op, Mont.callOf M with
  | .mul o a b, some (f, m) => if a == b && sparseOk M.n m then sqrCall o a
      else if P521.isField M.n m then fieldCall521 o a b else mulCall f M.n m o a b
  | op, _ => .block (opCode M op)

/-- Programs one after the other. -/
def progs : List (Prog isa) → Prog isa
  | [] => .block []
  | [p] => p
  | p :: ps => .seq p (progs ps)

/-- Straight-line code as a sequence of blocks (the same instructions as their
concatenation; the kernel handles many short blocks better than one long one). -/
def blocks : List (List Instr) → Prog isa
  | [] => .block []
  | [b] => .block b
  | b :: bs => .seq (.block b) (blocks bs)

/-- A field program whose products are calls of the field's shared product. -/
def fprogShared (P : ProdField) (M : Mod) (ops : List FOp) : Prog isa :=
  .seq (.block (((prodKept P.n).map fun k => .vop (.ins .d2 k.2.1 k.2.2 k.1)) ++ prodLoad P)) <|
  .seq (progs (ops.map (opShared P M)))
    (.block ((prodKept P.n).map fun k => .umov .x k.1 k.2.1 k.2.2))

/-- `fprog`, a block per operation, or a call for a product: of the field's
shared product, if the modulus has one, with `share`. -/
def fprogB (M : Mod) (ops : List FOp) (share : Bool := false) : Prog isa :=
  match share with
  | false => progs (ops.map (opProg M))
  | true => match prodField? M with
    | some P => if prodSlots ops then fprogShared P M ops else progs (ops.map (opProg M))
    | none => progs (ops.map (opProg M))

/-- A field program of code that runs once: by calls of the field's shared
product if the modulus has one, else inline. -/
def fprogOnce (M : Mod) (ops : List FOp) : Prog isa :=
  match prodField? M with
  | some P => if prodSlots ops then fprogShared P M ops else blocks (ops.map (opCode M))
  | none => blocks (ops.map (opCode M))

/-- `[o] = [a] [b] R⁻¹ mod m` in code that runs once (`fprogOnce`). -/
def mulOnce (M : Mod) (o a b : Nat) : Prog isa :=
  match prodField? M with
  | some P => if prodSlots [.mul o a b] then fprogShared P M [.mul o a b] else .block (Mont.AArch64.mul M o a b)
  | none => .block (Mont.AArch64.mul M o a b)

/-- A field operation, its product a call of `f`, which does not keep the link (`mulRegsBare`). -/
def opProgL (f : String) (M : Mod) : FOp → Prog isa
  | .mul o a b => mulRegsBare f M o a b
  | op => .block (opCode M op)

/-- The operands of `mulRegsBare`'s products are four words, at immediate offsets. -/
def regsFit (M : Mod) (ops : List FOp) : Bool :=
  M.n == 4 && ops.all fun
    | .mul _ a b => a < 4096 && b < 4096
    | _ => true

/-- `fprogB`, or, where the function `f` for products of four words is given, with calls for its
products: of the field's shared product (`prodField?`), if it has one, else of `f`, around which the
link is kept in lane `l` of `v` once. -/
def fprogL (f : Option String) (M : Mod) (ops : List FOp) (v : VReg := .v29) (l : Nat := 0) : Prog isa :=
  match f with
  | some f => match prodField? M with
    | some _ => fprogB M ops true
    | none =>
      if regsFit M ops then
        .seq (.block [.vop (.ins .d2 v l .x30)])
          (.seq (progs (ops.map (opProgL f M))) (.block [.umov .x .x30 v l]))
      else fprogB M ops
  | none => fprogB M ops

/-- `fprogOnce`, its products calls of the function `f` for products of four words, where it is
given and the field has no shared product, around which the link is kept in `v29` once. -/
def fprogOnceL (f : Option String) (M : Mod) (ops : List FOp) : Prog isa :=
  match f, prodField? M with
  | some f, none =>
    if regsFit M ops then
      .seq (.block [.vop (.ins .d2 .v29 0 .x30)])
        (.seq (progs (ops.map (opProgL f M))) (.block [.umov .x .x30 .v29 0]))
    else fprogOnce M ops
  | _, _ => fprogOnce M ops

/-- `[o] = [a]` if the mask `x3` is zero, `[b]` if it is all ones, `n`
words, through `x1` and `x2`. -/
def sel : Nat → Nat → Nat → Nat → List Instr
  | 0, _, _, _ => []
  | k + 1, o, a, b => [ld .x1 a, ld .x2 b, .logic .eor .x .x2 .x2 .x1, .logic .and .x .x2 .x2 .x3,
      .logic .eor .x .x1 .x1 .x2, st .x1 o] ++ sel k (o + 8) (a + 8) (b + 8)

/-- `o = a` or `b`, a point, by the mask `x3`. -/
def selPt (n : Nat) (o a b : Pt) : List Instr :=
  sel n o.x a.x b.x ++ sel n o.y a.y b.y ++ sel n o.z a.z b.z

/-- `[o] = [a]`, `n` words, through `x1`. -/
def copy : Nat → Nat → Nat → List Instr
  | 0, _, _ => []
  | k + 1, o, a => [ld .x1 a, st .x1 o] ++ copy k (o + 8) (a + 8)

/-- The mask `x3 = -[x0 + x19 + d]` of the bit of iteration `x19`, through
`x1`, `x7` and `x16`. -/
def bitMask (d : Nat) : List Instr :=
  [.movz .x .x7 0 0, .add .x .x16 .x0 .x19, .ldrb .x1 .x16 d, .sub .x .x3 .x7 .x1]

/-- `x19 -= 1`. -/
def decCounter : Instr := .subImm .x .x19 .x19 1

/-- A formula of the ladder: its products calls of `f`, if it is given, the link above the lane
that the ladder's callers keep theirs in. -/
def ladProg (f : Option String) (M : Mod) (ops : List FOp) : Prog isa :=
  match f with
  | some f => fprogL (some f) M ops .v31 1
  | none => fprogB M ops true

/-- One iteration of the ladder, for the bit `t = x19 - 1`: `D = R + R`,
`T = D + G` (for `a0`, by the formulas for `a = 0` and an affine `G`,
`ladDblOps`), then `R = T` if bit `t` is set, else `D`. -/
def ladderBody (L : LadderCfg) (a0 : Bool := false) (f : Option String := none) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (ladProg f L.M (ladDblOps L a0)) <|
    .seq (ladProg f L.M (ladAddOps L a0)) <|
    .block (bitMask L.bits ++ selPt L.M.n L.R L.D L.T)

/-- The ladder over the bits `nbits - 1` down to 0, from `R` as set up by the
caller (the point at infinity). -/
def ladder (L : LadderCfg) (a0 : Bool := false) (f : Option String := none) : Prog isa :=
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 L.nbits) 0]) (.loop (ladderBody L a0 f) (.nonzero .x .x19))

/-- `x2` all ones iff `x1 = 0` (below 1), with `x7 = 0`, through `x5` and `x16`. -/
def isZeroMask : List Instr := [.movz .x .x5 1 0, .subs .x .x16 .x1 .x5, .sbc .x .x2 .x7 .x7]

/-- `x2` all ones iff the `n`-word number at `a` is zero: the `orr` of its words
in `x1`, through `x2`. -/
def zeroMask (n a : Nat) : List Instr :=
  [zero7, ld .x1 a] ++ ((List.range (n - 1)).flatMap fun j =>
    [ld .x2 (a + 8 * (j + 1)), .logic .orr .x .x1 .x1 .x2]) ++ isZeroMask

/-- Byte `j` of the table at `dst` for byte `x19` of the number: bit `j` of
`x1` (with `x5 = 1`), stored at `x17 + dst + j`, where `x17 = x0 + 8 x19`. -/
def bitJ (dst j : Nat) : List Instr :=
  (if j = 0 then [.logic .and .x .x2 .x1 .x5] else [.lsr .x .x2 .x1 j, .logic .and .x .x2 .x2 .x5]) ++
    [.strb .x2 .x17 (dst + j)]

/-- The table at `dst` of the bits of the `nbytes`-byte little-endian number at
`src`: byte `8i + j` is bit `j` of byte `i` (so byte `t` is bit `t`), from
the top byte down. -/
def bits (src dst nbytes : Nat) : Prog isa :=
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 nbytes) 0, .movz .x .x5 1 0]) (.loop (.block (
    [decCounter, .add .x .x16 .x0 .x19, .ldrb .x1 .x16 src, .lsl .x .x17 .x19 3,
      .add .x .x17 .x0 .x17] ++
    (List.range 8).flatMap (bitJ dst))) (.nonzero .x .x19))

/-! ## Numbers as bytes -/

/-- `[x0 + o] = ` the `len`-byte big-endian number at `[src]`, `n` words
(`8 (n - 1) ≤ len ≤ 8 n`, `8 ≤ len`), through `x5` (and `x17`): word `j` the
byte reversal of the eight bytes at `src + len - 8 (j + 1)` (through
`x17 = ` that address unless `len` is a multiple of 8, as `ldr` needs), and a
top word of fewer bytes `t` the first eight bytes' reversal shifted right by
`8 (8 - t)`. -/
def loadBytes (len n o : Nat) (src : Reg) : List Instr :=
  (List.range n).flatMap fun j =>
    if 8 * (j + 1) ≤ len then
      if len % 8 = 0 then [.ldr .x .x5 src (len - 8 * (j + 1)), .rev .x5 .x5, st .x5 (o + 8 * j)]
      else [.addImm .x .x17 src (len - 8 * (j + 1)), .ldr .x .x5 .x17 0, .rev .x5 .x5, st .x5 (o + 8 * j)]
    else if len ≤ 8 * j then const64 .x5 0 ++ [st .x5 (o + 8 * j)]
    else [.ldr .x .x5 src 0, .rev .x5 .x5, .lsr .x .x5 .x5 (8 * (8 * (j + 1) - len)), st .x5 (o + 8 * j)]

/-- `[x0 + o] = [x0 + o] >> sh`, `n` words (`0 < sh < 64`), through `x1` and
`x2`: word `j` is bits `sh … sh + 63` of words `j + 1` and `j` (`extr`), the
top word shifted right. -/
def shrWords (n o sh : Nat) : List Instr :=
  (List.range n).flatMap fun j =>
    [ld .x1 (o + 8 * j)] ++
    (if j + 1 < n then [ld .x2 (o + 8 * (j + 1)), .extr .x .x1 .x2 .x1 sh] else [.lsr .x .x1 .x1 sh]) ++
    [st .x1 (o + 8 * j)]

/-- `[dst + d] = ` the `n`-word number at `[x0 + a]` masked with `x3`, in
`len` bytes big-endian (`8 (n - 1) ≤ len ≤ 8 n`), through `x1`, `x2` (and
`x17`): its whole words byte-reversed to `dst + d + len - 8 (j + 1)`
(through `x17 = ` that address unless `d + len` is a multiple of 8), and a
top word of fewer bytes a byte at a time. -/
def storeBytes (len n : Nat) (dst : Reg) (d a : Nat) : List Instr :=
  (List.range n).flatMap fun j =>
    if 8 * (j + 1) ≤ len then
      [ld .x1 (a + 8 * j), .logic .and .x .x1 .x1 .x3, .rev .x1 .x1] ++
      (if (d + len) % 8 = 0 then [.str .x .x1 dst (d + (len - 8 * (j + 1)))]
      else [.addImm .x .x17 dst (d + (len - 8 * (j + 1))), .str .x .x1 .x17 0])
    else
      [ld .x1 (a + 8 * j), .logic .and .x .x1 .x1 .x3] ++
      (List.range (len - 8 * j)).flatMap fun i =>
        if len - 8 * j - 1 - i = 0 then [.strb .x1 dst (d + i)]
        else [.lsr .x .x2 .x1 (8 * (len - 8 * j - 1 - i)), .strb .x2 dst (d + i)]

/-- `[x0 + o] = x`, `n` words, through `x1`. -/
def setConst (n : Nat) (o x : Nat) : List Instr :=
  (List.range n).flatMap (constStep o x)

end VG.Impl.Weierstrass.AArch64
