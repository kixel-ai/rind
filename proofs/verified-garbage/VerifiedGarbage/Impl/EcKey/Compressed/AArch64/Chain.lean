module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.Chain
public import VerifiedGarbage.Spec.P192
public import VerifiedGarbage.Spec.P224
public import VerifiedGarbage.Spec.P256
public import VerifiedGarbage.Spec.P384
public import VerifiedGarbage.Spec.P521
public import VerifiedGarbage.Spec.Secp256k1
public import VerifiedGarbage.Spec.BrainpoolP224r1
public import VerifiedGarbage.Spec.BrainpoolP256r1
public import VerifiedGarbage.Spec.BrainpoolP320r1
public import VerifiedGarbage.Spec.BrainpoolP384r1
public import VerifiedGarbage.Spec.BrainpoolP512r1

/-!
# Powers by lists of squarings and multiplications

`run` computes `[acc] = [base]^e` by the operations of `e` (`rootOps`):
squarings and products of `acc`, whose other operand is the base or one of
the nine slots of the table, which keep powers met on the way. An exponent of
long runs of ones, as most primes' `(p + 1) / 4` has, has a chain of its own;
another is read by sliding windows (`windowOps`).

For four or five words, and for the Brainpool curves' six and eight, the
squarings and the product of an operation are a call of
`vg_<curve>_sqr_mul_mod_p` (`stepFn`): the number of products in `x1`, all but
the last of which are squarings, and the offset of the last one's operand in
`x2`, so that one product, through a pointer to its second operand, computes
them all: inline, or a call of the field's shared product (`prodBody`) for six
and eight words. Other larger fields have functions for their products.
-/

@[expose] public section
namespace VG.Impl.EcKey.Compressed.AArch64.Chain
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64

/-- An operation: `acc` from or to a slot, squared `k` times, or squared `k`
times and multiplied by a slot, once or for each of a list. Slot `9` is the base. -/
inductive Op
  | load (i : Nat)
  | save (i : Nat)
  | sq (k : Nat)
  | mul (k i : Nat)
  | muls (l : List (Nat × Nat))

/-- Slot `i`: the base, or one of the table's. -/
def at' (P : ChainCfg) (i : Nat) : Nat := if i = 9 then P.base else P.slot i

/-! ## Four and five words, and the Brainpool curves' six and eight -/

/-- The primes whose roots' powers call a function, and its names. -/
def stepFns : List (String × Nat × Nat) :=
  [("vg_p192_sqr_mul_mod_p", 4, Spec.P192.p), ("vg_p224_sqr_mul_mod_p", 4, Spec.P224.p),
    ("vg_p256_sqr_mul_mod_p", 4, Spec.P256.p), ("vg_secp256k1_sqr_mul_mod_p", 4, Spec.Secp256k1.p),
    ("vg_brainpoolp224r1_sqr_mul_mod_p", 4, Spec.BrainpoolP224r1.p),
    ("vg_brainpoolp256r1_sqr_mul_mod_p", 4, Spec.BrainpoolP256r1.p),
    ("vg_brainpoolp320r1_sqr_mul_mod_p", 5, Spec.BrainpoolP320r1.p),
    ("vg_brainpoolp384r1_sqr_mul_mod_p", 6, Spec.BrainpoolP384r1.p),
    ("vg_brainpoolp512r1_sqr_mul_mod_p", 8, Spec.BrainpoolP512r1.p)]

/-- The function of the modulus `M`, if any. -/
def stepName (M : Mod) : Option String :=
  (stepFns.find? fun (_, n, m) =>
    n == M.n && BitVec.ofNat 64 (Mont.minv m) == M.minv && Red.ofModulus n m == M.red).map (·.1)

/-- The second operand of the product with `x19` to go: `acc`, or the last one's,
which is `x21` after it (the sign of `x19 - 2` is a factor). -/
def stepPick (acc : Nat) : List Instr :=
  [.subImm .x .x1 .x19 2, .lsr .x .x1 .x1 63, .mul .x .x1 .x1 .x21, .addImm .x .x22 .x0 acc, .add .x .x22 .x22 .x1]

/-- `acc = acc^(2^(x19 - 1)) [acc + x21]`. -/
def stepLoop (M : Mod) (acc : Nat) : Prog isa :=
  .loop (.block (stepPick acc ++ (mulR M .x0 .x22 .x0 acc acc 0 ++ [decCounter]))) (.nonzero .x .x19)

/-- The registers the function keeps. -/
def stepKept : List Reg := [.x19, .x21, .x22]

/-- `acc = acc^(2^k) [b]`, for the count and the offset in `x1` and `x2`, its products inline. -/
def stepFnI (M : Mod) (acc : Nat) : Prog isa :=
  .seq (.block ((stepKept.zipIdx.map fun (r, i) => .vop (.ins .d2 (Mont.slot i).1 (Mont.slot i).2 r)) ++
    [.addImm .x .x19 .x1 0, .subImm .x .x21 .x2 acc])) <|
  .seq (stepLoop M acc)
    (.block (stepKept.zipIdx.map fun (r, i) => .umov .x r (Mont.slot i).1 (Mont.slot i).2))

/-- The pointers of the product with `x1` to go, as `stepPick`, for the shared
product; the last one's operand's offset is above the low 16 bits of `x19`. -/
def stepPickC (n acc : Nat) : List Instr :=
  [.subImm .x .x1 .x1 2, .lsr .x .x1 .x1 63, .lsr .x .x2 .x19 16, .subImm .x .x2 .x2 acc, .mul .x .x1 .x1 .x2,
    .addImm .x (prodB n) .x0 acc, .add .x (prodB n) (prodB n) .x1, .addImm .x (prodO n) .x0 acc,
    .addImm .x (prodA n) .x0 acc]

/-- `x19 -= 1`, and the products to go, its low 16 bits, in `x1`. -/
def stepCountC : List Instr := [decCounter, .movz .x .x1 65535 0, .logic .and .x .x1 .x1 .x19]

/-- `stepLoop`, its product a call of the shared one, from the count in `x1`. -/
def stepLoopC (P : ProdField) (acc : Nat) : Prog isa :=
  .loop (.seq (.block (stepPickC P.n acc)) (.seq (.call P.name (prodBody P)) (.block stepCountC)))
    (.nonzero .x .x1)

/-- The registers `stepFnC` keeps: those it and the product of six or eight words change. -/
def stepKeptC (n : Nat) : List Reg :=
  [.x19, .x30, prodO n, prodA n, prodB n] ++ if n = 6 then [.x24, .x25] else [.x21, .x22]

/-- `stepFnI`, its products calls of the shared one. -/
def stepFnC (P : ProdField) (acc : Nat) : Prog isa :=
  .seq (.block (((stepKeptC P.n).zipIdx.map fun (r, i) => .vop (.ins .d2 (Mont.slot i).1 (Mont.slot i).2 r)) ++
    [.lsl .x .x19 .x2 16, .add .x .x19 .x19 .x1])) <|
  .seq (stepLoopC P acc)
    (.block ((stepKeptC P.n).zipIdx.map fun (r, i) => .umov .x r (Mont.slot i).1 (Mont.slot i).2))

/-- `vg_<curve>_sqr_mul_mod_p(ws, k + 1, b)`: `acc = acc^(2^k) [b]`. -/
def stepFn (M : Mod) (acc : Nat) : Prog isa :=
  match prodField? M with
  | some P => if P.n = 6 ∨ P.n = 8 then stepFnC P acc else stepFnI M acc
  | none => stepFnI M acc

/-- `acc = acc^(2^k) [b]` by a call of it. -/
def stepCall (f : String) (M : Mod) (acc k b : Nat) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30), .movz .x .x1 (BitVec.ofNat 16 (k + 1)) 0,
      .movz .x .x2 (BitVec.ofNat 16 b) 0]) <|
    .seq (.call f (stepFn M acc)) (.block [.umov .x .x30 .v29 0])

/-! ### Several operations by one call -/

/-- The operations `(k, i)` in bytes, the first in the lowest: `k + 1` in five bits and `i` in three. -/
def packOps : List (Nat × Nat) → Nat
  | [] => 0
  | (k, i) :: l => k + 1 + 32 * i + 256 * packOps l

/-- The function of several operations that calls the function `f`. -/
def mulsName (f : String) : String :=
  if f = "vg_brainpoolp224r1_sqr_mul_mod_p" then "vg_brainpoolp224r1_sqr_muls_mod_p"
  else if f = "vg_brainpoolp256r1_sqr_mul_mod_p" then "vg_brainpoolp256r1_sqr_muls_mod_p"
  else if f = "vg_brainpoolp320r1_sqr_mul_mod_p" then "vg_brainpoolp320r1_sqr_muls_mod_p"
  else if f = "vg_brainpoolp512r1_sqr_mul_mod_p" then "vg_brainpoolp512r1_sqr_muls_mod_p"
  else "vg_sqr_muls_mod_p"

/-- The arguments of `stepFn` for the operation in the low byte of `x19`. -/
def mulsArgs (P : ChainCfg) : List Instr :=
  [.movz .x .x1 31 0, .logic .and .x .x1 .x1 .x19, .lsr .x .x2 .x19 5, .movz .x .x3 7 0, .logic .and .x .x2 .x2 .x3,
    .movz .x .x3 (BitVec.ofNat 16 (8 * P.M.n)) 0, .mul .x .x2 .x2 .x3,
    .movz .x .x3 (BitVec.ofNat 16 P.tbl) 0, .add .x .x2 .x2 .x3]

/-- `vg_<curve>_sqr_muls_mod_p(ws)`: the operations of `x19` (`packOps`), each by `stepFn`,
with the link in lane 1 of `v29`. -/
def mulsFn (f : String) (P : ChainCfg) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 1 .x30)]) <|
  .seq (.loop (.seq (.block (mulsArgs P)) (.seq (.call f (stepFn P.M P.acc)) (.block [.lsr .x .x19 .x19 8])))
    (.nonzero .x .x19)) (.block [.umov .x .x30 .v29 1])

/-- The operations `l` by a call of it. -/
def mulsCall (f : String) (P : ChainCfg) (l : List (Nat × Nat)) : Prog isa :=
  .seq (.block (.vop (.ins .d2 .v29 0 .x30) :: const64 .x19 (BitVec.ofNat 64 (packOps l)))) <|
    .seq (.call (mulsName f) (mulsFn f P)) (.block [.umov .x .x30 .v29 0])

/-! ## Larger fields -/

/-- `[o] = [a] [b] R⁻¹`, by calls of the field's functions. -/
def prod (P : ChainCfg) (o a b : Nat) : Prog isa := opProg P.M (.mul o a b)

def squares (P : ChainCfg) (k : Nat) : Prog isa :=
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 k) 0])
    (.loop (.seq (.block [decCounter]) (prod P P.acc P.acc P.acc)) (.nonzero .x .x19))

/-! ## Operations -/

/-- `acc = acc^(2^k)`, for `1 ≤ k`. -/
def sqN (P : ChainCfg) (k : Nat) : Prog isa :=
  match stepName P.M with
  | some f => stepCall f P.M P.acc (k - 1) P.acc
  | none => squares P k

/-- `acc = acc^(2^k) [b]`. -/
def sqMul (P : ChainCfg) (k b : Nat) : Prog isa :=
  match stepName P.M with
  | some f => stepCall f P.M P.acc k b
  | none => .seq (if k = 0 then .block [] else squares P k) (prod P P.acc P.acc b)

/-- The operations `l`. -/
def mulsN (P : ChainCfg) (l : List (Nat × Nat)) : Prog isa :=
  match stepName P.M with
  | some f => mulsCall f P l
  | none => progs (l.map fun (k, i) => sqMul P k (at' P i))

def runOp (P : ChainCfg) : Op → Prog isa
  | .load i => .block (copy P.M.n P.acc (at' P i))
  | .save i => .block (copy P.M.n (P.slot i) P.acc)
  | .sq k => sqN P k
  | .mul k i => sqMul P k (at' P i)
  | .muls l => mulsN P l

def run (P : ChainCfg) : List Op → Prog isa
  | [] => .block []
  | op :: rest => .seq (runOp P op) (run P rest)

/-! ## The operations of an exponent -/

/-- `x^(2^n - 1)` from `x^(2^(n/2) - 1)` in slot `0`, as often as doubling `1` gives `n`. -/
def ones : Nat → List Op
  | 0 => [.load 9]
  | k + 1 => ones k ++ [.save 0, .mul (2 ^ k) 0]

/-- The exponents with chains of their own. -/
def specialOps : List (Nat × List Op) :=
  [((Spec.P256.p + 1) / 4, ones 5 ++ [.mul 32 9, .mul 96 9, .sq 94]),
    ((Spec.P192.p + 1) / 4, ones 7 ++ [.sq 62]),
    (2 ^ 127, [.load 9, .sq 127]), (2 ^ 128 - 1, ones 7),
    ((Spec.Secp256k1.p + 1) / 4, [.load 9, .mul 1 9, .save 0, .mul 1 9, .save 1, .mul 3 1, .mul 3 1, .mul 2 0,
      .save 2, .mul 11 2, .save 3, .mul 22 3, .save 4, .mul 44 4, .save 5, .mul 88 5, .mul 44 4, .mul 3 1,
      .mul 23 3, .mul 6 0, .sq 2]),
    ((Spec.P384.p + 1) / 4, [.load 9, .mul 1 9, .save 0, .mul 1 9, .save 1, .mul 3 1, .save 2, .mul 6 2,
      .mul 3 1, .save 2, .mul 15 2, .save 3, .mul 2 0, .save 4, .load 3, .mul 30 3, .save 5, .mul 60 5, .save 5,
      .mul 120 5, .mul 15 2, .mul 33 4, .mul 64 9, .sq 30]),
    ((Spec.P521.p + 1) / 4, [.load 9, .sq 519])]

/-- A window's operation. -/
def windowOp : Nat × Nat → Op
  | (k, d) => if d = 0 then .sq k else .mul k ((d - 1) / 2)

/-- The windows, as many as eight to an operation where `packOps` can hold them, the last alone. -/
def packed : Nat → List (Nat × Nat) → List Op
  | 0, l => l.map windowOp
  | f + 1, l =>
    let c := l.dropLast.take 8
    if c ≠ [] ∧ c.all (fun (k, d) => decide (k < 31 ∧ d ≠ 0 ∧ d < 16)) = true then
      .muls (c.map fun (k, d) => (k, (d - 1) / 2)) :: packed f (l.drop c.length)
    else l.map windowOp

/-- The odd powers up to `x¹⁵` in slots `0 … 7`, by `x²` in slot `8`, then the windows,
packed but for six words, whose roots take one percent longer packed. -/
def windowOps (P : ChainCfg) : List Op :=
  [.load 9, .save 0, .sq 1, .save 8, .load 9] ++
    (List.range 7).flatMap (fun i => [.mul 0 8, .save (i + 1)]) ++
    [.load ((P.first - 1) / 2)] ++
    if P.M.n = 6 then P.steps.map windowOp else packed P.steps.length P.steps

/-- The operations of `e`. -/
def rootOps (P : ChainCfg) (e : Nat) : List Op :=
  match specialOps.find? (·.1 == e) with
  | some (_, ops) => ops
  | none => windowOps P

/-- `[acc] = [base]^e`. -/
def pow (P : ChainCfg) (e : Nat) : Prog isa := run P (rootOps P e)

end VG.Impl.EcKey.Compressed.AArch64.Chain
