module

public import VerifiedGarbage.Impl.Fe48.X86_64.Pts

/-!
# P-384 on x86-64 with AVX512_IFMA: products of four field elements

A vector of four field elements is eight `ymm` registers or slots, each with
a limb of each: `x = Σ 2^(48 i) x_i`, with signed limbs of up to 62 bits. A
product first carries its operands (`car`: the limbs are then below `2^48 +
2^16`), adds the low and the high 52 bits of the limbs' products in columns,
and takes off a multiple of `p = 2^384 - 2^128 - 2^96 + 2^32 - 1` by shifts
and additions (`fold`), which leaves limbs below `2^57`. What is between
the products is in `Pts.lean`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384

open VG VG.X86_64
open VG.Impl.P256.X86_64.Ifma
open VG.Impl.Rsa.X86_64.CrtIfma (vreg at_)

section
variable {m : Type → Type} [Monad m] {α : Type}

/-- What is added to limb `i` before a carry: zero modulo `p` in all, and more than any limb is below zero. -/
def bias (i : Nat) : Nat :=
  if i = 0 then 2 ^ 62 - 2 ^ 14 + 2 ^ 46 else if i = 2 then 2 ^ 62 - 2 ^ 15 - 2 ^ 46 else 2 ^ 62 - 2 ^ 14

def M48 : K4 := K4.all (2 ^ 48 - 1)

/-- The limbs' carries, each into the next limb, the last's into limbs 0 and 2 (`2^384 = 2^128 + 2^96 - 2^32 + 1`). -/
def car (o : Ops m α) (x : List α) : m (List α) := do
  let some d := x.head? | pure []
  let x ← x.zipIdx.mapM fun (v, i) => o.addc v (K4.all (bias i))
  let g := fun (l : List α) i => l.getD i d
  let q ← o.srl (g x 7) 48
  let q32 ← o.sll q 32
  let x7 ← o.andc (g x 7) M48
  let x0 ← o.add (← o.sub (g x 0) q32) q
  let x2 ← o.add (← o.add (g x 2) q32) q
  let y := [x0, g x 1, x2, g x 3, g x 4, g x 5, g x 6]
  let lo ← y.mapM fun v => o.andc v M48
  let hi ← y.mapM fun v => o.srl v 48
  let r ← (List.range 7).mapM fun i => o.add (if i = 6 then x7 else g lo (i + 1)) (g hi i)
  pure (g lo 0 :: r)

/-- The factors of column `k` of a square: those of a product of two limbs are in it once, one of them doubled (`a2`). -/
def sqrFac (a a2 : List α) (d : α) (k : Nat) : List (α × α) :=
  (List.range 8).reverse.filterMap fun i => if k < i ∨ 8 ≤ k - i ∨ k < 2 * i then none else some ((if k = 2 * i then a else a2).getD i d, a.getD (k - i) d)

/-- Those of column `k` of a product. -/
def mulFac (a b : List α) (d : α) (k : Nat) : List (α × α) :=
  (List.range 8).reverse.filterMap fun i => if k < i ∨ 8 ≤ k - i then none else some (a.getD i d, b.getD (k - i) d)

/-- The sums `ks` (`2 k` is that of the low halves of column `k`'s products, `2 k + 1` that of the high halves), a product of each at a time. -/
def sums (o : Ops m α) (f : Nat → List (α × α)) (ks : List Nat) (A : List (Option α)) : m (List (Option α)) := do
  let mut A := A
  for q in List.range 8 do
    for x in ks do
      match (f (x / 2))[q]? with
      | some (a, b) => A := A.set x (some (← o.madd (x % 2 == 1) (A.getD x none) a b))
      | none => pure ()
  pure A

/-- Column `k`: the low halves, and the high halves of the column before, which are 16 times as much. -/
def column (o : Ops m α) (A : List (Option α)) (d : α) (k : Nat) : m α := do
  match A.getD (2 * k) none, (if k = 0 then none else A.getD (2 * k - 1) none) with
  | some l, some h => o.add l (← o.sll h 4)
  | some l, none => pure l
  | none, some h => o.sll h 4
  | none, none => pure d

/-- The columns `h` from `2^384` on, modulo `p`: `2^384 = 2^128 + 2^96 - 2^32 + 1`. What is above `2^384` of the last two columns times that is
added to the first three. -/
def fold (o : Ops m α) (d : α) (h : List α) : m (List α) := do
  let g := fun (l : List α) i => l.getD i d
  let t6 ← o.add (← o.slr (g h 6) 48 16) (← o.srl (g h 5) 16)
  let t7 ← o.add (← o.slr (g h 7) 48 16) (← o.srl (g h 6) 16)
  let t8 ← o.srl (g h 7) 16
  let h0 ← o.add (g h 0) (← o.sub (← o.add (g h 6) t6) t8)
  let h1 ← o.add (g h 1) (← o.add (g h 7) t7)
  let h2 ← o.add (g h 2) t8
  let h := [h0, h1, h2] ++ h.drop 3
  let mut r := []
  let mut u := []
  for i in List.range 8 do
    let t ← if i = 6 then pure t6 else if i = 7 then pure t7 else do
      let x ← o.slr (g h i) 48 16
      if i = 0 then pure x else o.add x (← if i = 1 then o.sra h0 16 else o.srl (g h (i - 1)) 16)
    let x ← o.sub (g h i) t
    if i < 6 then u := u ++ [← o.add (g h i) t]
    r := r ++ [← if i < 2 then pure x else o.add x (g u (i - 2))]
  pure r

/-- The product whose columns have the factors `f`, modulo `p`. The columns from `2^384` on are first, so that they are reduced while the others
are computed. -/
def prod (o : Ops m α) (d : α) (f : Nat → List (α × α)) : m (List α) := do
  let A ← sums o f ((List.range 14).map (16 + ·) ++ [15]) (List.replicate 32 none)
  let r ← fold o d (← (List.range 8).mapM fun i => column o A d (8 + i))
  let out := fun A i => do o.add (← column o A d i) (r.getD i d)
  let A ← sums o f ((List.range 7).map (8 + ·)) A
  let r' ← [5, 6, 7].mapM (out A)
  let A ← sums o f (List.range 8) A
  pure ((← (List.range 5).mapM (out A)) ++ r')

def sqr (o : Ops m α) (a : List α) : m (List α) := do
  let some d := a.head? | pure []
  let a2 ← (a.take 7).mapM fun x => o.add x x
  prod o d (sqrFac a a2 d)

def mul (o : Ops m α) (a b : List α) : m (List α) := do
  let some d := a.head? | pure []
  prod o d (mulFac a b d)

end

/-! ## The blocks with products -/

def inp (o : Nat) : B (List Nat) := (List.range 8).mapM fun i => emit (.reg (o + i))

/-- The blocks' constants. -/
def pool : List K4 := [K4.all (bias 0), K4.all (bias 1), K4.all (bias 2), M48]

/-- The constants are at `r10`, and the slot of a value with no register at `3264` of the working space. -/
def cfg : Cfg := ⟨.r10, pool, 3264, false, some 208⟩

/-- `ymm0`–`ymm7`, carried. -/
def carBlk : List Op × List Nat := blk do car ssa (← inp 0)
/-- `ymm0`–`ymm15`, two vectors, carried. -/
def car2Blk : List Op × List Nat := blk do let a ← car ssa (← inp 0); let b ← car ssa (← inp 8); pure (a ++ b)
/-- The square of `ymm0`–`ymm7`, carried limbs. -/
def sqrBlk : List Op × List Nat := blk do sqr ssa (← inp 0)
/-- The product of `ymm0`–`ymm7` and `ymm8`–`ymm15`, carried limbs. -/
def mulBlk : List Op × List Nat := blk do mul ssa (← inp 0) (← inp 8)

def blkCode (b : List Op × List Nat) : List Instr := alloc cfg b.1 b.2.zipIdx
/-- On `zmm` registers, whose halves each have the block's vectors; the slots are then of 64 bytes, from `6208`. -/
def blkCodeZ (b : List Op × List Nat) : List Instr := alloc { cfg with sbase := 6208, z := true } b.1 b.2.zipIdx

/-- All the constants at `r10`. -/
def kwords : List Nat := (pool.flatMap fun k => [k.w0, k.w1, k.w2, k.w3]) ++ maskWords ++
  [0x8080010080808080, 0x8080090880808080, 0x8080010080808080, 0x8080090880808080]

end VG.Impl.Fe48.X86_64.P384
