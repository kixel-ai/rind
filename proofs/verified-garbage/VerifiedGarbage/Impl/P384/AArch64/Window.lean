module

public import VerifiedGarbage.Impl.P384.AArch64.Field
public import VerifiedGarbage.Impl.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.P384.AArch64.DblCode

/-! # P-384's scalar multiplication on AArch64, not in Montgomery's form -/

@[expose] public section

namespace VG.Impl.P384.AArch64

open VG VG.AArch64
open VG.Impl.Mont.AArch64.P384Field (adds subs shl tl th)

/-! ## Points

The accumulator `(X, Y, Z)`, in Jacobian coordinates, is in slots 0 to 2, and slots 3 to 9 are temporaries. -/

/-- The accumulator doubled. -/
def dblS : List Step := [
  ⟨.sqr, 3, 2, 0⟩,      -- d = Z²
  ⟨.sqr, 4, 1, 0⟩,      -- g = Y²
  ⟨.muln, 5, 0, 4⟩,     -- b = -X g
  ⟨.sub, 6, 0, 3⟩,      -- a = X - d
  ⟨.add, 7, 0, 3⟩,      -- t = X + d
  ⟨.mul32, 6, 6, 7⟩,    -- a = 3 (X - d) (X + d) / 2
  ⟨.muln, 2, 1, 2⟩,     -- Z = -Y Z
  ⟨.sqr2, 0, 6, 5⟩,     -- X = a² + 2 b
  ⟨.add, 7, 0, 5⟩,      -- t = X + b
  ⟨.wsqr, 8, 4, 0⟩,     -- w = g²
  ⟨.mulw, 1, 6, 7⟩]     -- Y = a t + w

/-- The affine point in slots `x` and `y` added to the accumulator, which is neither it nor its negative. -/
def maddS (x y : Nat) : List Step := [
  ⟨.sqr, 3, 2, 0⟩,      -- a = Z²
  ⟨.mul, 4, 2, 3⟩,      -- s = Z a
  ⟨.mul, 3, x, 3⟩,      -- u = x a
  ⟨.mul, 4, y, 4⟩,      -- s = y s
  ⟨.sub, 3, 3, 0⟩,      -- h = u - X
  ⟨.sub, 4, 1, 4⟩,      -- r = Y - s
  ⟨.sqr, 5, 3, 0⟩,      -- k = h²
  ⟨.mul, 2, 2, 3⟩,      -- Z = Z h
  ⟨.muln, 3, 3, 5⟩,     -- c = -h k
  ⟨.muln, 5, 0, 5⟩,     -- v = -X k
  ⟨.sqr2, 0, 4, 5⟩,     -- X = r² + 2 v
  ⟨.add, 0, 0, 3⟩,      -- X = X + c
  ⟨.add, 5, 0, 5⟩,      -- t = X + v
  ⟨.wmul, 8, 1, 3⟩,     -- w = Y c
  ⟨.mulw, 1, 4, 5⟩]     -- Y = r t + w

/-- The accumulator doubled: `dblS`'s operations as one block (`DblCode.double`). -/
def dbl1 : Prog isa := .call "vg_p384_plain_double" (.block DblCode.double)

/-! ## Slots -/

/-- `r` at slot `n`. -/
def at_ (r : Reg) (n : Nat) : Instr := .addImm .x r .x0 (48 * n)

/-- Slot `n` in registers, and back. -/
def lod (rs : List Reg) (n : Nat) : List Instr := at_ PA n :: ld2 PA rs 0
def sto (rs : List Reg) (n : Nat) : List Instr := at_ PO n :: st2 PO rs 0

/-- The point `P`: the two coordinates in slots 14 and 15 are in Montgomery's form, `R x` and `R y` for the number `R` in slot 13,
which is the accumulator's `Z`. -/
def start : Prog isa :=
  .seq (.block (lod tl 13 ++ sto tl 2)) (steps [⟨.mul, 0, 14, 13⟩, ⟨.mul, 1, 15, 13⟩, ⟨.mul, 1, 1, 13⟩])

/-! ## The table

Entry `i` is `(2 i + 1) P`, its `x` in slot `32 + 2 i` and its `y` in the next. Until they are affine its `Z` is the one before it
times the difference in slot `16 + i`. -/

/-- After the doubling of `(X, Y)`, the `X` also in slot 32: that point with the doubled one's `Z`. -/
def dbluS : List Step := [⟨.mul, 32, 32, 4⟩, ⟨.muln, 33, 4, 4⟩]

/-- The doubled point `(U, V)` in slots 0 and 1 and entry `i` to entry `i + 1`, their sum, and the doubled point with its `Z`. -/
def zadduS (i : Nat) : List Step := [
  ⟨.sub, 17 + i, 0, 32 + 2 * i⟩,    -- h = U - x
  ⟨.sqr, 3, 17 + i, 0⟩,             -- c = h²
  ⟨.mul, 4, 32 + 2 * i, 3⟩,         -- w = x c
  ⟨.mul, 0, 0, 3⟩,                  -- U = U c
  ⟨.sub, 5, 1, 33 + 2 * i⟩,         -- r = V - y
  ⟨.sub, 6, 0, 4⟩,
  ⟨.mul, 1, 1, 6⟩,                  -- V = V (U - w)
  ⟨.add, 7, 0, 4⟩,
  ⟨.sqr, 3, 5, 0⟩,
  ⟨.sub, 34 + 2 * i, 3, 7⟩,         -- x' = r² - U - w
  ⟨.sub, 6, 0, 34 + 2 * i⟩,
  ⟨.mul, 6, 5, 6⟩,
  ⟨.sub, 35 + 2 * i, 6, 1⟩,         -- y' = r (U - x') - V
  ⟨.mul, 2, 2, 17 + i⟩]             -- Z = Z h

/-- Entry `i` in affine coordinates, from the inverse of its `Z` in slot 12. -/
def affS (i : Nat) : List Step := [
  ⟨.sqr, 3, 12, 0⟩,
  ⟨.mul, 32 + 2 * i, 32 + 2 * i, 3⟩,
  ⟨.mul, 3, 12, 3⟩,
  ⟨.mul, 33 + 2 * i, 33 + 2 * i, 3⟩]

/-- The sums `3 P`, …, `(2 w + 1) P`, and in slot 12 the last one's `Z` times `R²`. -/
def tfwdW (w : Nat) : Prog isa :=
  .seq start <| .seq (steps [⟨.mul, 32, 14, 13⟩]) <| .seq dbl1 <|
  .seq (steps (dbluS ++ (List.range w).flatMap zadduS ++ ([⟨.mul, 12, 2, 13⟩] : List Step))) (step ⟨.mul, 12, 12, 13⟩)

/-- The sums in affine coordinates, from the inverse of the last one's `Z` in slot 12. -/
def tbackW (w : Nat) : Prog isa := steps ((List.range w).flatMap (fun i => affS (w - i) ++ ([⟨.mul, 12, 12, 16 + w - i⟩] : List Step)) ++ affS 0)

/-- The table of eight entries. -/
def tfwd : Prog isa := tfwdW 7
def tback : Prog isa := tbackW 7

/-! ## The loop

The scalar's digits are odd, of five bits, from a table of sixteen entries. -/

/-- The word of the area that holds the scalar's low bits. -/
def LO : Nat := 768

/-- `ts = hs` if the bit in `c` is one, through `x20`. -/
def pick (c : Reg) (ts hs : List Reg) : List Instr :=
  ([.movz .x .x20 1 0, .subs .x c c .x20] : List Instr) ++ List.zipWith (fun t h => .csel .x t h t) ts hs

/-- `2^62 (n + κ)`, for the order `n` in slot 11 and the even one `κ` of the scalar `k` in slot 10 and `n - k`: its high six words to
slot 12 and its low one to the word at `LO`, which hold the digits of that odd sum but the highest. -/
def digits : List Instr :=
  zero7 ++ lod tl 10 ++ lod d6 11 ++ subs true th d6 tl ++ ([.movz .x .x3 1 0, .logic .and .x .x3 .x17 .x3] : List Instr) ++ pick .x3 tl th ++
  adds true tl tl d6 ++ ([.adc .x .x6 .x7 .x7] : List Instr) ++ shl 62 ds (tl ++ [.x6]) ++ sto [.x2, .x8, .x9, .x10, .x16, .x24] 12 ++ [.str .x .x1 .x0 LO]

/-- The next digit, `2 e - 31`: whether it is negative in `x3`, and the entry's number in `v24`. -/
def digit : List Instr :=
  (Instr.ldr .x .x6 .x0 LO :: (lod tl 12 ++ shl 5 (.x14 :: ds) (.x6 :: tl))) ++ Instr.str .x .x14 .x0 LO :: (sto d6 12 ++
  [.lsr .x .x3 .x24 4, .subImm .x .x3 .x3 1, .logic .eor .x .x1 .x24 .x3, .movz .x .x2 15 0, .logic .and .x .x1 .x1 .x2, .lsr .x .x3 .x3 63, .vop (.dup .d2 .v24 .x1)])

/-- The registers that a selection sums in. -/
def Q (i : Nat) : VReg := [.v0, .v1, .v2, .v3, .v4, .v5].getD i .v0

/-- The entry into slots 10 and 11. -/
def select : List Instr :=
  [.addImm .x .x16 .x0 1536, .movz .x .x17 1 0, .vop (.dup .d2 .v20 .x17), .vop (.movi0 .v19)] ++ (List.range 6).map (fun i => .vop (.movi0 (Q i))) ++
  ((List.range 16).flatMap fun _ => ([.vop (.cmeq .d2 .v18 .v19 .v24), .vop (.add .d2 .v19 .v19 .v20)] : List Instr) ++
    ((List.range 6).flatMap fun i => [.ldrq .v17 .x16 (16 * i), .vop (.bsel .bit (Q i) .v17 .v18)]) ++ ([.addImm .x .x16 .x16 96] : List Instr)) ++
  [.addImm .x .x16 .x0 480] ++ (List.range 6).map fun i => .strq (Q i) .x16 (16 * i)

/-- The entry's `y` negated if the digit is negative. -/
def negY : List Instr :=
  lod tl 11 ++ ([.movn .x .x24 0 0] : List Instr) ++ prime ++ subs true d6 ps tl ++ pick .x3 tl d6 ++ sto tl 11

/-- Thirty-two times the accumulator, and the next digit's multiple of `P`. -/
def body : Prog isa :=
  .seq (.block ([.umov .x .x4 .v30 0, .umov .x .x5 .v30 1] ++ digit ++ select ++ negY ++ ([.vop (.ins .d2 .v30 0 .x4), .vop (.ins .d2 .v30 1 .x5)] : List Instr))) <|
  .seq dbl1 <| .seq dbl1 <| .seq dbl1 <| .seq dbl1 <| .seq dbl1 <| .seq (steps (maddS 10 11)) (.block Fe58.AArch64.next)

/-- `k P` for the scalar `k` in slot 10 and the order in slot 11, or its negative: its `X` in slot 0, and in slot 1 its `Z²`. -/
def mult : Prog isa :=
  .seq (.block digits) <| .seq start <| .seq (.block (Fe58.AArch64.cnt 77)) <| .seq (.loop body (.nonzero .x Fe58.AArch64.T0)) (step ⟨.sqr, 1, 2, 0⟩)

end VG.Impl.P384.AArch64
