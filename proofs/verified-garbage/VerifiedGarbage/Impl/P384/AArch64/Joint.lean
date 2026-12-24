module

public import VerifiedGarbage.Impl.P384.AArch64.Window

/-!
# P-384 on AArch64, not in Montgomery's form: the joint multiplication

`[u]G + [v]Q`, for public scalars, from their signed digits, which are below the area: those of `v` are bytes, of width five,
and those of `u` are words of 16 bits, of width nine. The table of `Q`'s odd multiples is the window method's.

The additions are those of distinct points. If a sum's `Z` is zero, the two points were equal or opposite, which is all public,
and then the sum is a doubling or infinity.
-/

@[expose] public section

namespace VG.Impl.P384.AArch64

open VG VG.AArch64
open VG.Impl.Mont.AArch64.P384Field (tl th)
open VG.Impl.Fe58.AArch64 (T0 cnt next)

/-- The distances below the area of the digits' tables, for a digit's number plus one. -/
def QD : Nat := 4096 - 2704 + 1
def GD : Nat := 4096 - 3152 + 2

/-- A word that says whether the accumulator is a point in slots 0 to 2, or infinity. -/
def FL : Nat := 576

/-- The low byte of the digit before `T0` in `x1`, and the byte with its sign in `x2`. -/
def byteQ : List Instr :=
  [.movz .x .x3 (BitVec.ofNat 16 QD) 0, .sub .x .x3 .x0 .x3, .add .x .x3 .x3 T0, .ldrb .x1 .x3 0, .ldrb .x2 .x3 0]
def byteG : List Instr :=
  [.movz .x .x3 (BitVec.ofNat 16 GD) 0, .sub .x .x3 .x0 .x3, .add .x .x3 .x3 T0, .add .x .x3 .x3 T0, .ldrb .x1 .x3 0, .ldrb .x2 .x3 1]

/-- The offset of its entry, the one of half its magnitude, in `x1`, and whether it is negative in `x3`. -/
def mag : List Instr :=
  [.lsr .x .x3 .x2 7, .movz .x .x2 0 0, .sub .x .x2 .x2 .x3, .lsr .x .x1 .x1 1, .logic .eor .x .x1 .x1 .x2, .movz .x .x2 127 0, .logic .and .x .x1 .x1 .x2,
    .movz .x .x2 96 0, .mul .x .x1 .x1 .x2]

/-- The entry that `PA` points to in slots 10 and 11. -/
def entry : List Instr := ld2 PA tl 0 ++ ld2 PA th 48 ++ sto tl 10 ++ sto th 11

/-- `Q`'s entry, and the generator's. -/
def entQ : List Instr := [.add .x PA .x0 .x1, .addImm .x PA PA 1536] ++ entry
def entG : List Instr := [.adrSym .x2 "VG_P384_GTAB", .add .x PA .x2 .x1] ++ entry

/-- Whether the number in slot `n` is zero, in `x1`. -/
def zero (n : Nat) : List Instr := lod tl n ++ ([.movz .x .x1 0 0] : List Instr) ++ tl.map fun r => .logic .orr .x .x1 .x1 r

/-- The small number `x` in slot `n`. -/
def small (n : Nat) (x : BitVec 16) : List Instr :=
  [.movz .x .x1 x 0, .movz .x .x2 0 0, at_ PO n, .stp .x1 .x2 PO 0, .stp .x2 .x2 PO 16, .stp .x2 .x2 PO 32]

def flag (x : BitVec 16) : List Instr := [.movz .x .x1 x 0, .str .x .x1 .x0 FL]

/-- The accumulator set to the point in slots 10 and 11. -/
def first : List Instr := lod tl 10 ++ sto tl 0 ++ lod tl 11 ++ sto tl 1 ++ small 2 1 ++ flag 1

/-- The point in slots 10 and 11 added to the accumulator. -/
def addE : Prog isa :=
  .seq (.block [.ldr .x .x1 .x0 FL]) <|
  .ite (.nonzero .x .x1)
    (.seq (steps (maddS 10 11)) <| .seq (.block (zero 2)) <|
      .ite (.nonzero .x .x1) (.block []) <|
        .seq (step ⟨.sqr, 5, 4, 0⟩) <| .seq (.block (zero 5)) <|
          .ite (.nonzero .x .x1) (.block (flag 0)) (.seq (.block first) dbl1))
    (.block first)

/-- A digit: its point added, if it is not zero. -/
def digitE (byte ent : List Instr) : Prog isa :=
  .seq (.block [.umov .x T0 .v30 0]) <| .seq (.block byte) <| .ite (.nonzero .x .x1) (.seq (.block (mag ++ ent ++ negY)) addE) (.block [])

/-- A digit of each scalar. -/
def jbody : Prog isa := .seq dbl1 <| .seq (digitE byteQ entQ) <| .seq (digitE byteG entG) (.block next)

/-- `[u]G + [v]Q`: projective coordinates in slots 0 to 2. -/
def jmult : Prog isa :=
  .seq (.block (small 0 0 ++ small 1 0 ++ small 2 0 ++ flag 0 ++ cnt 385)) <| .seq (.loop jbody (.nonzero .x T0)) <| .seq (.block [.ldr .x .x1 .x0 FL]) <|
  .ite (.nonzero .x .x1) (steps [⟨.sqr, 3, 2, 0⟩, ⟨.mul, 0, 0, 2⟩, ⟨.mul, 2, 2, 3⟩]) (.block (small 0 0 ++ small 1 1 ++ small 2 0))

end VG.Impl.P384.AArch64
