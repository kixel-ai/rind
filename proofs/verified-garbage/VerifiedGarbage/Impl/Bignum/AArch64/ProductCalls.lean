module

public import VerifiedGarbage.Impl.Bignum.AArch64.ProductEight
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightRaw
public import VerifiedGarbage.Impl.AArch64Sh

/-! # The Montgomery products' pieces, called, on AArch64

The products as emitted: what they have in common whatever their arrays (the
eight-limb reduction, a row of eight-limb products, the final subtraction and
selection, and the same for other widths) is functions. They run as
`ProductEight.multiply`, `SquareEightRaw.square`, `BlockedRedc.mm` and
`Square.montMul`, which have these pieces in place. The reduction and the rows
use the link register, and keep it in the high half of `v29`, and a product
that calls them keeps it in that of `v30`. -/

@[expose] public section
namespace VG.Impl.Bignum.AArch64.ProductCalls
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64

/-- The eight-limb reduction. -/
def redc : Prog isa := .call "vg_mont_redc8" (linked .v29 BlockedRedc.redc 1)
/-- The final subtraction and selection, four limbs at a time. -/
def finish : Prog isa := .call "vg_mont_finish4" FastFinish.code
/-- The final subtraction and selection, for any width. -/
def finishWords : Prog isa := .call "vg_mont_finish" (.seq subMod selectAcc)
/-- A square's double-width product. -/
def wideSquare : Prog isa := .call "vg_mont_square_wide" (.seq Square.cross Square.diagonal)

/-- `Public.basicMm`. -/
def basic (o a b : Nat) : Prog isa :=
 .seq (.block (bases o a b Public.aN Public.aAcc Public.aTmp))
  (.call "vg_mont_mul_words" (.seq zeroAcc (.seq rounds (.seq subMod selectAcc))))

/-- `Square.square`. -/
def square (o a : Nat) : Prog isa :=
 .seq (.block (Square.squareSetup a)) (.seq wideSquare (.seq (.call "vg_mont_square_redc" Square.redc)
  (.seq (.block (Square.finishBases o)) finishWords)))

/-- `Square.montMul`. -/
def wordsMm (o a b : Nat) : Prog isa :=
 if a = b then .seq (.block Square.guard) (.ite (.nonzero .x .x3) (square o a) (basic o a b))
 else basic o a b

/-- `BlockedRedc.square`. -/
def blockedSquare (o a : Nat) : Prog isa :=
 .seq (Square.rawSquare a) (.seq (.block (BlockedRedc.saves o))
  (.seq redc (.seq (.block (BlockedRedc.restores o ++ Square.finishBases o)) finishWords)))

/-- The guard of the eight-limb products. -/
def guard : List Instr := [ldh .x12 sW, .lsr .x .x3 .x12 4, movi .x4 7, .logic .and .x .x4 .x12 .x4]

/-- `BlockedRedc.mm`. -/
def blocked (o a b : Nat) : Prog isa :=
 if a = b ∧ o ≠ Public.aN then
  .seq (.block guard)
   (.ite (.nonzero .x .x3) (.ite (.zero .x .x4) (blockedSquare o a) (wordsMm o a b)) (wordsMm o a b))
 else wordsMm o a b

/-- The end of an eight-limb product, for the array `o`. -/
def reduce (o : Nat) : Prog isa :=
 .seq (.block (BlockedRedc.saves o))
  (.seq redc (.seq (.block (BlockedRedc.restores o ++ Square.finishBases o)) finish))

/-- `ProductEight.columns`: the pointers are in `x13` and `x1`, as a call may clobber `x16` and `x17`. -/
def row : Prog isa := .seq (.block [mov .x13 .x16, mov .x1 .x17]) (.call "vg_mont_row8"
 (linked .v29 (.seq (.block [mov .x16 .x13, mov .x17 .x1]) (countLoop .x15 ProductEight.offBlock)) 1))

/-- `ProductEight.multiply`. -/
def multiply (o a b : Nat) : Prog isa :=
 .seq (.block (Square.squareSetup a)) (.seq WideLoops.zero
 (.seq (.block (ProductEight.saves ++ [ldh .x8 (sArr a), .lsr .x .x12 .x12 3]))
 (.seq (.loop (.seq (.block (ProductEight.rowSetup a b)) (.seq row
    (.block [.addImm .x .x8 .x8 64, .subImm .x .x12 .x12 1]))) (.nonzero .x .x12))
 (.seq (.block (ProductEight.restores ++ Square.squareSetup a)) (reduce o)))))

/-- `SquareEightRaw.square`. -/
def squareEight (o a : Nat) : Prog isa :=
 .seq (.block (Square.squareSetup a)) (.seq WideLoops.zero
 (.seq (.block (ProductEight.saves ++ [ldh .x8 (sArr a), .lsr .x .x12 .x12 3]))
 (.seq (.loop (.seq (.block (SquareEightRaw.rowHead a))
    (.seq (.ite (.nonzero .x .x15) (countLoop .x15 ProductEight.offBlock) (.block []))
     (.block (SquareEightRaw.rowTail a)))) (.nonzero .x .x12))
 (.seq (.block (ProductEight.restores ++ Square.squareSetup a)) (.seq WideLoops.diagonal (reduce o))))))

/-- `SquareEightDispatch.mm`. -/
def eight (o a b : Nat) : Prog isa :=
 if a = b ∧ o ≠ Public.aN then
  .seq (.block guard)
   (.ite (.nonzero .x .x3) (.ite (.zero .x .x4) (squareEight o a) (blocked o a a)) (blocked o a a))
 else blocked o a b

/-- The products, the link register kept meanwhile. -/
def blockedMm (o a b : Nat) : Prog isa := linked .v30 (blocked o a b) 1
def eightMm (o a b : Nat) : Prog isa := linked .v30 (eight o a b) 1
def multiplyMm (o a b : Nat) : Prog isa := linked .v30 (multiply o a b) 1

end VG.Impl.Bignum.AArch64.ProductCalls
