module

public import VerifiedGarbage.Impl.Bignum.AArch64.WindowRaw
public import VerifiedGarbage.Impl.Bignum.AArch64.WindowLazy

@[expose] public section
namespace VG.Impl.Bignum.AArch64.WindowArithmetic
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64

/-- The reduction `r`, then the final subtraction, `f` where it is complete. -/
def reduce (o : Nat) (lazy : Bool) (r : Prog isa := BlockedRedc.redc) (f : Prog isa := FastFinish.code) : Prog isa :=
 .seq r (.seq (.block (Square.finishBases o))
   (if lazy then WindowLazy.code else f))

def square (a : Nat) (r : Prog isa := BlockedRedc.redc) (f : Prog isa := FastFinish.code) : Prog isa := .seq (WindowRaw.square a) (reduce a true r f)
def product (o a b : Nat) (r : Prog isa := BlockedRedc.redc) (f : Prog isa := FastFinish.code) : Prog isa :=
 .seq (WindowRaw.product a b) (reduce o false r f)

end VG.Impl.Bignum.AArch64.WindowArithmetic
