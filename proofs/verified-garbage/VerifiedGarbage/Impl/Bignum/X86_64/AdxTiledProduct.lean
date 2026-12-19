module

public import VerifiedGarbage.Impl.Bignum.X86_64.AdxHeader
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxCarry8
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxSquare
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxFinish8
public import VerifiedGarbage.Impl.Bignum.X86_64.AdxRect8

/-! Full raw multiplication from eight-word rectangular rows. -/

@[expose] public section

namespace VG.Impl.Bignum.X86_64.AdxTiledProduct
open VG.X86_64

def tailTest : List Instr :=
  [.mov .rax (.mem (hdr (sFn 12))), .alu .add .rax (.imm 8), .alu .cmp .rax (.mem (hdr sW))]

def tailSetup : List Instr :=
  [.mov .rbp (.mem (hdr (sFn 14))), .alu .add .rsi (.imm 64),
   .mov .rdx (.mem (hdr sW)), .shift .shl .rdx 4,
   .alu .add .rdx (.mem (hdr (sArr Public.aAcc))), .alu .add .rdx (.imm 16), .alu32 .xor .rcx (.reg .rcx)]

def tail : Prog isa := .seq (.block tailTest)
  (.ite .e (.block []) (.seq (.block tailSetup) AdxCarry8.propagate))

def rowInit : List Instr :=
  [.alu32 .xor .rax (.reg .rax), .store (hdr (sFn 14)) .rax, .store (hdr (sFn 13)) .rax]

def nextRow : List Instr :=
  [.mov .rax (.mem (hdr (sFn 12))), .alu .add .rax (.imm 8),
   .store (hdr (sFn 12)) .rax, .alu .cmp .rax (.mem (hdr sW))]

def row (a b : Nat) : Prog isa := .seq (.block rowInit)
  (.seq (AdxRect8.row a b) (.seq tail (.block nextRow)))

def rows (a b : Nat) : Prog isa :=
  .seq (.block [.alu32 .xor .rax (.reg .rax),.store (hdr (sFn 12)) .rax]) (.loop (row a b) .ne)

/-- The borrowed header is saved only after the scratch window is cleared. -/
def rawProduct (a b : Nat) : Prog isa :=
  .seq (.block (Adx.setup b)) (.seq Adx.zeroWin8
    (.seq AdxHeader.save (.seq (rows a b) AdxHeader.restore)))

/-- `rawProduct` for a caller that keeps the borrowed header words itself. -/
def rawProductBare (a b : Nat) : Prog isa :=
  .seq (.block (Adx.setup b)) (.seq Adx.zeroWin8 (.seq (rows a b) AdxHeader.clear))

/-- The reduction of the raw product in the accumulator into `o`: shared by
products and squares. -/
def redcFinish (o : Nat) : Prog isa :=
  .seq AdxRotate8.redc (.seq (.block [.mov .r10 (.mem (hdr (sArr Public.aN)))]) (Adx.finish8 o))

def montMul (o a b : Nat) : Prog isa := .seq (rawProduct a b) (redcFinish o)

/-- For sizes that pass `Adx.sizeTest`: the tiles if `w` is a multiple of 8,
and the fused ADX multiplication otherwise. -/
def alignedChoice (o a b : Nat) : Prog isa :=
  .seq (.block AdxSquare.redcTest) (.ite .e (montMul o a b) (Adx.fused o a b))

/-- The ADX Montgomery multiplication, with the tiles for multiples of 8. -/
def choice (o a b : Nat) : Prog isa :=
  .seq (.block Adx.sizeTest)
    (.ite .e (alignedChoice o a b) (X86_64.montMul Public.aN Public.aAcc Public.aTmp o a b))

end VG.Impl.Bignum.X86_64.AdxTiledProduct
