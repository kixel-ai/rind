module
public import RindIsa.X86_64.Vpaes
public import Rind.Aes
@[expose] public section

namespace Rind.X86_64.Vpaes
open VG.X86_64

/-- One aligned row in the static checked against the object. -/
def row (i : Nat) : BitVec 128 :=
  consts.getD (2 * i + 1) 0 ++ consts.getD (2 * i) 0

/-- Sixteen simultaneous lookups, indexed by the low nibble of each byte. -/
def lookup (table v : BitVec 128) : BitVec 128 :=
  ofBytes fun i => byte table ((byte v i).extractLsb' 0 4).toNat

open rind.vale (Quad32 Algorithm roundKey nr)

/-- PSHUFB on one byte, including the zero output for a set top bit. -/
def selectByte (t : Nat) (c : BitVec 8) : BitVec 8 :=
  if c.msb then 0 else rind.vale.byte (row t) (c.extractLsb' 0 4).toNat

/-- Change basis with two adjacent rows. -/
def changeByte (t : Nat) (b : BitVec 8) : BitVec 8 :=
  selectByte (t + 1) (b >>> 4) ^^^ selectByte t (b &&& 15)

/-- Encode a block in the basis used for forward rounds and key expansion. -/
def encode (v : Quad32) : Quad32 := rind.vale.ofBytes fun i => changeByte 3 (rind.vale.byte v i)

/-- Decryption undoes the affine part before inversion. The input
operands include the offset that the decryption keys supply. -/
def inverseBasis (v : Quad32) : Quad32 :=
  rind.vale.ofBytes fun i => changeByte 37 (rind.vale.byte v i ^^^ 0x63)

/-- Rotate each column up one byte. -/
def spin (v : Quad32) : Quad32 := XBinOp.eval .pshufb v (row 11)

/-- The three other rows of the column, including the affine offset. -/
def forwardKey (v : Quad32) : Quad32 :=
  let w := spin (v ^^^ row 24)
  w ^^^ spin w ^^^ spin (spin w)

/-- The inverse round key before XORing the last high-nibble table. -/
def partialKey (v : Quad32) : Quad32 :=
  let step (i : Nat) (acc : Quad32) :=
    lookup (row (i + 1)) (v >>> 4) ^^^ (lookup (row i) v ^^^ acc)
  let first := lookup (row 30) (v >>> 4) ^^^ lookup (row 29) v
  lookup (row 35) v ^^^ spin (step 33 (spin (step 31 (spin first))))

/-- The four pairs of decryption key tables, interleaved with row rotations. -/
def backwardKey (v : Quad32) : Quad32 :=
  lookup (row 36) (v >>> 4) ^^^ partialKey v

/-- Byte displacement of one of the four ShiftRows powers. -/
def shiftIndex (j : Nat) := BitVec.ofNat 64 (16 * j)

/-- The ShiftRows power applied just before the store. -/
def permute (j : Nat) (v : Quad32) := XBinOp.eval .pshufb v (row (19 + j))

/-- The inverse ShiftRows power, reduced modulo four. -/
def opposite (j : Nat) := (4 - j) % 4

/-- Last key written by the forward schedule, in the output basis. -/
def outputKey (j : Nat) (k : Quad32) : Quad32 :=
  let u := permute j (encode k) ^^^ row 24
  lookup (row 26) (u >>> 4) ^^^ lookup (row 25) u

/-- The encryption schedule rotates the layout backward with each store. -/
def encKey (alg : Algorithm) (key : List (BitVec 32)) (i : Nat) : Quad32 :=
  let k := roundKey alg key i
  let j := opposite (i % 4)
  if i = 0 then encode k else if i = nr alg then outputKey j k
  else permute j (forwardKey (encode k))

/-- The last store of the decryption schedule becomes the first load. -/
def decKey (alg : Algorithm) (key : List (BitVec 32)) (i : Nat) : Quad32 :=
  let k := roundKey alg key (nr alg - i)
  if i = 0 then inverseBasis k else if i = nr alg then permute (i % 4) k
  else permute (i % 4) (backwardKey (encode k))

end Rind.X86_64.Vpaes
