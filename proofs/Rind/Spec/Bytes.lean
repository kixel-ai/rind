module
public import Aeneas
public import Mathlib.Data.Nat.Digits.Defs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.spec

/-- The number that little-endian bytes encode. -/
def leNat (bytes : List U8) : Nat :=
  Nat.ofDigits 256 (bytes.map (·.val))

/-- The number that big-endian bytes encode. -/
def beNat (bytes : List U8) : Nat :=
  leNat bytes.reverse

/-- The number that little-endian 64-bit limbs encode: HOL Light's
`bignum_from_memory`. -/
def wordsNat (words : List U64) : Nat :=
  Nat.ofDigits (2 ^ 64) (words.map (·.val))

/-- The number that little-endian 32-bit words encode, as a 32-bit target
reads a run of them. -/
def words32Nat (words : List U32) : Nat :=
  Nat.ofDigits (2 ^ 32) (words.map (·.val))

/-- HOL Light's `bytes(p,4*num)` on a little-endian slice of 64-bit words:
its first `num` 32-bit limbs, as a 32-bit target reads them. -/
def readLimbs (v : List U64) (num : Nat) : Nat :=
  Nat.ofDigits (2 ^ 32) (v.flatMap fun w => [w.val % 2 ^ 32, w.val / 2 ^ 32]) % 2 ^ (32 * num)

/-- The two coordinates at `xy` as HOL Light's `bignum_pair_from_memory (xy,4)`
reads them. -/
def pairNat (xy : List U64) : Nat × Nat :=
  (wordsNat (xy.take 4), wordsNat ((xy.drop 4).take 4))

/-- The three coordinates at `xyz` as HOL Light's
`bignum_triple_from_memory (xyz,4)` reads them. -/
def tripleNat (xyz : List U64) : Nat × Nat × Nat :=
  (wordsNat (xyz.take 4), wordsNat ((xyz.drop 4).take 4), wordsNat ((xyz.drop 8).take 4))

end rind.spec
