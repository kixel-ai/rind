module
@[expose] public section

/-! Byte operations available with just the toolchain. `Rind.ExecBytes`
checks the equations against Aeneas and Mathlib in the proof workspace. -/

namespace rind.exec

abbrev Byte := BitVec 8

/-- Interpret the first byte as the least significant digit. -/
def digits (b : Nat) : List Nat → Nat
  | [] => 0
  | h :: t => h + b * digits b t

/-- Apply a function n times, starting at x. -/
def iterate (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterate f n (f x)

end rind.exec

namespace BitVec

/-- Split into low bytes first, zero-extending a partial high byte. -/
def bytesLE {w : Nat} (b : BitVec w) : List (BitVec 8) :=
  if w > 0 then
    b.setWidth 8 :: bytesLE ((b >>> 8).setWidth (w - 8))
  else []

/-- Split into high bytes first. -/
def bytesBE {w : Nat} (b : BitVec w) := b.bytesLE.reverse

/-- Pack bytes starting with the least significant. -/
def packLE (l : List (BitVec 8)) : BitVec (8 * l.length) :=
  match l with
  | [] => BitVec.ofNat _ 0
  | b :: l =>
    b.setWidth (8 * (b :: l).length) ||| ((packLE l).setWidth (8 * (b :: l).length) <<< 8)

/-- Pack bytes starting with the most significant. -/
def packBE (l : List (BitVec 8)) : BitVec (8 * l.length) :=
  (packLE l.reverse).cast (by simp)

end BitVec
