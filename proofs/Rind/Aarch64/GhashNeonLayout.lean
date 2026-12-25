module
public import Rind.Aarch64.AsmLayout
public import Aeneas
public import Rind.Vale
public import RindIsa.AArch64.GhashNeon
@[expose] public section

/-! What both GHASHes' proofs read of a Rust call. -/

open Aeneas Aeneas.Std VG VG.AArch64 rind.aarch64.asm rind.vale

namespace rind.aarch64.ghashNeon

/-- Two little-endian words as one 16-byte load. -/
def pair (w : Std.Array U64 2#usize) : BitVec 128 := w.val[1]!.bv ++ w.val[0]!.bv

/-- The two masks which split off products of wrapped byte indices. -/
def mask12 : BitVec 128 := 0x00000000ffffffff0000ffffffffffff
def mask34 : BitVec 128 := 0x0000000000000000000000000000ffff

/-- The only accesses are the load of H and the store of the table entry. -/
def InitPre (s : S) : Prop :=
  InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16 ∧ InRegions s.vg.wr (s.vg.gpr .x0) 16

/-- The accumulator and each input block are in network order in memory. -/
def readBE (m : Mem) (a : Addr) := reverseBytesQuad32 (m.read a 16)

/-- The blocks starting at a are readable and have values xs in GHASH order. -/
def Input (rs : List Region) (m : Mem) : Addr → List (BitVec 128) → Prop
  | _, [] => True
  | a, x :: xs => InRegions rs a 16 ∧ readBE m a = x ∧ Input rs m (a + 16) xs

end rind.aarch64.ghashNeon
