module
public import Rind.X86_64.MontLayout
public import RindIsa.X86_64.Power5
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x

namespace rind.x86_64.powerx5

/-- The width, `num`, which the routine reads as 32 bits. -/
def width (s : S) : Nat := (s.vg.gpr .r9).toNat % 2 ^ 32

/-- The bytes below the stack pointer the routine may use, for `k` words: its pushes, a call's return address,
and its callees' frame of `2k + 9` words or `k + 43`, which it places up to `40k + 687` bytes lower, 64-byte
aligned, so that it does not share `rp`'s offset in a page. -/
def frameLen (k : Nat) : Nat := 40 * k + 760

/-- `len` bytes at `p`, without wrapping, apart from the frame, the return address, and the stack argument,
`[sp0 - frameLen k, sp0 + 16)`. -/
def OffFrame (p : Addr) (len : Nat) (sp0 : Addr) (k : Nat) : Prop :=
  p.toNat + len ≤ 2 ^ 64 ∧ (p.toNat + len ≤ sp0.toNat - frameLen k ∨ sp0.toNat + 16 ≤ p.toNat)

/-- The address of the masks' increments, the static `mulx4x_internal` reads. -/
abbrev incAddr (s : S) : Addr := s.vg.syms Rind.X86_64.Mulx4xInternal.incName

/-- The table's entry `p`: word `i` of `32k` interleaved. -/
def entry (M : Mem) (tp : Addr) (p i : Nat) : BitVec 64 := M.readW (wa tp (32 * i + p)) 64

/-- The table's entry to multiply by, the stack argument, a 32-bit integer. -/
def power (s : S) : Nat := (s.vg.mem.readW (s.vg.gpr .rsp + 8) 32).toNat

end rind.x86_64.powerx5
