module
public import Rind.Aarch64.AsmLayout
public import Rind.MontLayout
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm
namespace rind.aarch64.bn

abbrev W := BitVec 64
def bytes (i : Nat) : W := BitVec.ofNat 64 (8*i)
def ptr (a : Addr) (i : Nat) := a + bytes i
def words (m : Mem) (a : Addr) (i : Nat) : W := m.read (ptr a i) 8
def arr (a : Addr) (k : Nat) : Region := ⟨a, 8*k⟩

structure Args where
  z : Addr
  x : Addr
  y : Addr
  m : Addr
  inv : Addr
  sp : Addr
  k : Nat

def args (s : S) : Args :=
  ⟨s.vg.gpr .x0, s.vg.gpr .x1, s.vg.gpr .x2, s.vg.gpr .x3, s.vg.gpr .x4, s.vg.sp, (s.vg.gpr .x5).toNat⟩

namespace Args
variable (p : Args)
def a (s : S) := words s.vg.mem p.x
def b (s : S) := words s.vg.mem p.y
def n (s : S) := words s.vg.mem p.m
def w (s : S) : W := s.vg.mem.read p.inv 8
end Args

/-- Untouched registers and VG metadata throughout the body. -/
def Preserved (s u : S) :=
  u.vg.gpr .x25 = s.vg.gpr .x25 ∧ u.vg.gpr .x26 = s.vg.gpr .x26 ∧
  u.vg.gpr .x27 = s.vg.gpr .x27 ∧ u.vg.gpr .x28 = s.vg.gpr .x28 ∧
  u.vg.gpr .x30 = s.vg.gpr .x30 ∧ u.vg.v = s.vg.v ∧ others u.vg = others s.vg

end rind.aarch64.bn
