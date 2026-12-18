module
public import Rind.AssemblyAxiom
public import Rind.Abi
public import Rind.Aarch64.FunsExternal
public import Rind.Aarch64.MixLayout
@[expose] public section

open Aeneas Aeneas.Std VG VG.AArch64 Rind.AssemblyAxiom Rind.AArch64.MixAdd

namespace rind.aarch64.mix

def p256Call (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :=
  low.aarch64.p256_montjmixadd.p256_montjmixadd p3 p1 p2

def p384Call (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :=
  low.aarch64.p384_montjmixadd.p384_montjmixadd p3 p1 p2

/-- Two adjacent little-endian limbs per LDP. Both inputs have even length. -/
def pairs : List U64 → List Pair
  | x :: y :: xs => (x.bv, y.bv) :: pairs xs
  | _ => []

/-- Rust supplies two readable arrays and a writable one, disjoint from the
inline block's private stack. P-384 also declares x20–x26 clobbered, but
the block restores them along with x19. -/
def binding (c : Curve) (n m : Usize) (dst jac aff : Reg) (clobbers : List Reg)
    (_p3 p1 : Std.Array U64 n)
    (p2 : Std.Array U64 m) (s u : asm.S) (r : Std.Array U64 n) : Binding :=
  let stack : Region := ⟨s.vg.sp - BitVec.ofNat 64 (size c), size c⟩
  let a : Args := ⟨s.vg.gpr dst, s.vg.gpr jac, s.vg.gpr aff, stack.base⟩
  { entry := [s.vg.rd = [⟨a.jac, 8*n.val⟩, ⟨a.aff, 8*m.val⟩],
      s.vg.wr = [⟨a.dst, 8*n.val⟩, stack],
      ∀ k, k ≠ .tmp → (region c a k).Disjoint stack, s.vg.sp.toNat % 16 = 0]
    frame := [∀ i, i ∉ clobbers → u.vg.gpr i = s.vg.gpr i,
      ∀ i, i ∉ ([] : List VReg) → u.vg.v i = s.vg.v i,
      u.vg.sp = s.vg.sp, asm.others u.vg = asm.others s.vg, u.x29 = s.x29,
      ∀ b, ¬ (⟨a.dst, 8*n.val⟩ : Region).Contains b 1 → ¬ stack.Contains b 1 → u.vg.mem b = s.vg.mem b]
    reads := [
      ⟨List Pair, observe s.vg.mem (s.vg.gpr .x1) 0 (3*c.width), observe s.vg.mem a.jac 0 (n.val/2),
        pairs p1.val⟩,
      ⟨List Pair, observe s.vg.mem (s.vg.gpr .x2) 0 c.width, observe s.vg.mem a.aff 0 (m.val/4),
        pairs (p2.val.take (m.val/2))⟩,
      ⟨List Addr, limbs u.vg.mem (s.vg.gpr .x0) (2*c.width) c.width, limbs u.vg.mem a.dst (n.val/3) (n.val/6),
        ((r.val.drop m.val).take (m.val/2)).map (·.bv)⟩]
    premises := []
    pub := [⟨_, a.dst⟩, ⟨_, a.jac⟩, ⟨_, a.aff⟩, ⟨_, s.vg.sp⟩] }

end rind.aarch64.mix
