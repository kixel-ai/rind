module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.MlDsa.AssemblyExternal
public import Rind.Aarch64.MlDsaAccLayout
@[expose] public section

open Aeneas Aeneas.Std VG VG.AArch64 Rind.AssemblyAxiom
open rind.aarch64.mldsa

namespace rind.aarch64.acc

abbrev Coeffs := Std.Array I32 256#usize
abbrev Rows (n : Usize) := Std.Array low.generic.mldsa_poly.MldsaPoly n

def call4 (c : Coeffs) (a b : Rows 4#usize) := low.aarch64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 c a b
def call5 (c : Coeffs) (a b : Rows 5#usize) := low.aarch64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 c a b
def call7 (c : Coeffs) (a b : Rows 7#usize) := low.aarch64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 c a b

/-- Each row is 1024 bytes, a multiple of MldsaPoly's 32-byte alignment. -/
def word {n : Usize} (p : Rows n) (i : Nat) := ((p.val[i / 256]!).val[i % 256]!).val

/-- Only c is exclusive. The two row pointers may even be identical. -/
def binding (cReg aReg bReg : Reg) (vectors : List VReg) (n : Usize) (_c : Coeffs) (a b : Rows n) (s u : asm.S)
    (r : Coeffs) : Binding :=
  let c : Region := ⟨s.vg.gpr cReg, 1024⟩
  let x : Region := ⟨s.vg.gpr aReg, 1024*n.val⟩
  let y : Region := ⟨s.vg.gpr bReg, 1024*n.val⟩
  { rows := some n.val
    entry := [s.vg.rd = [x, y], s.vg.wr = [c], x.Disjoint c, y.Disjoint c]
    frame := [∀ i, i ∉ [cReg, aReg, bReg, .x3] → u.vg.gpr i = s.vg.gpr i,
      ∀ i, i ∉ vectors → u.vg.v i = s.vg.v i, u.vg.sp = s.vg.sp,
      asm.others u.vg = asm.others s.vg, u.x29 = s.x29,
      ∀ x, ¬ c.Contains x 1 → u.vg.mem x = s.vg.mem x]
    reads := [
      ⟨Nat → Int, input s .x1, coeff s.vg.mem (s.vg.gpr aReg), word a⟩,
      ⟨Nat → Int, input s .x2, coeff s.vg.mem (s.vg.gpr bReg), word b⟩,
      ⟨Nat → Int, coeff u.vg.mem (s.vg.gpr .x0), coeff u.vg.mem (s.vg.gpr cReg), fun i => (r.val[i]!).val⟩]
    premises := []
    pub := [⟨_, s.vg.gpr cReg⟩, ⟨_, s.vg.gpr aReg⟩, ⟨_, s.vg.gpr bReg⟩, ⟨_, s.vg.sp⟩] }

end rind.aarch64.acc
