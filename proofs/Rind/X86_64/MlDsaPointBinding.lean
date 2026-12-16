module
public import Rind.AssemblyAxiom
public import Rind.X86_64.MlDsa.AssemblyExternal
public import Rind.X86_64.MlDsaPointAsm
public import Rind.X86_64.MlDsaTables
@[expose] public section

open Aeneas Aeneas.Std VG VG.X86_64 Rind.AssemblyAxiom
open rind.x86_64.mldsa

namespace rind.x86_64.point

abbrev Coeffs := Std.Array I32 256#usize
abbrev Rows (n : Usize) := Std.Array low.generic.mldsa_poly.MldsaPoly n

def call1 (c a b : Coeffs) (qdata : Std.Array I32 16#usize) :=
  low.x86_64.mldsa_pointwise.mldsa_pointwise c a b qdata
def call4 (c : Coeffs) (a b : Rows 4#usize) (qdata : Std.Array I32 624#usize) :=
  low.x86_64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 c a b qdata
def call5 (c : Coeffs) (a b : Rows 5#usize) (qdata : Std.Array I32 624#usize) :=
  low.x86_64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 c a b qdata
def call7 (c : Coeffs) (a b : Rows 7#usize) (qdata : Std.Array I32 624#usize) :=
  low.x86_64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 c a b qdata

def word {n : Usize} (p : Rows n) (i : Nat) := ((p.val[i / 256]!).val[i % 256]!).val

/-- Each register points at a 32-byte aligned borrow. Only the output
is exclusive. RCX is preserved even though the wrapper allows a clobber. -/
def binding (cReg aReg bReg qReg : Reg) (n : Nat) (a b : Nat → Int) (q : List (BitVec 32))
    (s u : asm.S) (r : Coeffs) : Binding :=
  let c : Region := ⟨s.vg.gpr cReg, 1024⟩
  let x := src s aReg n
  let y := src s bReg n
  let t : Region := ⟨s.vg.gpr qReg, 64⟩
  { entry := [s.vg.rd = [x, y, t], s.vg.wr = [c], x.Disjoint c, y.Disjoint c, t.Disjoint c,
      (s.vg.gpr cReg).toNat % 32 = 0, (s.vg.gpr aReg).toNat % 32 = 0,
      (s.vg.gpr bReg).toNat % 32 = 0, (s.vg.gpr qReg).toNat % 32 = 0]
    frame := [∀ i, i ∉ [.rax, cReg, aReg, bReg] → u.vg.gpr i = s.vg.gpr i,
      other u = other s, u.vg.rd = s.vg.rd, u.vg.wr = s.vg.wr,
      ∀ x, ¬ c.Contains x 1 → u.vg.mem x = s.vg.mem x]
    reads := [
      ⟨_, input s .rsi, coeff s.vg.mem (s.vg.gpr aReg), a⟩,
      ⟨_, input s .rdx, coeff s.vg.mem (s.vg.gpr bReg), b⟩,
      ⟨_, words s.vg.mem (s.vg.gpr .rcx), words s.vg.mem (s.vg.gpr qReg), q⟩,
      ⟨Nat → Int, coeff u.vg.mem (s.vg.gpr .rdi), coeff u.vg.mem (s.vg.gpr cReg), fun i => (r.val[i]!).val⟩]
    premises := []
    pub := [⟨_, s.vg.gpr cReg⟩, ⟨_, s.vg.gpr aReg⟩, ⟨_, s.vg.gpr bReg⟩, ⟨_, s.vg.gpr qReg⟩] }

def accBinding (cReg aReg bReg qReg : Reg) (n : Usize) (_c : Coeffs) (a b : Rows n)
    (qdata : Std.Array I32 624#usize) :=
  binding cReg aReg bReg qReg n.val (word a) (word b) ((qdata.val.take 16).map (·.bv))

def pointBinding (cReg aReg bReg qReg : Reg) (_c a b : Coeffs) (qdata : Std.Array I32 16#usize) :=
  binding cReg aReg bReg qReg 1 (fun i => (a.val[i]!).val) (fun i => (b.val[i]!).val) (qdata.val.map (·.bv))

/-- The two table prefixes printed by rind-asm are exactly the words read
by the proofs and the tables extracted from s2n-bignum. -/
theorem registered_tables :
    (Rind.X86_64.inlineStatics.any fun t => t.staticPath == "rind_low::low::x86_64::mldsa::POINTWISE_QDATA" &&
      t.words == qwords 1) = true ∧
    (Rind.X86_64.inlineStatics.any fun t => t.staticPath == "rind_low::low::x86_64::mldsa::qdata::QDATA" &&
      t.words == qwords 4) = true ∧
    qwords 1 = MlDsaTables.pointwiseConsts.map (BitVec.ofInt 32) ∧
    qwords 4 = MlDsaTables.pointwiseAccConsts.map (BitVec.ofInt 32) := by
  decide +kernel

end rind.x86_64.point
