module
public import Rind.AssemblyAxiom
public import Rind.Abi
public import Rind.X86_64.FunsExternal
public import Rind.Spec
public import Rind.X86_64.AsmLayout
@[expose] public section

open Aeneas Aeneas.Std VG VG.X86_64 Rind.AssemblyAxiom

namespace rind.x86_64.compare

/-- The register operands come from the Rust wrapper. Its two native-endian
words per block are little-endian on both byte-checked targets. The result is
read only as zero or not: a 32-bit `usize` could not equal every register, so
equating them would make the call's rule prove `usize` has 64 bits. -/
def fixedBinding (a₀ a₁ b₀ b₁ out : Reg) (a b : Std.Array U8 16#usize) (s s' : asm.S)
    (r : Usize) : Binding :=
  { entry := []
    frame := [∀ i, i ∉ [a₀, a₁] → s'.vg.gpr i = s.vg.gpr i,
      asm.others s'.vg = asm.others s.vg, s'.vg.wr = s.vg.wr, s'.vg.xmm = s.vg.xmm,
      s'.lo = s.lo, s'.vg.mem = s.vg.mem, s'.k = s.k]
    reads := [
      ⟨Nat, (s.vg.gpr .rax).toNat, (s.vg.gpr a₀).toNat, spec.leNat (a.val.take 8)⟩,
      ⟨Nat, (s.vg.gpr .rcx).toNat, (s.vg.gpr a₁).toNat, spec.leNat (a.val.drop 8)⟩,
      ⟨Nat, (s.vg.gpr .rdx).toNat, (s.vg.gpr b₀).toNat, spec.leNat (b.val.take 8)⟩,
      ⟨Nat, (s.vg.gpr .r8).toNat, (s.vg.gpr b₁).toNat, spec.leNat (b.val.drop 8)⟩,
      ⟨Prop, (s'.vg.gpr .rax).toNat = 0, (s'.vg.gpr out).toNat = 0, r.val = 0⟩]
    premises := []
    pub := [] }

end rind.x86_64.compare
