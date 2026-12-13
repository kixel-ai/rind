module
public import Rind.AssemblyAxiom
public import Rind.Aarch64.FunsExternal
public import Rind.Aarch64.CompareAsm
public import Rind.Spec
@[expose] public section

open Aeneas Aeneas.Std VG VG.AArch64 Rind.AssemblyAxiom

namespace rind.aarch64.compare

/-- The register operands come from the Rust wrapper. Its two native-endian
words per block are little-endian on both byte-checked targets. -/
def fixedBinding (a₀ a₁ b₀ b₁ out : Reg) (a b : Std.Array U8 16#usize) (s s' : asm.S)
    (r : Usize) : Binding :=
  { entry := []
    frame := [∀ i, i ∉ ([] : List VReg) → s'.vg.v i = s.vg.v i,
      ∀ i, i ∉ [a₀, a₁] → s'.vg.gpr i = s.vg.gpr i,
      registers.others s'.vg = registers.others s.vg, s'.x29 = s.x29]
    reads := [
      ⟨Nat, (s.vg.gpr .x0).toNat, (s.vg.gpr a₀).toNat, spec.leNat (a.val.take 8)⟩,
      ⟨Nat, (s.vg.gpr .x1).toNat, (s.vg.gpr a₁).toNat, spec.leNat (a.val.drop 8)⟩,
      ⟨Nat, (s.vg.gpr .x2).toNat, (s.vg.gpr b₀).toNat, spec.leNat (b.val.take 8)⟩,
      ⟨Nat, (s.vg.gpr .x3).toNat, (s.vg.gpr b₁).toNat, spec.leNat (b.val.drop 8)⟩,
      ⟨Nat, (s'.vg.gpr .x0).toNat, (s'.vg.gpr out).toNat, r.val⟩]
    premises := []
    pub := [] }

/-- The two borrows allow the same prefix length, even when they alias.
`Post.bound` proves that returning x3 as a u8 loses no bits. -/
def bytesBinding (left right len acc out : Reg) (a b : Slice U8) (s s' : asm.S) (r : U8) : Binding :=
  let n := (s.vg.gpr len).toNat
  let k := min a.length b.length
  { entry := [s.vg.rd = [⟨s.vg.gpr left, n⟩, ⟨s.vg.gpr right, n⟩], s.vg.wr = [], s.vg.gpr acc = 0]
    frame := [∀ i, i ∉ [left, right, len, acc, .x4, .x5] → s'.vg.gpr i = s.vg.gpr i,
      ∀ i, i ∉ ([] : List VReg) → s'.vg.v i = s.vg.v i,
      s'.vg.sp = s.vg.sp, asm.others s'.vg = asm.others s.vg, s'.x29 = s.x29, s'.vg.mem = s.vg.mem,
      (s'.vg.gpr out).toNat < 256]
    reads := [
      ⟨List VG.Byte, prefixAt s .x0 (count s), prefixAt s left n, (a.val.take k).map (·.bv)⟩,
      ⟨List VG.Byte, prefixAt s .x1 (count s), prefixAt s right n, (b.val.take k).map (·.bv)⟩,
      ⟨Nat, (s'.vg.gpr .x3).toNat % 256, (s'.vg.gpr out).toNat % 256, r.val⟩]
    premises := []
    pub := [⟨_, s.vg.gpr left⟩, ⟨_, s.vg.gpr right⟩, ⟨_, s.vg.gpr len⟩] }

end rind.aarch64.compare
