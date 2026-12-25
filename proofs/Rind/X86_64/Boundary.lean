module
public import Rind.CallBoundary
public import Rind.X86_64.SysV
public meta import Rind.CallBoundary
@[expose] public section

/-! What the boundary checks in `Rind.X86_64.Boundary.*` share. Each calling
rule there names the theorem that its calls are possible, or has a line in
`Rind.CallBoundary`'s `exemptions`. -/

instance : rind.abi.Represents _ (VG.Exec rind.x86_64.asm.I) := ⟨fun _ _ => True⟩

/-- What builds this target's described calls. -/
meta def rind.x86_64.callModels : List rind.CallModel :=
  [⟨``sysv.CallDesc.call, ``VG.ConstantTime, 3⟩, ⟨``sysv.CallDesc.usize, ``VG.ConstantTime, 3⟩]
