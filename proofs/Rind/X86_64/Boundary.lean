module
public import Rind.CallBoundary
public import Rind.X86_64.SysV
@[expose] public section

/-! What the boundary checks in `Rind.X86_64.Boundary.*` share. Each calling
rule there names the theorem that its calls are possible, or has a line in
`Rind.CallBoundary`'s `exemptions`. -/

instance : rind.abi.Represents (VG.Exec rind.x86_64.asm.I) := ⟨fun _ _ => True⟩
instance : rind.abi.Represents (VG.Exec VG.X86_64.isa) := ⟨fun _ _ => True⟩

-- What builds this target's described calls.
instance : rind.abi.CallModel @rind.x86_64.sysv.CallDesc.call @VG.ConstantTime 3 := ⟨⟩
instance : rind.abi.CallModel @rind.x86_64.sysv.CallDesc.u128 @VG.ConstantTime 3 := ⟨⟩
instance : rind.abi.CallModel @rind.x86_64.sysv.CallDesc.usize @VG.ConstantTime 3 := ⟨⟩
instance : rind.abi.CallModel @rind.x86_64.sysv.CallDesc.callWith @VG.ConstantTime 3 := ⟨⟩
instance : rind.abi.CallModel @rind.x86_64.sysv.CallDesc.vg @VG.ConstantTime 3 := ⟨⟩
instance : rind.abi.CallModel @rind.x86_64.sysv.CallDesc.vg7 @VG.ConstantTime 3 := ⟨⟩
