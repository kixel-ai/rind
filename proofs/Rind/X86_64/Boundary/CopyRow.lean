module
import all Rind.X86_64.Abi.CopyRow
import Rind.X86_64.Boundary
import all Rind.X86_64.CopyRow
import Rind.X86_64.SysVProof

theorem rind.x86_64.copyRow_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.CopyRowLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

#check_spec_boundary rind.x86_64.sysv_x86_64_call.copyrow using rind.x86_64.copyRow_possible
  timed [Rind.X86_64.CopyRow.constantTime]
