module
import all Rind.X86_64.Abi.Sha256x8
import Rind.X86_64.Boundary
import all Rind.X86_64.Sha256x8Ct
import all Rind.X86_64.Sha256x8Proof
import all Rind.X86_64.Sha2Proof
import Rind.X86_64.SysVProof

theorem rind.x86_64.sha256x8_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.Sha256x8Linked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- The eight lanes' timing depends on their pointers and RSP.
theorem rind.x86_64.sha256x8.compress_constant_time : VG.ConstantTime asm.I Pre Public
    (registered_program% "rind::low::x86_64::sha256x8::compress") := compress_correct.2.1

#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha256x8 using rind.x86_64.sha256x8_possible
  timed [rind.x86_64.sha256x8.compress_constant_time]
#check_spec_boundary rind.x86_64.sha2asm.correct
#check_spec_boundary rind.x86_64.sha256x8.constant_time
#check_spec_boundary rind.x86_64.sha256x8.compress_correct
