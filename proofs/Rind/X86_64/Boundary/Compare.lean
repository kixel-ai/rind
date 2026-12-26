module
import all Rind.X86_64.Abi.Compare
import Rind.X86_64.Boundary
import all Rind.X86_64.CompareAsm
import Rind.X86_64.SysVProof

theorem rind.x86_64.compare_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.CompareLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.usize_possible).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- Comparing 16 bytes, all in registers, has one trace.
theorem rind.x86_64.compare.ct_compare_16_constant_time : VG.ConstantTime asm.I FixedPre (fun _ _ => True)
    (registered_program% "rind::low::x86_64::cpu::ct_compare_16") := ct_compare_16_correct.2.1

#check_spec_boundary rind.x86_64.sysv_x86_64_call.compare using rind.x86_64.compare_possible
  timed [rind.x86_64.compare.ct_compare_16_constant_time]
