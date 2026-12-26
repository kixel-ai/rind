module
import all Rind.X86_64.Abi.Sha1
import Rind.X86_64.Boundary
import all Rind.X86_64.Sha1Proof
import Rind.X86_64.SysVProof

theorem rind.x86_64.sha1_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.Sha1Linked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- SHA-1's timing depends on its pointers, the block count and RSP.
theorem rind.x86_64.sha1.nohw_constant_time : VG.ConstantTime asm.I Pre Pub
    (registered_program% "rind::low::x86_64::sha1::sha1_block_data_order_nohw") := correct.2.1

#check_spec_boundary rind.x86_64.sysv_x86_64_call.sha1 using rind.x86_64.sha1_possible
  timed [rind.x86_64.sha1.nohw_constant_time]
#check_spec_boundary rind.x86_64.sha1.correct
