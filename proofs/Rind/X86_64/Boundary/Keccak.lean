module
import all Rind.X86_64.Abi.Keccak
import Rind.X86_64.Boundary
import all Rind.X86_64.KeccakLanesProof
import all Rind.X86_64.KeccakWordsProof
import Rind.X86_64.SysVProof

theorem rind.x86_64.keccak_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.KeccakLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- The Keccak blocks' timing depends on their two pointers.
namespace rind.x86_64.keccakLanes
open VG
theorem permute8_constant_time : ConstantTime asm.I PermutePre Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::permute8") := permute8_correct.2.1
theorem interleave_constant_time : ConstantTime asm.I (Pre 1600 1600) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::interleave") := interleave_correct.2.1
theorem deinterleave_constant_time : ConstantTime asm.I (Pre 1600 1600) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::deinterleave") := deinterleave_correct.2.1
end rind.x86_64.keccakLanes

#check_spec_boundary rind.x86_64.sysv_x86_64_call.keccak using rind.x86_64.keccak_possible
  timed [rind.x86_64.keccakLanes.permute8_constant_time, rind.x86_64.keccakLanes.interleave_constant_time,
    rind.x86_64.keccakLanes.deinterleave_constant_time]
#check_spec_boundary rind.x86_64.keccakLanes.permute8_correct
#check_spec_boundary rind.x86_64.keccakLanes.interleave_correct
#check_spec_boundary rind.x86_64.keccakLanes.deinterleave_correct
