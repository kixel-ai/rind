module
import all Rind.X86_64.Abi.Keccak
import Rind.X86_64.Boundary
import all Rind.X86_64.KeccakLanesProof
import all Rind.X86_64.KeccakPermuteCt
import all Rind.X86_64.KeccakPermuteProof
import all Rind.X86_64.KeccakWordsProof
import Rind.X86_64.SysVProof

theorem rind.x86_64.keccak_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.KeccakLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

-- The Keccak blocks' timing depends on their two pointers, and the AVX2 rounds' on RSP too.
namespace rind.x86_64.keccakLanes
open VG
theorem permute_constant_time : ConstantTime asm.I keccakPermute.Pre keccakPermute.Public
    (registered_program% "rind::low::x86_64::sha3_keccak4x_avx2::permute") := keccakPermute.permute_correct.2.1
theorem permute4_constant_time : ConstantTime asm.I (PermutePre 800) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::permute4") := permute4_correct.2.1
theorem permute8_constant_time : ConstantTime asm.I (PermutePre 1600) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::permute8") := permute8_correct.2.1
theorem absorb8_constant_time : ConstantTime asm.I (PermutePre 1088) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::absorb8") := absorb8_correct.2.1
theorem digests4_constant_time : ConstantTime asm.I (Pre 800 128) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::digests4") := digests4_correct.2.1
theorem digests8_constant_time : ConstantTime asm.I (Pre 1088 256) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::digests8") := digests8_correct.2.1
theorem interleave_constant_time : ConstantTime asm.I (Pre 1600 1600) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::interleave") := interleave_correct.2.1
theorem deinterleave_constant_time : ConstantTime asm.I (Pre 1600 1600) Public
    (registered_program% "rind::low::x86_64::sha3_keccak_lanes::deinterleave") := deinterleave_correct.2.1
end rind.x86_64.keccakLanes

#check_spec_boundary rind.x86_64.sysv_x86_64_call.keccak using rind.x86_64.keccak_possible
  timed [rind.x86_64.keccakLanes.permute_constant_time, rind.x86_64.keccakLanes.permute4_constant_time,
    rind.x86_64.keccakLanes.permute8_constant_time, rind.x86_64.keccakLanes.absorb8_constant_time,
    rind.x86_64.keccakLanes.digests4_constant_time, rind.x86_64.keccakLanes.digests8_constant_time,
    rind.x86_64.keccakLanes.interleave_constant_time, rind.x86_64.keccakLanes.deinterleave_constant_time]
#check_spec_boundary rind.x86_64.keccakLanes.permute4_correct
#check_spec_boundary rind.x86_64.keccakLanes.permute8_correct
#check_spec_boundary rind.x86_64.keccakLanes.absorb8_correct
#check_spec_boundary rind.x86_64.keccakLanes.digests4_correct
#check_spec_boundary rind.x86_64.keccakLanes.digests8_correct
#check_spec_boundary rind.x86_64.keccakLanes.interleave_correct
#check_spec_boundary rind.x86_64.keccakLanes.deinterleave_correct
#check_spec_boundary rind.x86_64.keccakPermute.constant_time
#check_spec_boundary rind.x86_64.keccakPermute.permute_correct
