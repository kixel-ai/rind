module
import all Rind.X86_64.Abi.Argon2
import all Rind.X86_64.Abi.Argon2Avx512
import all Rind.X86_64.Argon2Avx2Asm
import all Rind.X86_64.Argon2Avx2Correct
import all Rind.X86_64.Argon2Avx512Asm
import all Rind.X86_64.Argon2Avx512Correct
import all Rind.X86_64.Argon2Ssse3Asm
import all Rind.X86_64.Argon2Ssse3Correct
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof

theorem rind.x86_64.argon2avx512_possible {α} {c : rind.abi.Call rind.x86_64.asm.I α} :
    rind.x86_64.Argon2Avx512Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.x86_64.sysv.possible _).imp (Exists.imp fun _ s => ⟨s, trivial⟩) fun h s u _ _ => h s u

theorem rind.x86_64.argon2avx512asm.compress_constant_time : VG.ConstantTime asm.I (fun _ => True) Public
    (registered_program% "rind::low::x86_64::argon2_avx512::compress_avx512_asm") := constant_time

#check_spec_boundary rind.x86_64.sysv_x86_64_call.argon2avx512 using rind.x86_64.argon2avx512_possible
  timed [rind.x86_64.argon2avx512asm.compress_constant_time]

#check_spec_boundary rind.x86_64.sysv_x86_64_call.argon2
#check_spec_boundary rind.x86_64.argon2avx2asm.constant_time
#check_spec_boundary rind.x86_64.argon2ssse3asm.constant_time
#check_spec_boundary rind.x86_64.argon2avx512asm.constant_time
#check_spec_boundary rind.x86_64.argon2avx2asm.correct
#check_spec_boundary rind.x86_64.argon2ssse3asm.correct
#check_spec_boundary rind.x86_64.argon2avx512asm.correct
