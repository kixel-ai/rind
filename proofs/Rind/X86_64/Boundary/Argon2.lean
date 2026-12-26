module
import all Rind.X86_64.Abi.Argon2
import all Rind.X86_64.Argon2Avx2Asm
import all Rind.X86_64.Argon2Avx2Correct
import all Rind.X86_64.Argon2Avx512Asm
import all Rind.X86_64.Argon2Avx512Correct
import all Rind.X86_64.Argon2Ssse3Asm
import all Rind.X86_64.Argon2Ssse3Correct
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof

#check_spec_boundary rind.x86_64.sysv_x86_64_call.argon2
#check_spec_boundary rind.x86_64.argon2avx2asm.constant_time
#check_spec_boundary rind.x86_64.argon2ssse3asm.constant_time
#check_spec_boundary rind.x86_64.argon2avx512asm.constant_time
#check_spec_boundary rind.x86_64.argon2avx2asm.correct
#check_spec_boundary rind.x86_64.argon2ssse3asm.correct
#check_spec_boundary rind.x86_64.argon2avx512asm.correct
