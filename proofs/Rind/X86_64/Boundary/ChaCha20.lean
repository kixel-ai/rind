module
import all Rind.X86_64.Abi.ChaCha20
import all Rind.X86_64.Abi.VgChaCha20
import Rind.X86_64.Boundary
import all Rind.X86_64.ChaCha20Ssse3
import all Rind.X86_64.ChaCha20Ssse3Proof
import Rind.X86_64.SysVProof

#check_spec_boundary rind.x86_64.sysv_x86_64_call.chacha20
#check_spec_boundary rind.x86_64.sysv_x86_64_call.vgchacha20
#check_spec_boundary rind.x86_64.chacha20ssse3.constant_time
#check_spec_boundary rind.x86_64.chacha20ssse3.chacha20_ctr32_ssse3_4x_correct
