module
import all Rind.X86_64.Abi.VaesCbc
import all Rind.X86_64.AesCbcVaesAsm
import Rind.X86_64.AesHwCbcEnc
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof

#check_spec_boundary rind.x86_64.sysv_x86_64_call.vaescbc
#check_spec_boundary rind.x86_64.aescbcvaesasm.constant_time
#check_spec_boundary rind.x86_64.aeshwcbc.encLoop_run
#check_spec_boundary rind.x86_64.aeshwcbc.encLoop_constant_time
