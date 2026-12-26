module
import all Rind.X86_64.Abi.Affine
import all Rind.X86_64.AffineProof
import all Rind.X86_64.AffineTrace
import Rind.X86_64.Boundary
import Rind.X86_64.SysVProof

#check_spec_boundary rind.x86_64.sysv_x86_64_call.affine
#check_spec_boundary rind.x86_64.affine.affine_correct
#check_spec_boundary rind.x86_64.affine.affinex_correct
#check_spec_boundary rind.x86_64.affine.constant_time
