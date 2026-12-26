module
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi.GhashNeon
import all Rind.Aarch64.Abi.GhashPmull
import Rind.Aarch64.Boundary
import all Rind.Aarch64.GhashNeon
import all Rind.Aarch64.GhashNeonCt
import all Rind.Aarch64.GhashNeonInit
import all Rind.Aarch64.GhashNeonSail
import all Rind.Aarch64.GhashPmullAsm
import all Rind.Aarch64.GhashPmullSail

#check_spec_boundary rind.aarch64.aapcs64_call.ghashneon
#check_spec_boundary rind.aarch64.aapcs64_call.ghashpmull
#check_spec_boundary rind.aarch64.ghashNeon.gcm_ghash_neon_correct
#check_spec_boundary rind.aarch64.ghashNeon.init_constant_time
#check_spec_boundary rind.aarch64.ghashNeon.constant_time
#check_spec_boundary rind.aarch64.ghashNeon.init_correct
#check_spec_boundary rind.aarch64.ghashNeon.init_sail
#check_spec_boundary rind.aarch64.ghashNeon.ghash_sail
#check_spec_boundary rind.aarch64.ghashPmull.init_correct
#check_spec_boundary rind.aarch64.ghashPmull.init_constant_time
#check_spec_boundary rind.aarch64.ghashPmull.gcm_ghash_pmull_correct
#check_spec_boundary rind.aarch64.ghashPmull.constant_time
#check_spec_boundary rind.aarch64.ghashPmull.init_sail
#check_spec_boundary rind.aarch64.ghashPmull.ghash_sail
