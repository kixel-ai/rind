module
import Rind.Aarch64.Aapcs64Possible
import Rind.Aarch64.GhashNeonFfi
import Rind.Aarch64.GhashPmull
import all Rind.Aarch64.Abi.GhashNeon
import all Rind.Aarch64.Abi.GhashPmull
import Rind.Aarch64.Boundary
import all Rind.Aarch64.GhashNeon
import all Rind.Aarch64.GhashNeonCt
import all Rind.Aarch64.GhashNeonInit
import all Rind.Aarch64.GhashNeonSail
import all Rind.Aarch64.GhashPmullAsm
import all Rind.Aarch64.GhashPmullSail

theorem rind.aarch64.ghashNeon_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.GhashNeonLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _
theorem rind.aarch64.ghashPmull_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.GhashPmullLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
-- GHASH's key, table, hash and blocks may differ.
theorem ghashNeon.init_timing : release.ghash_neon_armv8.gcm_init_neon.ConstantTime
    (Described fun s => ∃ _ : Unit, InitPre s) (aapcs64.Public [0, 1]) := masked_constant_time _ init_sail init_released
theorem ghashNeon.timing : release.ghash_neon_armv8.gcm_ghash_neon.ConstantTime
    (Described fun s => ∃ x : BitVec 128 × List (BitVec 128), Pre s x.1 x.2) (aapcs64.Public [0, 1, 2, 3]) :=
  masked_constant_time _ ghash_sail ghash_released
theorem ghashPmull.init_timing : release.ghash_pmull.gcm_init_pmull.ConstantTime
    (Described fun s => ∃ _ : Unit, InitPre s) (Public [0, 1]) := masked_constant_time _ init_sail pmull.init_released
theorem ghashPmull.timing : release.ghash_pmull.gcm_ghash_pmull.ConstantTime
    (Described fun s => ∃ x : BitVec 128 × List (BitVec 128), Pre s x.1 x.2) (Public [0, 1, 2, 3]) :=
  masked_constant_time _ ghash_sail pmull.ghash_released

end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.ghashneon using rind.aarch64.ghashNeon_possible
  timed [rind.aarch64.ghashNeon.init_timing, rind.aarch64.ghashNeon.timing]
#check_spec_boundary rind.aarch64.aapcs64_call.ghashpmull using rind.aarch64.ghashPmull_possible
  timed [rind.aarch64.ghashPmull.init_timing, rind.aarch64.ghashPmull.timing]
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
