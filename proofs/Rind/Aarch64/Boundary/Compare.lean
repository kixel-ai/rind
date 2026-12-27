module
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.Compare
import Rind.Aarch64.Boundary
import all Rind.Aarch64.CompareSail

theorem rind.aarch64.compare_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.CompareLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible_usize

namespace rind.aarch64
open VG aapcs64
theorem compare.ct_compare_16_constant_time : release.cpu.ct_compare_16.ConstantTime (Described FixedPre)
    (Public []) := block_constant_time ct_compare_16_sail.2.1 (by release_words) fun _ _ _ _ => trivial
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.compare using rind.aarch64.compare_possible
  timed [rind.aarch64.compare.ct_compare_16_constant_time]
#check_spec_boundary rind.aarch64.compare.ct_compare_16_sail
