module
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi
import Rind.Aarch64.Boundary
import all Rind.Aarch64.CompareSail

theorem rind.aarch64.compare_possible {α} {c : ArmPilot.Routine.SailBlockCall α} :
    rind.aarch64.CompareLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact rind.aarch64.aapcs64.sailBlockUsize_possible.imp_right fun h s u _ _ => h s u

-- The compared bytes may differ.
namespace rind.aarch64
open VG
theorem compare.ct_compare_16_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::cpu::ct_compare_16") FixedPre (rind.aarch64.pointers []) :=
  fun loaded pc hs ht _ => ct_compare_16_sail.2.1 loaded pc hs ht trivial
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.compare using rind.aarch64.compare_possible
  timed [rind.aarch64.compare.ct_compare_16_constant_time]
#check_spec_boundary rind.aarch64.compare.ct_compare_16_sail
#check_spec_boundary rind.aarch64.compare.ct_compare_bytes_sail
