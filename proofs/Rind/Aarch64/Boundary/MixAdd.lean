module
import all ArmPilot.Bignum
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.Frame
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Link
import all ArmPilot.Mix
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Tables
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi
import Rind.Aarch64.Boundary
import all Rind.Aarch64.MixSail

theorem rind.aarch64.mixadd_possible {α} {c : ArmPilot.Routine.SailBlockCall α} :
    rind.aarch64.MixAddLinked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.sailBlock_possible _).imp_right fun h s u _ _ => h s u

-- The limbs may differ.
namespace rind.aarch64
open VG
theorem mix.pointers {p Pre} (h : ArmPilot.Routine.SailBlockCT p Pre Pub) :
    ArmPilot.Routine.SailBlockCT p Pre (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ => h loaded pc hs ht
    ⟨regs _ (by simp), regs _ (by simp), regs _ (by simp), sp⟩
theorem mix.p256_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::p256_montjmixadd::p256_montjmixadd") (Pre .p256) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  mix.pointers p256_sail.2.1
theorem mix.p384_constant_time : ArmPilot.Routine.SailBlockCT (registered_sail_block%
    "rind::low::aarch64::p384_montjmixadd::p384_montjmixadd") (Pre .p384) (rind.aarch64.pointers [.x0, .x1, .x2]) :=
  mix.pointers p384_sail.2.1
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.mixadd using rind.aarch64.mixadd_possible
  timed [rind.aarch64.mix.p256_constant_time, rind.aarch64.mix.p384_constant_time]
#check_spec_boundary rind.aarch64.mix.p256_sail
#check_spec_boundary rind.aarch64.mix.p384_sail
