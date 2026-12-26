module
-- `#check_spec_boundary` reads the Sail lift's `bv_decide` certificates in these modules.
import all ArmPilot.Frame
import all ArmPilot.Link
import all ArmPilot.Tables
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi.RsaMont
import all Rind.Aarch64.Abi.VgRsa
import all Rind.Aarch64.BnMul4xMont
import all Rind.Aarch64.BnMulMont
import all Rind.Aarch64.BnMulMontJoin
import Rind.Aarch64.Boundary
import all Rind.Aarch64.VgWitness

theorem rind.aarch64.rsamont_possible {α} {c : ArmPilot.Routine.MachineCall α} :
    rind.aarch64.RsaMontLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.aarch64.aapcs64.words_possible _).imp_right fun h s u _ _ => h s u

-- The product's words may differ.
namespace rind.aarch64
open VG
theorem bn.bn_mul_mont_constant_time : ArmPilot.Routine.MachineCT ArmPilot.Routine.Mont.object
    (fun s => ∃ rd wr, DispatchPre (seen s rd wr)) Public := bn_mul_mont_sail.2
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.vgrsa using rind.aarch64.VgRsaLinked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.rsamont using rind.aarch64.rsamont_possible
  timed [rind.aarch64.bn.bn_mul_mont_constant_time]
#check_spec_boundary rind.aarch64.bn.bn_mul4x_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_sail
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_generic_correct
