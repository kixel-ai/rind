module
-- `#check_spec_boundary` reads the Sail lift's `bv_decide` certificates in these modules.
import all ArmPilot.Frame
import all ArmPilot.Link
import all ArmPilot.Tables
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.RsaMont
import all Rind.Aarch64.Abi.VgRsa
import all Rind.Aarch64.BnMul4xMont
import all Rind.Aarch64.BnMulMont
import all Rind.Aarch64.BnMulMontJoin
import Rind.Aarch64.Boundary
import all Rind.Aarch64.VgWitness
import Rind.Aarch64.RsaMontBridge

theorem rind.aarch64.rsamont_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.RsaMontLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
theorem bn.bn_mul_mont_constant_time : release.mont.bn_mul_mont.ConstantTime
    (fun s => ∃ rd wr, DispatchPre (seen ⟨s.image.model, s.cpu⟩ rd wr)) Public :=
  words_constant_time (Pre := fun s => ∃ rd wr, DispatchPre (seen s rd wr)) bn_mul_mont_sail.2 montCall.released
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.vgrsa using rind.aarch64.VgRsaLinked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.rsamont using rind.aarch64.rsamont_possible
  timed [rind.aarch64.bn.bn_mul_mont_constant_time]
#check_spec_boundary rind.aarch64.bn.bn_mul4x_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_correct
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_sail
#check_spec_boundary rind.aarch64.bn.bn_mul_mont_generic_correct
