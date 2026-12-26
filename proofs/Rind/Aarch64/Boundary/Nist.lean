module
-- `#check_spec_boundary` reads the Sail lift's `bv_decide` certificates in these modules.
import all ArmPilot.Bignum
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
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
import all Rind.Aarch64.Abi.VgP256
import all Rind.Aarch64.Abi.VgP384
import Rind.Aarch64.Boundary
import all Rind.Aarch64.VgWitness

#check_spec_boundary rind.aarch64.aapcs64_call.vgp256 using rind.aarch64.VgP256Linked.possible
#check_spec_boundary rind.aarch64.aapcs64_call.vgp384 using rind.aarch64.VgP384Linked.possible
