module
-- The RSA timing registration is isolated from the ordinary RSA boundary so
-- the independent weekly replay still checks the non-VG boundary theorems.
import Rind.Aarch64.Boundary
import all Rind.Aarch64.Abi.VgRsa
import all Rind.Aarch64.VgWitness
import Rind.Aarch64.VgRsaCt

#check_spec_boundary rind.aarch64.aapcs64_call.vgrsa using rind.aarch64.VgRsaLinked.possible
  timed [rind.aarch64.vgTiming.rsa]
