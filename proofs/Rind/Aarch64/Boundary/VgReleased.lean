module
-- Keep the timing registrations that need VG's audits separate so the weekly
-- independent kernel still checks the other boundaries.
import Rind.Aarch64.Boundary
import all Rind.Aarch64.Abi.VgChaCha20
import all Rind.Aarch64.Abi.VgChaCha20Poly1305
import all Rind.Aarch64.Abi.VgP256
import all Rind.Aarch64.Abi.VgP384
import all Rind.Aarch64.Abi.VgPbkdf2
import all Rind.Aarch64.Abi.VgRsa
import all Rind.Aarch64.Abi.VgSha512
import all Rind.Aarch64.Abi.VgMlKem
import all Rind.Aarch64.VgWitness
import Rind.Aarch64.VgRoutines

#check_spec_boundary rind.aarch64.aapcs64_call.vgp256 using rind.aarch64.VgP256Linked.possible
  timed [rind.aarch64.vgTiming.p256PublicKey, rind.aarch64.vgTiming.p256Ecdh, rind.aarch64.vgTiming.p256Verify]
#check_spec_boundary rind.aarch64.aapcs64_call.vgp384 using rind.aarch64.VgP384Linked.possible
  timed [rind.aarch64.vgTiming.p384PublicKey, rind.aarch64.vgTiming.p384Verify]
#check_spec_boundary rind.aarch64.aapcs64_call.vgpbkdf2 using rind.aarch64.VgPbkdf2Linked.possible
  timed [rind.aarch64.vgTiming.pbkdf2Sha1, rind.aarch64.vgTiming.pbkdf2Sha256, rind.aarch64.vgTiming.pbkdf2Sha384, rind.aarch64.vgTiming.pbkdf2Sha512]
#check_spec_boundary rind.aarch64.aapcs64_call.vgsha512 using rind.aarch64.VgSha512Linked.possible
  timed [rind.aarch64.vgTiming.sha512]
#check_spec_boundary rind.aarch64.aapcs64_call.vgchacha20 using rind.aarch64.VgChaCha20Linked.possible
  timed [rind.aarch64.vgTiming.chacha20Init, rind.aarch64.vgTiming.chacha20ApplyNeon, rind.aarch64.vgTiming.chacha20ApplySve2]
#check_spec_boundary rind.aarch64.aapcs64_call.vgchacha20poly1305 using rind.aarch64.VgChaCha20Poly1305Linked.possible
  timed [rind.aarch64.vgTiming.sealNeon, rind.aarch64.vgTiming.sealSve2, rind.aarch64.vgTiming.openNeon, rind.aarch64.vgTiming.openSve2]
#check_spec_boundary rind.aarch64.aapcs64_call.vgrsa using rind.aarch64.VgRsaLinked.possible
  timed [rind.aarch64.vgTiming.rsa]
#check_spec_boundary rind.aarch64.aapcs64_call.vgmlkem using rind.aarch64.VgMlKemLinked.possible
  timed [rind.aarch64.vgTiming.mlkemCheckEk, rind.aarch64.vgTiming.mlkemEncaps, rind.aarch64.vgTiming.mlkemEncapsH]
