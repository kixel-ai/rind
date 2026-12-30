module
public import Cosim.Progs
public import VerifiedGarbage.Impl.ChaCha20.AArch64.Stream
public import VerifiedGarbage.Impl.EcKey.P384.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.AArch64
public import VerifiedGarbage.Impl.MlKem.AArch64.Fn
public import VerifiedGarbage.Impl.Rsa.AArch64.Fn
public import VerifiedGarbage.Impl.Sha3.AArch64.Sha3.Vector
public import VerifiedGarbage.Impl.Sha512.AArch64.Sha3
@[expose] public section

/-! The AArch64 roots printed by vg-print. Rind.VgAudit checks each entry
against the registered code, including all callee programs. -/

namespace Cosim.Progs
open VG VG.Impl

def aarch64Routines : List (String × Prog AArch64.isa) :=
  [("vg_chacha20_init", ChaCha20.AArch64.Fn.init),
   ("vg_chacha20_apply_neon", ChaCha20.AArch64.Fn.apply .neon),
   ("vg_chacha20_apply_sve2", ChaCha20.AArch64.Fn.apply .sve2),
   ("vg_chacha20_poly1305_seal_sve2", chacha20Poly1305SealSve2),
   ("vg_chacha20_poly1305_open_sve2", chacha20Poly1305OpenSve2),
   ("vg_chacha20_poly1305_seal_neon", ChaCha20Poly1305.AArch64.Fn.sealWhole .neon true),
   ("vg_chacha20_poly1305_open_neon", ChaCha20Poly1305.AArch64.Fn.openZero .neon true),
   ("vg_ec_p384_public_key", EcKey.AArch64.Fn.publicKeyP384),
   ("vg_ecdsa_p384_verify", Ecdsa.Verify.AArch64.Fn.verifyHashP384),
   ("vg_mlkem768_check_ek", MlKem.AArch64.Fn.checkEk),
   ("vg_mlkem768_encaps_x2_sha3_keccak_sha3",
    MlKem.AArch64.Fn.encaps "_x2_sha3_keccak_sha3" true Sha3.AArch64.Sha3.Vector.callee),
   ("vg_mlkem768_encaps_h_x2_sha3_keccak_sha3",
    MlKem.AArch64.Fn.encapsH "_x2_sha3_keccak_sha3" true Sha3.AArch64.Sha3.Vector.callee),
   ("vg_rsa_public_precompute", Rsa.AArch64.Fn.publicPrecompute),
   ("vg_sha512_compress_sha512", Sha512.AArch64.Sha3.compress)]

end Cosim.Progs
