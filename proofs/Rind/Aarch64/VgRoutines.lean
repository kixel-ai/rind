module
meta import Cosim.ProgsAArch64
meta import Rind.Aarch64.VgPlacement
public import Rind.Aarch64.VgPlacement
public import Rind.VgAudit.Artifacts.AesGcm.AArch64
import all Rind.VgAudit.Artifacts.AesGcm.AArch64
public import Rind.VgAudit.Artifacts.ChaCha20.AArch64
import all Rind.VgAudit.Artifacts.ChaCha20.AArch64
public import Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
import all Rind.VgAudit.Artifacts.ChaCha20Poly1305.AArch64
public import Rind.VgAudit.Artifacts.EcP256.AArch64
import all Rind.VgAudit.Artifacts.EcP256.AArch64
public import Rind.VgAudit.Artifacts.EcP384.AArch64
import all Rind.VgAudit.Artifacts.EcP384.AArch64
public import Rind.VgAudit.Artifacts.EcdhP256.AArch64
import all Rind.VgAudit.Artifacts.EcdhP256.AArch64
public import Rind.VgAudit.Artifacts.EcdsaP256.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP256.AArch64
public import Rind.VgAudit.Artifacts.EcdsaP384.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP384.AArch64
public import Rind.VgAudit.Artifacts.MlKem.AArch64
import all Rind.VgAudit.Artifacts.MlKem.AArch64
public import Rind.VgAudit.Artifacts.Pbkdf2Sha1.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha1.AArch64
public import Rind.VgAudit.Artifacts.Pbkdf2Sha256.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha256.AArch64
public import Rind.VgAudit.Artifacts.Pbkdf2Sha384.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha384.AArch64
public import Rind.VgAudit.Artifacts.Pbkdf2Sha512.AArch64
import all Rind.VgAudit.Artifacts.Pbkdf2Sha512.AArch64
public import Rind.VgAudit.Artifacts.Rsa.AArch64
import all Rind.VgAudit.Artifacts.Rsa.AArch64
public import Rind.VgAudit.Proof.Sha512.AArch64.Sha3Backend
import all Rind.VgAudit.Proof.Sha512.AArch64.Sha3Backend

@[expose] public section
namespace ArmPilot.Routine.Linked
open VG VG.AArch64 rind.vg.aarch64

-- Include every attached callee and every alternative of a shared BLR.
#guard Cosim.Progs.aarch64Routines.all fun entry =>
  Emission.checked entry && entry.2.calls.all Emission.checked

theorem vg_aes_gcm_prepare_aes_sail : Registered vg_aes_gcm_prepare_aes :=
  source _ (artifactInputs vg_aes_gcm_prepare_aes.artifact rfl)

theorem vg_aes_gcm_prepare_aes_emitted : Emitted vg_aes_gcm_prepare_aes :=
  Registered.emitted vg_aes_gcm_prepare_aes_sail

theorem vg_aes_gcm_seal_contiguous_prepared_aes_sail : Registered vg_aes_gcm_seal_contiguous_prepared_aes :=
  source _ (artifactInputs vg_aes_gcm_seal_contiguous_prepared_aes.artifact rfl)

theorem vg_aes_gcm_seal_contiguous_prepared_aes_emitted : Emitted vg_aes_gcm_seal_contiguous_prepared_aes :=
  Registered.emitted vg_aes_gcm_seal_contiguous_prepared_aes_sail

theorem vg_aes_gcm_open_prepared_aes_sail : Registered vg_aes_gcm_open_prepared_aes :=
  source _ (artifactInputs vg_aes_gcm_open_prepared_aes.artifact rfl)

theorem vg_aes_gcm_open_prepared_aes_emitted : Emitted vg_aes_gcm_open_prepared_aes :=
  Registered.emitted vg_aes_gcm_open_prepared_aes_sail

theorem vg_chacha20_init_sail : Registered vg_chacha20_init :=
  source _ (artifactInputs vg_chacha20_init.artifact rfl)

theorem vg_chacha20_init_emitted : Emitted vg_chacha20_init :=
  Registered.emitted vg_chacha20_init_sail

theorem vg_chacha20_apply_neon_sail : Registered vg_chacha20_apply_neon :=
  source _ (artifactInputs vg_chacha20_apply_neon.artifact rfl)

theorem vg_chacha20_apply_neon_emitted : Emitted vg_chacha20_apply_neon :=
  Registered.emitted vg_chacha20_apply_neon_sail

theorem vg_chacha20_apply_sve2_sail : Registered vg_chacha20_apply_sve2 :=
  source _ (artifactInputs vg_chacha20_apply_sve2.artifact rfl)

theorem vg_chacha20_apply_sve2_emitted : Emitted vg_chacha20_apply_sve2 :=
  Registered.emitted vg_chacha20_apply_sve2_sail

theorem vg_chacha20_poly1305_seal_sve2_sail : Registered vg_chacha20_poly1305_seal_sve2 :=
  source _ (artifactInputs vg_chacha20_poly1305_seal_sve2.artifact rfl)

theorem vg_chacha20_poly1305_seal_sve2_emitted : Emitted vg_chacha20_poly1305_seal_sve2 :=
  Registered.emitted vg_chacha20_poly1305_seal_sve2_sail

theorem vg_chacha20_poly1305_open_sve2_sail : Registered vg_chacha20_poly1305_open_sve2 :=
  source _ (artifactInputs vg_chacha20_poly1305_open_sve2.artifact rfl)

theorem vg_chacha20_poly1305_open_sve2_emitted : Emitted vg_chacha20_poly1305_open_sve2 :=
  Registered.emitted vg_chacha20_poly1305_open_sve2_sail

theorem vg_chacha20_poly1305_seal_neon_sail : Registered vg_chacha20_poly1305_seal_neon :=
  source _ (artifactInputs vg_chacha20_poly1305_seal_neon.artifact rfl)

theorem vg_chacha20_poly1305_seal_neon_emitted : Emitted vg_chacha20_poly1305_seal_neon :=
  Registered.emitted vg_chacha20_poly1305_seal_neon_sail

theorem vg_chacha20_poly1305_open_neon_sail : Registered vg_chacha20_poly1305_open_neon :=
  source _ (artifactInputs vg_chacha20_poly1305_open_neon.artifact rfl)

theorem vg_chacha20_poly1305_open_neon_emitted : Emitted vg_chacha20_poly1305_open_neon :=
  Registered.emitted vg_chacha20_poly1305_open_neon_sail

theorem vg_ec_p256_public_key_sail : Registered vg_ec_p256_public_key :=
  source _ (artifactInputs vg_ec_p256_public_key.artifact rfl)

theorem vg_ec_p256_public_key_emitted : Emitted vg_ec_p256_public_key :=
  Registered.emitted vg_ec_p256_public_key_sail

theorem vg_ec_p384_public_key_sail : Registered vg_ec_p384_public_key :=
  source _ (artifactInputs vg_ec_p384_public_key.artifact rfl)

theorem vg_ec_p384_public_key_emitted : Emitted vg_ec_p384_public_key :=
  Registered.emitted vg_ec_p384_public_key_sail

theorem vg_ecdh_p256_sail : Registered vg_ecdh_p256 :=
  source _ (artifactInputs vg_ecdh_p256.artifact rfl)

theorem vg_ecdh_p256_emitted : Emitted vg_ecdh_p256 :=
  Registered.emitted vg_ecdh_p256_sail

theorem vg_ecdsa_p256_verify_sail : Registered vg_ecdsa_p256_verify :=
  source _ (artifactInputs vg_ecdsa_p256_verify.artifact rfl)

theorem vg_ecdsa_p256_verify_emitted : Emitted vg_ecdsa_p256_verify :=
  Registered.emitted vg_ecdsa_p256_verify_sail

theorem vg_ecdsa_p384_verify_sail : Registered vg_ecdsa_p384_verify :=
  source _ (artifactInputs vg_ecdsa_p384_verify.artifact rfl)

theorem vg_ecdsa_p384_verify_emitted : Emitted vg_ecdsa_p384_verify :=
  Registered.emitted vg_ecdsa_p384_verify_sail

theorem vg_mlkem768_check_ek_sail : Registered vg_mlkem768_check_ek :=
  source _ (artifactInputs vg_mlkem768_check_ek.artifact rfl)

theorem vg_mlkem768_check_ek_emitted : Emitted vg_mlkem768_check_ek :=
  Registered.emitted vg_mlkem768_check_ek_sail

theorem vg_mlkem768_encaps_x2_sha3_sail : Registered vg_mlkem768_encaps_x2_sha3 :=
  source _ (artifactInputs vg_mlkem768_encaps_x2_sha3.artifact rfl)

theorem vg_mlkem768_encaps_x2_sha3_emitted : Emitted vg_mlkem768_encaps_x2_sha3 :=
  Registered.emitted vg_mlkem768_encaps_x2_sha3_sail

theorem vg_mlkem768_encaps_x2_sha3_keccak_sha3_sail : Registered vg_mlkem768_encaps_x2_sha3_keccak_sha3 :=
  source _ (artifactInputs vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact rfl)

theorem vg_mlkem768_encaps_x2_sha3_keccak_sha3_emitted : Emitted vg_mlkem768_encaps_x2_sha3_keccak_sha3 :=
  Registered.emitted vg_mlkem768_encaps_x2_sha3_keccak_sha3_sail

theorem vg_mlkem768_encaps_h_x2_sha3_sail : Registered vg_mlkem768_encaps_h_x2_sha3 :=
  source _ (artifactInputs vg_mlkem768_encaps_h_x2_sha3.artifact rfl)

theorem vg_mlkem768_encaps_h_x2_sha3_emitted : Emitted vg_mlkem768_encaps_h_x2_sha3 :=
  Registered.emitted vg_mlkem768_encaps_h_x2_sha3_sail

theorem vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_sail : Registered vg_mlkem768_encaps_h_x2_sha3_keccak_sha3 :=
  source _ (artifactInputs vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact rfl)

theorem vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_emitted : Emitted vg_mlkem768_encaps_h_x2_sha3_keccak_sha3 :=
  Registered.emitted vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_sail

theorem vg_pbkdf2_hmac_sha1_sha2_sail : Registered vg_pbkdf2_hmac_sha1_sha2 :=
  source _ (artifactInputs vg_pbkdf2_hmac_sha1_sha2.artifact rfl)

theorem vg_pbkdf2_hmac_sha1_sha2_emitted : Emitted vg_pbkdf2_hmac_sha1_sha2 :=
  Registered.emitted vg_pbkdf2_hmac_sha1_sha2_sail

theorem vg_pbkdf2_hmac_sha256_sha2_sail : Registered vg_pbkdf2_hmac_sha256_sha2 :=
  source _ (artifactInputs vg_pbkdf2_hmac_sha256_sha2.artifact rfl)

theorem vg_pbkdf2_hmac_sha256_sha2_emitted : Emitted vg_pbkdf2_hmac_sha256_sha2 :=
  Registered.emitted vg_pbkdf2_hmac_sha256_sha2_sail

theorem vg_pbkdf2_hmac_sha384_sha512_sail : Registered vg_pbkdf2_hmac_sha384_sha512 :=
  source _ (artifactInputs vg_pbkdf2_hmac_sha384_sha512.artifact rfl)

theorem vg_pbkdf2_hmac_sha384_sha512_emitted : Emitted vg_pbkdf2_hmac_sha384_sha512 :=
  Registered.emitted vg_pbkdf2_hmac_sha384_sha512_sail

theorem vg_pbkdf2_hmac_sha512_sha512_sail : Registered vg_pbkdf2_hmac_sha512_sha512 :=
  source _ (artifactInputs vg_pbkdf2_hmac_sha512_sha512.artifact rfl)

theorem vg_pbkdf2_hmac_sha512_sha512_emitted : Emitted vg_pbkdf2_hmac_sha512_sha512 :=
  Registered.emitted vg_pbkdf2_hmac_sha512_sha512_sail

theorem vg_rsa_public_precompute_sail : Registered vg_rsa_public_precompute :=
  source _ (artifactInputs vg_rsa_public_precompute.artifact rfl)

theorem vg_rsa_public_precompute_emitted : Emitted vg_rsa_public_precompute :=
  Registered.emitted vg_rsa_public_precompute_sail

theorem vg_sha512_compress_sha512_sail : Registered vg_sha512_compress_sha512 :=
  source vg_sha512_compress_sha512 fun _ _ h => ⟨h, ⟨rfl,rfl,rfl,rfl,rfl⟩, fun _ post => post⟩

theorem vg_sha512_compress_sha512_emitted : Emitted vg_sha512_compress_sha512 :=
  Registered.emitted vg_sha512_compress_sha512_sail

end ArmPilot.Routine.Linked
