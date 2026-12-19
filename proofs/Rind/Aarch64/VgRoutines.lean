module
meta import Cosim.ProgsAArch64
meta import ArmPilot.Scope
public import Rind.Aarch64.VgContracts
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

-- Check the source grammar separately from link-time placement. A new
-- unsupported instruction must fail here even if no image has been supplied.
private def checkWord (i : Instr) : Bool :=
  (match i with
    | .align .. | .adrSym .. | .ldrTbl .. | .ldrqTbl .. => true
    | _ => covered i) && decide (Legal i)
private def supportedCode : Prog isa → Bool
 | .block is => is.all checkWord
 | .seq a b | .ite _ a b => supportedCode a && supportedCode b
 | .loop a _ | .call _ a => supportedCode a
 | .frame (.push _) a (.pop _) => supportedCode a
 | .frame (.alloc n) a (.free m) => n == m && n < 4096 && supportedCode a
 | .icall (.blr _) _ a b => supportedCode a && supportedCode b
 | _ => false

#guard Cosim.Progs.aarch64Routines.all fun (_, c) => supportedCode c

/-- The source fixes the contract, entry symbol and entire program. Only
the placement of its code and the return instruction remains link-specific. -/
def Registered {name : String} (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name) :=
  ∀ {im : Image} {tables r}, Placed im tables src.code (im.symbols name) r →
    im.fetch r = some (.ofNat 32 retWord) →
    Correct im tables src.code src.contract (im.symbols name) ∧
    Constant im tables src.code src.contract (im.symbols name)

private theorem register {name : String} (src : rind.vg.Source AArch64.target Cosim.Progs.aarch64Routines name)
    (inputs : Independent src.contract) : Registered src :=
  fun image stop => source src inputs image stop

theorem vg_aes_gcm_prepare_aes_sail : Registered vg_aes_gcm_prepare_aes :=
  register _ (artifactInputs vg_aes_gcm_prepare_aes.artifact rfl)

theorem vg_aes_gcm_seal_contiguous_prepared_aes_sail : Registered vg_aes_gcm_seal_contiguous_prepared_aes :=
  register _ (artifactInputs vg_aes_gcm_seal_contiguous_prepared_aes.artifact rfl)

theorem vg_aes_gcm_open_prepared_aes_sail : Registered vg_aes_gcm_open_prepared_aes :=
  register _ (artifactInputs vg_aes_gcm_open_prepared_aes.artifact rfl)

theorem vg_chacha20_init_sail : Registered vg_chacha20_init :=
  register _ (artifactInputs vg_chacha20_init.artifact rfl)

theorem vg_chacha20_apply_neon_sail : Registered vg_chacha20_apply_neon :=
  register _ (artifactInputs vg_chacha20_apply_neon.artifact rfl)

theorem vg_chacha20_apply_sve2_sail : Registered vg_chacha20_apply_sve2 :=
  register _ (artifactInputs vg_chacha20_apply_sve2.artifact rfl)

theorem vg_chacha20_poly1305_seal_sve2_sail : Registered vg_chacha20_poly1305_seal_sve2 :=
  register _ (artifactInputs vg_chacha20_poly1305_seal_sve2.artifact rfl)

theorem vg_chacha20_poly1305_open_sve2_sail : Registered vg_chacha20_poly1305_open_sve2 :=
  register _ (artifactInputs vg_chacha20_poly1305_open_sve2.artifact rfl)

theorem vg_chacha20_poly1305_seal_neon_sail : Registered vg_chacha20_poly1305_seal_neon :=
  register _ (artifactInputs vg_chacha20_poly1305_seal_neon.artifact rfl)

theorem vg_chacha20_poly1305_open_neon_sail : Registered vg_chacha20_poly1305_open_neon :=
  register _ (artifactInputs vg_chacha20_poly1305_open_neon.artifact rfl)

theorem vg_ec_p256_public_key_sail : Registered vg_ec_p256_public_key :=
  register _ (artifactInputs vg_ec_p256_public_key.artifact rfl)

theorem vg_ec_p384_public_key_sail : Registered vg_ec_p384_public_key :=
  register _ (artifactInputs vg_ec_p384_public_key.artifact rfl)

theorem vg_ecdh_p256_sail : Registered vg_ecdh_p256 :=
  register _ (artifactInputs vg_ecdh_p256.artifact rfl)

theorem vg_ecdsa_p256_verify_sail : Registered vg_ecdsa_p256_verify :=
  register _ (artifactInputs vg_ecdsa_p256_verify.artifact rfl)

theorem vg_ecdsa_p384_verify_sail : Registered vg_ecdsa_p384_verify :=
  register _ (artifactInputs vg_ecdsa_p384_verify.artifact rfl)

theorem vg_mlkem768_check_ek_sail : Registered vg_mlkem768_check_ek :=
  register _ (artifactInputs vg_mlkem768_check_ek.artifact rfl)

theorem vg_mlkem768_encaps_x2_sha3_sail : Registered vg_mlkem768_encaps_x2_sha3 :=
  register _ (artifactInputs vg_mlkem768_encaps_x2_sha3.artifact rfl)

theorem vg_mlkem768_encaps_x2_sha3_keccak_sha3_sail : Registered vg_mlkem768_encaps_x2_sha3_keccak_sha3 :=
  register _ (artifactInputs vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact rfl)

theorem vg_mlkem768_encaps_h_x2_sha3_sail : Registered vg_mlkem768_encaps_h_x2_sha3 :=
  register _ (artifactInputs vg_mlkem768_encaps_h_x2_sha3.artifact rfl)

theorem vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_sail : Registered vg_mlkem768_encaps_h_x2_sha3_keccak_sha3 :=
  register _ (artifactInputs vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact rfl)

theorem vg_pbkdf2_hmac_sha1_sha2_sail : Registered vg_pbkdf2_hmac_sha1_sha2 :=
  register _ (artifactInputs vg_pbkdf2_hmac_sha1_sha2.artifact rfl)

theorem vg_pbkdf2_hmac_sha256_sha2_sail : Registered vg_pbkdf2_hmac_sha256_sha2 :=
  register _ (artifactInputs vg_pbkdf2_hmac_sha256_sha2.artifact rfl)

theorem vg_pbkdf2_hmac_sha384_sha512_sail : Registered vg_pbkdf2_hmac_sha384_sha512 :=
  register _ (artifactInputs vg_pbkdf2_hmac_sha384_sha512.artifact rfl)

theorem vg_pbkdf2_hmac_sha512_sha512_sail : Registered vg_pbkdf2_hmac_sha512_sha512 :=
  register _ (artifactInputs vg_pbkdf2_hmac_sha512_sha512.artifact rfl)

theorem vg_rsa_public_precompute_sail : Registered vg_rsa_public_precompute :=
  register _ (artifactInputs vg_rsa_public_precompute.artifact rfl)

theorem vg_sha512_compress_sha512_sail : Registered vg_sha512_compress_sha512 :=
  register vg_sha512_compress_sha512 fun _ _ h => ⟨h, ⟨rfl,rfl,rfl,rfl,rfl⟩, fun _ post => post⟩

end ArmPilot.Routine.Linked
