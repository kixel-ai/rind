module
public import Rind.Aarch64.Generated.VgChaCha20Linked
public import Rind.Aarch64.Generated.VgChaCha20Poly1305Linked
public import Rind.Aarch64.Generated.VgP256Linked
public import Rind.Aarch64.Generated.VgP384Linked
public import Rind.Aarch64.Generated.VgPbkdf2Linked
public import Rind.Aarch64.Generated.VgSha512Linked
public import Rind.Aarch64.VgRelease
import VerifiedGarbage.Proof.Framework.KernelRfl
-- The kernel evaluates these definitions, whose bodies are private.
import all ArmPilot.Scope
import all Init.Data.Repr
import all Init.Util
@[expose] public section

/-! The checks that the release words and tables are those of each VG program,
which its call's rule turns into VG's contract. They read the programs alone.
A table's check lists the tables its contract reads, then those its program does. -/

open ArmPilot.Routine
namespace rind.aarch64
open aapcs64 (OneBody Released Tables)

theorem sha512_released : Released release.vg.vg_sha512_compress_sha512 sha512_compress_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem sha512_tables : Tables release.vg.vg_sha512_compress_sha512.statics ([] ++ vgTables sha512_compress_code) :=
  .of [("VG_SHA512_K", release.vg.VG_SHA512_K)] rfl (by decide +kernel)
theorem chacha20_init_released : Released release.vg.vg_chacha20_init chacha20_init_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem chacha20_init_tables : Tables [] ([] ++ vgTables chacha20_init_code) :=
  .of [] rfl (by decide +kernel)
theorem chacha20_apply_neon_released : Released release.vg.vg_chacha20_apply_neon chacha20_apply_neon_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem chacha20_apply_neon_tables : Tables [] ([] ++ vgTables chacha20_apply_neon_code) :=
  .of [] rfl (by decide +kernel)
theorem chacha20_apply_sve2_released : Released release.vg.vg_chacha20_apply_sve2 chacha20_apply_sve2_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem chacha20_apply_sve2_tables : Tables [] ([] ++ vgTables chacha20_apply_sve2_code) :=
  .of [] rfl (by decide +kernel)
theorem seal_neon_released : Released release.vg.vg_chacha20_poly1305_seal_neon seal_neon_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem seal_neon_tables : Tables [] ([] ++ vgTables seal_neon_code) :=
  .of [] rfl (by decide +kernel)
theorem open_neon_released : Released release.vg.vg_chacha20_poly1305_open_neon open_neon_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem open_neon_tables : Tables [] ([] ++ vgTables open_neon_code) :=
  .of [] rfl (by decide +kernel)
theorem seal_sve2_released : Released release.vg.vg_chacha20_poly1305_seal_sve2 seal_sve2_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem seal_sve2_tables : Tables [] ([] ++ vgTables seal_sve2_code) :=
  .of [] rfl (by decide +kernel)
theorem open_sve2_released : Released release.vg.vg_chacha20_poly1305_open_sve2 open_sve2_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem open_sve2_tables : Tables [] ([] ++ vgTables open_sve2_code) :=
  .of [] rfl (by decide +kernel)
theorem vg_p256_public_key_released : Released release.vg.vg_ec_p256_public_key vg_p256_public_key_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem vg_p256_public_key_tables : Tables release.vg.vg_ec_p256_public_key.statics (vg_p256_public_key_consts ++ vgTables vg_p256_public_key_code) :=
  .of [("VG_P256_COMB", release.vg.VG_P256_COMB)] rfl (by decide +kernel)
theorem vg_p256_ecdh_released : Released release.vg.vg_ecdh_p256 vg_p256_ecdh_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem vg_p256_ecdh_tables : Tables [] ([] ++ vgTables vg_p256_ecdh_code) :=
  .of [] rfl (by decide +kernel)
theorem vg_p256_verify_released : Released release.vg.vg_ecdsa_p256_verify vg_p256_verify_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem vg_p256_verify_tables : Tables release.vg.vg_ecdsa_p256_verify.statics (vg_p256_verify_consts ++ vgTables vg_p256_verify_code) :=
  .of [("VG_P256_GTAB", release.vg.VG_P256_GTAB)] rfl (by decide +kernel)
theorem vg_p384_public_key_released : Released release.vg.vg_ec_p384_public_key vg_p384_public_key_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem vg_p384_public_key_tables : Tables release.vg.vg_ec_p384_public_key.statics (vg_p384_public_key_consts ++ vgTables vg_p384_public_key_code) :=
  .of [("VG_P384_COMB", release.vg.VG_P384_COMB)] rfl (by decide +kernel)
theorem vg_p384_verify_released : Released release.vg.vg_ecdsa_p384_verify vg_p384_verify_code :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem vg_p384_verify_tables : Tables release.vg.vg_ecdsa_p384_verify.statics (vg_p384_verify_consts ++ vgTables vg_p384_verify_code) :=
  .of [("VG_P384_GTAB", release.vg.VG_P384_GTAB)] rfl (by decide +kernel)
theorem pbkdf2_sha1_released : Released release.vg.vg_pbkdf2_hmac_sha1_sha2 (pbkdf2Code .Sha1) :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem pbkdf2_sha1_tables : Tables [] ([] ++ vgTables (pbkdf2Code .Sha1)) :=
  .of [] rfl (by decide +kernel)
theorem pbkdf2_sha256_released : Released release.vg.vg_pbkdf2_hmac_sha256_sha2 (pbkdf2Code .Sha256) :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem pbkdf2_sha256_tables : Tables release.vg.vg_pbkdf2_hmac_sha256_sha2.statics ([] ++ vgTables (pbkdf2Code .Sha256)) :=
  .of [("VG_SHA256_K", release.vg.VG_SHA256_K), ("VG_SHA256_H0", release.vg.VG_SHA256_H0)] rfl (by decide +kernel)
theorem pbkdf2_sha384_released : Released release.vg.vg_pbkdf2_hmac_sha384_sha512 (pbkdf2Code .Sha384) :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem pbkdf2_sha384_tables : Tables release.vg.vg_pbkdf2_hmac_sha384_sha512.statics ([] ++ vgTables (pbkdf2Code .Sha384)) :=
  .of [("VG_SHA512_K", release.vg.VG_SHA512_K)] rfl (by decide +kernel)
theorem pbkdf2_sha512_released : Released release.vg.vg_pbkdf2_hmac_sha512_sha512 (pbkdf2Code .Sha512) :=
  .of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold OneBody; kernel_rfl)
theorem pbkdf2_sha512_tables : Tables release.vg.vg_pbkdf2_hmac_sha512_sha512.statics ([] ++ vgTables (pbkdf2Code .Sha512)) :=
  .of [("VG_SHA512_K", release.vg.VG_SHA512_K)] rfl (by decide +kernel)

end rind.aarch64
