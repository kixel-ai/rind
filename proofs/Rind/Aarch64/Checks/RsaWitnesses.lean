module
import Rind.Aarch64.RsaApiWitnesses
import Rind.Aarch64.VgRsaAudit
import Rind.Aarch64.VgRsaCt
import Rind.Aarch64.VgSha512Audit
import Rind.Aarch64.WitnessMarks
import Rind.BvWitness
import all Rind.Aarch64.Checks.BvCertificates
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

open rind.aarch64

private theorem discharge_oaepLoadPublic (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_oaep_encrypting_from_pkcs1_spec := witness.oaepLoadPublic h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_oaepLoadComponents (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_oaep_encrypting_from_components_spec := witness.oaepLoadComponents h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_oaepLoadPrivate (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_oaep_decrypting_from_pkcs1_spec := witness.oaepLoadPrivate h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_witness_rsaSha512VerifySafe (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% rsa_sha512_verify_panic_free := witness.rsaSha512VerifySafe h (runsSha512 hs)

private theorem discharge_rsaFromPkcs1 (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_pkcs1_spec := witness.rsaFromPkcs1 h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaSpki (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_spki_spec := witness.rsaSpki h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaPrivateNew (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_private_key_new_spec := witness.rsaPrivateNew h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_signingComponents (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% signing_key_from_components_spec := witness.signingComponents h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_witness_rsaGeneric (h : Runs) (hc : witness.Sha256Checks) :
    hypotheses_of% rsa_pkcs1_sign_spec := by
  obtain ⟨_, hb, rest⟩ := witness.rsaSignSafe h hc
  exact ⟨h, .sha256, RsaHash.pkcs1Spec256 hb, rest⟩

private theorem discharge_witness_rsaGenericPss (h : Runs) (hc : witness.Sha256Checks)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% rsa_pss_sign_spec := by
  obtain ⟨_, hb, rest⟩ := witness.rsaSignSafe h hc
  exact ⟨h, .sha256, RsaHash.pssSpec256 hb, hf, rest⟩

private theorem discharge_witness_rsaSignLong (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% rsa_pkcs1_sha384_sign_spec := witness.rsaSignLong h (runsSha512 hs)

private theorem discharge_witness_rsaSignLongSafe (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% rsa_pkcs1_sha384_sign_panic_free := witness.rsaSignLongSafe h (runsSha512 hs)

private theorem discharge_witness_rsaPss384 (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 48#usize) : hypotheses_of% rsa_pss_sha384_sign_spec := by
  obtain ⟨_, hb, rest⟩ := discharge_witness_rsaSignLong h hs
  exact ⟨h, hb, hf, rest⟩

private theorem discharge_witness_rsaPss384Safe (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 48#usize) : hypotheses_of% rsa_pss_sha384_sign_panic_free := by
  obtain ⟨_, hb, rest⟩ := discharge_witness_rsaSignLongSafe h hs
  exact ⟨h, hb, hf, rest⟩

private theorem discharge_witness_rsaPss512 (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 64#usize) : hypotheses_of% rsa_pss_sha512_sign_spec := by
  obtain ⟨_, hb, rest⟩ := discharge_witness_rsaSignLong h hs
  exact ⟨h, hb, hf, rest⟩

private theorem discharge_witness_rsaPss512Safe (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 64#usize) : hypotheses_of% rsa_pss_sha512_sign_panic_free := by
  obtain ⟨_, hb, rest⟩ := discharge_witness_rsaSignLongSafe h hs
  exact ⟨h, hb, hf, rest⟩

private theorem discharge_rsaLoad (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_pkcs1_load_spec := witness.rsaLoad h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaLoadComponents (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_key_pair_from_components_spec := witness.rsaLoadComponents h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaComponents (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_components_spec := witness.rsaComponents h ⟨held, rsaPrecomputeRuns⟩

private theorem discharge_rsaComponentsSafe (h : Runs) (held : low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()) :
    hypotheses_of% rsa_signature_from_components_panic_free := witness.rsaComponentsSafe h ⟨held, rsaPrecomputeRuns⟩

#check_witness rind.aarch64.rsaPrecomputeClosed using rind.aarch64.witness.rsaPrecompute
#check_witness rind.aarch64.pubPrecomputeClosed using rind.aarch64.witness.pubPrecompute
#check_witness rind.aarch64.rsa_signature_from_pkcs1_closed using rind.aarch64.witness.rsaLoadClosed
#check_witness rind.aarch64.rsa_signature_from_spki_closed using rind.aarch64.witness.rsaLoadClosed
#check_witness rind.aarch64.rsa_key_pair_from_pkcs1_closed using rind.aarch64.witness.rsaLoadClosed
#check_witness rind.aarch64.rsa_key_pair_from_pkcs8_closed using rind.aarch64.witness.rsaLoadClosed
#check_witness rind.aarch64.rsa2048_pkcs1_sha256_sign_spec using rind.aarch64.witness.sign2048
#check_witness rind.aarch64.rsa2048_pss_sha256_sign_spec using rind.aarch64.witness.signPss2048
#check_witness rind.aarch64.rsa4096_pkcs1_sha256_sign_spec using rind.aarch64.witness.sign4096
#check_witness rind.aarch64.rsa_oaep_encrypting_from_pkcs1_closed using rind.aarch64.witness.oaepLoadClosed
#check_witness rind.aarch64.rsa_oaep_decrypting_from_pkcs1_closed using rind.aarch64.witness.oaepLoadClosed
#check_witness rind.aarch64.rsa_oaep_sha256_encrypt_spec using rind.aarch64.witness.oaepSha256Encrypt
#check_witness rind.aarch64.rsa2048_oaep_sha256_decrypt_spec using rind.aarch64.witness.oaepSha256Decrypt2048
#check_witness rind.aarch64.vg_rsa_public_precompute_ct using rind.aarch64.vg_rsa_public_precompute_ct.witness
#check_witness rind.aarch64.bignum_modsub_spec using rind.aarch64.witness.modSub
#check_witness rind.aarch64.mont_mul_spec using rind.aarch64.witness.montMul
#check_witness rind.aarch64.mont_sqr_spec using rind.aarch64.witness.montSqr
#check_witness rind.aarch64.mont_products using rind.aarch64.witness.montProducts
#check_witness rind.aarch64.bignum_negmodinv_spec using rind.aarch64.witness.negModInv
#check_witness rind.aarch64.pkcs1_sha256_verify using rind.aarch64.witness.rsaVerify
#check_witness rind.aarch64.pss_sha256_verify using rind.aarch64.witness.rsaPss
#bv_witness rind.aarch64.encode_pss_sig_spec using rind.aarch64.witness.pssEncode with [aapcs64_call.sha256]
#bv_witness rind.aarch64.encode_oaep_spec using rind.aarch64.witness.oaepEncode with [aapcs64_call.sha256]
#check_witness rind.aarch64.decode_oaep_spec using rind.aarch64.witness.oaepDecode with [aapcs64_call.sha256]
#check_witness rind.aarch64.rsa_oaep_max_message_len_spec using rind.aarch64.witness.oaepMaxMessageLen
#bv_witness rind.aarch64.rsa_oaep_encrypt_spec using rind.aarch64.witness.oaepEncrypt with [aapcs64_call.sha256]
#bv_witness rind.aarch64.rsa_oaep_encrypt_panic_free using rind.aarch64.witness.oaepEncrypt with [aapcs64_call.sha256]
#check_witness rind.aarch64.rsa_oaep_decrypt_spec using rind.aarch64.witness.oaepDecrypt with [aapcs64_call.sha256]
#check_witness rind.aarch64.rsa_oaep_decrypt_valid_spec using rind.aarch64.witness.oaepDecryptValid with [aapcs64_call.sha256]
#check_witness rind.aarch64.rsa_oaep_decrypt_panic_free using rind.aarch64.witness.oaepDecrypt with [aapcs64_call.sha256]
#bv_witness rind.aarch64.rsa_oaep_encrypting_from_pkcs1_spec using discharge_oaepLoadPublic
#bv_witness rind.aarch64.rsa_oaep_encrypting_from_pkcs1_panic_free using discharge_oaepLoadPublic
#bv_witness rind.aarch64.rsa_oaep_encrypting_from_spki_spec using discharge_oaepLoadPublic
#bv_witness rind.aarch64.rsa_oaep_encrypting_from_spki_panic_free using discharge_oaepLoadPublic
#bv_witness rind.aarch64.rsa_oaep_encrypting_from_components_spec using discharge_oaepLoadComponents
#bv_witness rind.aarch64.rsa_oaep_encrypting_from_components_panic_free using discharge_oaepLoadComponents
#bv_witness rind.aarch64.rsa_oaep_decrypting_from_pkcs1_spec using discharge_oaepLoadPrivate
#bv_witness rind.aarch64.rsa_oaep_decrypting_from_pkcs1_panic_free using discharge_oaepLoadPrivate
#bv_witness rind.aarch64.rsa_oaep_decrypting_from_pkcs8_spec using discharge_oaepLoadPrivate
#bv_witness rind.aarch64.rsa_oaep_decrypting_from_pkcs8_panic_free using discharge_oaepLoadPrivate
#check_witness rind.aarch64.rsa_sha256_verify_panic_free using rind.aarch64.witness.rsaVerifySafe
#check_witness rind.aarch64.rsa_sha1_verify_panic_free using rind.aarch64.witness.rsaSha1VerifySafe
#bv_witness rind.aarch64.rsa_sha512_verify_panic_free using discharge_witness_rsaSha512VerifySafe with [aapcs64_call.vgsha512]
#bv_witness rind.aarch64.rsa_signature_from_pkcs1_spec using discharge_rsaFromPkcs1
#bv_witness rind.aarch64.rsa_signature_from_spki_spec using discharge_rsaSpki
#bv_witness rind.aarch64.rsa_private_key_new_spec using discharge_rsaPrivateNew
#bv_witness rind.aarch64.signing_key_from_components_spec using discharge_signingComponents
#check_witness rind.aarch64.private_op_spec using rind.aarch64.witness.rsaPrivate
#bv_witness rind.aarch64.sign_pkcs1_sha2_spec using rind.aarch64.witness.rsaSign with [aapcs64_call.sha256]
#bv_witness rind.aarch64.sign_pss_sha2_spec using rind.aarch64.witness.rsaSignPss with [aapcs64_call.sha256]
#bv_witness rind.aarch64.rsa_pkcs1_sign_spec using discharge_witness_rsaGeneric with [aapcs64_call.sha256]
#bv_witness rind.aarch64.rsa_pss_sign_spec using discharge_witness_rsaGenericPss with [aapcs64_call.sha256]
#bv_witness rind.aarch64.rsa_pss_with_sign_spec using rind.aarch64.witness.signPssWith with [aapcs64_call.sha256]
#check_witness rind.aarch64.rsa_pkcs1_sha256_sign_spec using rind.aarch64.witness.rsaSignApi
#check_witness rind.aarch64.rsa_pkcs1_sha256_sign_panic_free using rind.aarch64.witness.rsaSignSafe
#bv_witness rind.aarch64.rsa_pkcs1_sha384_sign_spec using discharge_witness_rsaSignLong with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.rsa_pkcs1_sha384_sign_panic_free using discharge_witness_rsaSignLongSafe with [
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.rsa_pkcs1_sha512_sign_spec using discharge_witness_rsaSignLong with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.rsa_pkcs1_sha512_sign_panic_free using discharge_witness_rsaSignLongSafe with [
    rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.rsa_pss_sha256_sign_spec using rind.aarch64.witness.rsaSignApiPss
#check_witness rind.aarch64.rsa_pss_sha256_sign_panic_free using rind.aarch64.witness.rsaSignSafePss
#bv_witness rind.aarch64.rsa_pss_sha384_sign_spec using discharge_witness_rsaPss384 with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.rsa_pss_sha384_sign_panic_free using discharge_witness_rsaPss384Safe with [
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.rsa_pss_sha512_sign_spec using discharge_witness_rsaPss512 with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.rsa_pss_sha512_sign_panic_free using discharge_witness_rsaPss512Safe with [
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.rsa_key_pair_from_pkcs1_spec using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_key_pair_from_pkcs1_panic_free using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_key_pair_from_pkcs8_spec using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_key_pair_from_pkcs8_panic_free using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_key_pair_from_components_spec using discharge_rsaLoadComponents
#bv_witness rind.aarch64.rsa_key_pair_from_components_panic_free using discharge_rsaLoadComponents
#bv_witness rind.aarch64.rsa_legacy_key_pair_from_pkcs8_spec using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_legacy_key_pair_from_pkcs1_spec using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_legacy_key_pair_from_pkcs8_oaep_spec using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_legacy_key_pair_from_components_spec using discharge_rsaLoadComponents
#bv_witness rind.aarch64.rsa_legacy_from_spki_oaep_load_spec using discharge_rsaLoad
#bv_witness rind.aarch64.signing_key_from_pkcs1_der_spec using discharge_rsaLoad
#bv_witness rind.aarch64.signing_key_from_pkcs8_der_spec using discharge_rsaLoad
#check_witness rind.aarch64.signing_public_key_spec using rind.aarch64.witness.signingPublic
#check_witness rind.aarch64.signing_modulus_len_bytes_spec using rind.aarch64.witness.signingWidth
#bv_witness rind.aarch64.rsa_signature_from_pkcs1_load_spec using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_signature_from_components_spec using discharge_rsaComponents
#bv_witness rind.aarch64.rsa_signature_from_components_panic_free using discharge_rsaComponentsSafe
#bv_witness rind.aarch64.rsa_signature_from_spki_load_spec using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_signature_from_pkcs1_panic_free using discharge_rsaLoad
#bv_witness rind.aarch64.rsa_signature_from_spki_panic_free using discharge_rsaLoad
