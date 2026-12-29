module
import Rind.Aarch64.ChaCha20Poly1305Audit
import all Rind.Aarch64.Abi.VgMlKem
import Rind.Aarch64.Generated.S2nBignum
import Rind.Aarch64.Generated.S2nCurve25519
import Rind.Aarch64.Generated.S2nNist
import Rind.Aarch64.VgCurveAudit
import Rind.Aarch64.VgSha512Audit
import Rind.Aarch64.WitnessMarks
import Rind.BvWitness
import all Rind.Aarch64.Aes.FunsExternal
import all Rind.Aarch64.ChaCha20.FunsExternal
import all Rind.Aarch64.Checks.BvCertificates
import all Rind.Aarch64.Curve25519.AssemblyExternal
import all Rind.Aarch64.FunsExternal
import all Rind.Aarch64.Nist.AssemblyExternal
import all Rind.FunsExternal

open rind.aarch64

private theorem discharge_witness_hpkeDh (h : Sha512Checks) :
    hypotheses_of% kdf.shared_secret_dh_spec := witness.hpkeDh (runsSha512 h)

private theorem discharge_witness_hpkeExport (h : Sha512Checks) :
    hypotheses_of% kdf.exporter_export_spec := witness.hpkeExport (runsSha512 h)

private theorem discharge_witness_hpke_context_export_spec (h : Sha512Checks) :
    hypotheses_of% kdf.context_export_spec := witness.hpke.context_export_spec (runsSha512 h)

private theorem discharge_witness_hpke_sender_seal_spec (h : Sha512Checks)
    (hs : witness.SealFacts) :
    hypotheses_of% kdf.sender_seal_spec := witness.hpke.sender_seal_spec (runsSha512 h) hs

private theorem discharge_witness_hpke_sender_seal_separate_spec (h : Sha512Checks)
    (hs : witness.SealFacts) :
    hypotheses_of% kdf.sender_seal_separate_spec := witness.hpke.sender_seal_separate_spec (runsSha512 h) hs

private theorem discharge_witness_hpke_recipient_open_spec (h : Sha512Checks)
    (hs : witness.OpenFacts) :
    hypotheses_of% kdf.recipient_open_spec := witness.hpke.recipient_open_spec (runsSha512 h) hs

private theorem discharge_witness_hpke_recipient_open_separate_spec (h : Sha512Checks)
    (hs : witness.OpenFacts) :
    hypotheses_of% kdf.recipient_open_separate_spec := witness.hpke.recipient_open_separate_spec (runsSha512 h) hs

private theorem discharge_witness_hpkeExporterSchedule (h : Sha512Checks) :
    hypotheses_of% kdf.exporter_schedule_spec := witness.hpkeExporterSchedule (runsSha512 h)

private theorem discharge_witness_hpkeSchedule (h : Sha512Checks) :
    hypotheses_of% kdf.schedule_spec := witness.hpkeSchedule (runsSha512 h)

private theorem discharge_witness_hpke_sender_result (h : Runs) (h3 : RunsSha3)
    (hm : witness.kem.Mcdt) (h5 : Sha512Checks) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% setup.sender_result := witness.hpke.sender_result h h3 hm (runsSha512 h5) hf

private theorem discharge_witness_hpke_recipient_result (h : Runs) (h5 : Sha512Checks) :
    hypotheses_of% setup.recipient_result := witness.hpke.recipient_result h (runsSha512 h5)

private theorem discharge_witness_hpke_dh_derive_p256 (h : Runs) (hv : P256Checks)
    (h2 : witness.Sha256Checks) :
    hypotheses_of% setup.dh_derive_p256 := witness.hpke.dh_derive_p256 h (runsP256 hv) h2

private theorem discharge_witness_hpke_dh_derive_p384 (h : Runs) (hv : P384Checks)
    (h5 : Sha512Checks) :
    hypotheses_of% setup.dh_derive_p384 := witness.hpke.dh_derive_p384 h (runsP384 hv) (runsSha512 h5)

private theorem discharge_witness_hpke_dh_derive_p521 (h : Runs) (h5 : Sha512Checks) :
    hypotheses_of% setup.dh_derive_p521 := witness.hpke.dh_derive_p521 h (runsSha512 h5)

private theorem discharge_witness_hpke_dh_decap_result (h : Runs) (h5 : Sha512Checks) :
    hypotheses_of% setup.dh_decap_result := witness.hpke.dh_decap_result h (runsSha512 h5)

private theorem discharge_witness_hpke_first_seal (h : Sha512Checks) (hs : witness.SealFacts) :
    hypotheses_of% setup.first_seal := witness.hpke.first_seal (runsSha512 h) hs

private theorem discharge_witness_hpke_first_open (h : Sha512Checks) (hs : witness.OpenFacts) :
    hypotheses_of% setup.first_open := witness.hpke.first_open (runsSha512 h) hs

private theorem discharge_witness_hpke_export_context (h : Sha512Checks) :
    hypotheses_of% setup.export_context := witness.hpke.export_context (runsSha512 h)

private theorem discharge_witness_hpke_export_only (h : Sha512Checks) :
    hypotheses_of% setup.export_only := witness.hpke.export_only (runsSha512 h)

private theorem discharge_witness_hpke_decapDh (h : Runs) (hh : Held) (h5 : Sha512Checks) :
    hypotheses_of% constructors.decap_dh_panic_free := witness.hpke.decapDh h hh (runsSha512 h5)

private theorem discharge_witness_hpke_load_nist (h : Runs) (hv : P256Checks) :
    hypotheses_of% constructors.load_nist := witness.hpke.load_nist h (runsP256 hv)

private theorem discharge_witness_hpke_derive_p256 (h : Runs) (hv : P256Checks) (h2 : witness.Sha256Checks) :
    hypotheses_of% constructors.derive_p256 := witness.hpke.derive_p256 h (runsP256 hv) h2

private theorem discharge_witness_hpke_derive_p384 (h : Runs) (hv : P384Checks) (h5 : Sha512Checks) :
    hypotheses_of% constructors.derive_p384 := witness.hpke.derive_p384 h (runsP384 hv) (runsSha512 h5)

private theorem discharge_witness_hpke_derive_p521 (h : Runs) (h5 : Sha512Checks) :
    hypotheses_of% constructors.derive_p521 := witness.hpke.derive_p521 h (runsSha512 h5)

private theorem discharge_witness_hpke_decap_dh (h : Runs) (hh : Held) (h5 : Sha512Checks) :
    hypotheses_of% constructors.decap_dh := witness.hpke.decap_dh h hh (runsSha512 h5)

#bv_witness rind.aarch64.kdf.shared_secret_dh_spec using discharge_witness_hpkeDh with [rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.kdf.shared_secret_kem_spec using rind.aarch64.witness.hpkeKem
#bv_witness rind.aarch64.kdf.exporter_export_spec using discharge_witness_hpkeExport with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.context_export_spec using discharge_witness_hpke_context_export_spec with [
    rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.kdf.sealing_step_spec using rind.aarch64.witness.hpke.sealing_step_spec
#check_witness rind.aarch64.kdf.labeled_derive_seed_spec using rind.aarch64.witness.hpke.labeled_derive_seed_spec
#bv_witness rind.aarch64.kdf.sender_seal_spec using discharge_witness_hpke_sender_seal_spec with [
    compress_aligned_spec, aapcs64_call.sha1, aapcs64_call.sha256, aapcs64_call.vgchacha20poly1305,
    aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.sender_seal_separate_spec using discharge_witness_hpke_sender_seal_separate_spec with [
    compress_aligned_spec, aapcs64_call.sha1, aapcs64_call.sha256, aapcs64_call.vgchacha20poly1305,
    aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.recipient_open_spec using discharge_witness_hpke_recipient_open_spec with [
    compress_aligned_spec, aapcs64_call.sha1, aapcs64_call.sha256, aapcs64_call.vgchacha20poly1305,
    aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.recipient_open_separate_spec using discharge_witness_hpke_recipient_open_separate_spec with [
    compress_aligned_spec, aapcs64_call.sha1, aapcs64_call.sha256, aapcs64_call.vgchacha20poly1305,
    aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.recipient_open_panic_free using discharge_witness_hpke_recipient_open_spec with [
    compress_aligned_spec, aapcs64_call.sha1, aapcs64_call.sha256, aapcs64_call.vgchacha20poly1305,
    aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.exporter_schedule_spec using discharge_witness_hpkeExporterSchedule with [
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.schedule_spec using discharge_witness_hpkeSchedule with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.setup.sender_result using discharge_witness_hpke_sender_result with [
    rind.aarch64.aapcs64_call.vgsha512, mlkem_basemul_k2_generated, mlkem_basemul_k3_generated,
    mlkem_basemul_k4_generated, mlkem_compress_d10_generated, mlkem_compress_d11_generated,
    mlkem_compress_d4_generated, mlkem_compress_d5_generated, mlkem_intt_generated,
    mlkem_mulcache_compute_generated, mlkem_ntt_generated, mlkem_reduce_generated,
    mlkem_rej_uniform_vartime_generated, sha3_keccak2_f1600_spec_generated,
    sha3_keccak4_f1600_alt_spec_generated, sha3_keccak4_f1600_spec_generated,
    sha3_keccak_f1600_alt_spec_generated, sha3_keccak_f1600_spec_generated,
    rind.aarch64.aapcs64_call.vgmlkem]
#bv_witness rind.aarch64.setup.recipient_result using discharge_witness_hpke_recipient_result with [
    rind.aarch64.aapcs64_call.vgsha512, bignum_add_p384_spec_generated,
    bignum_demont_p384_spec_generated, bignum_eq_spec_generated, bignum_inv_p384_spec_generated,
    bignum_montmul_p384_spec_generated, bignum_montsqr_p384_spec_generated,
    bignum_mux_unchecked_spec_generated, bignum_neg_p384_spec_generated,
    bignum_tomont_p384_spec_generated, p384_montjscalarmul_spec_generated]
#check_witness rind.aarch64.HpkeHacl.sender_x25519 using rind.aarch64.witness.hpke.sender_x25519
#check_witness rind.aarch64.HpkeHacl.recipient_x25519 using rind.aarch64.witness.hpke.recipient_x25519 with [
  curve25519_x25519base_spec_generated]
#check_witness rind.aarch64.setup.recipient_panic_free using rind.aarch64.witness.hpke.recipient_panic_free
#check_witness rind.aarch64.setup.x25519_parse using rind.aarch64.witness.hpke.x25519_parse
#check_witness rind.aarch64.setup.p256_parse using rind.aarch64.witness.hpke.p256_parse
#check_witness rind.aarch64.setup.agreement_spki_panic_free using rind.aarch64.witness.hpke.agreementSpki
#check_witness rind.aarch64.setup.p384_parse using rind.aarch64.witness.hpke.x25519_parse
#check_witness rind.aarch64.setup.p521_parse using rind.aarch64.witness.hpke.x25519_parse
#check_witness rind.aarch64.setup.recipient_length using rind.aarch64.witness.hpke.recipient_length
#check_witness rind.aarch64.setup.recipient_hybrid using rind.aarch64.witness.hpke.recipient_hybrid
#check_witness rind.aarch64.setup.dh_pair using rind.aarch64.witness.hpke.dh_pair
#check_witness rind.aarch64.setup.dh_derive_x25519 using rind.aarch64.witness.hpke.dh_derive_x25519
#bv_witness rind.aarch64.setup.dh_derive_p256 using discharge_witness_hpke_dh_derive_p256 with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.setup.dh_derive_p384 using discharge_witness_hpke_dh_derive_p384 with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.setup.dh_derive_p521 using discharge_witness_hpke_dh_derive_p521 with [aapcs64_call.vgsha512]
#check_witness rind.aarch64.setup.recipient_parse using rind.aarch64.witness.hpke.recipient_parse
#bv_witness rind.aarch64.setup.dh_decap_result using discharge_witness_hpke_dh_decap_result with [
    rind.aarch64.aapcs64_call.vgsha512, bignum_add_p384_spec_generated,
    bignum_demont_p384_spec_generated, bignum_eq_spec_generated, bignum_inv_p384_spec_generated,
    bignum_montmul_p384_spec_generated, bignum_montsqr_p384_spec_generated,
    bignum_mux_unchecked_spec_generated, bignum_neg_p384_spec_generated,
    bignum_tomont_p384_spec_generated, p384_montjscalarmul_spec_generated]
#check_witness rind.aarch64.setup.dh_encap_result using rind.aarch64.witness.hpke.dh_encap_result
#check_witness rind.aarch64.setup.pq_public using rind.aarch64.witness.hpke.pq_public
#check_witness rind.aarch64.setup.pq_ciphertext using rind.aarch64.witness.hpke.pq_ciphertext
#check_witness rind.aarch64.setup.pq_encap_result using rind.aarch64.witness.hpke.pq_public
#check_witness rind.aarch64.setup.pq_decap_result using rind.aarch64.witness.hpke.pq_decap_result
#check_witness rind.aarch64.setup.mlkem_seed using rind.aarch64.witness.hpke.mlkem_seed
#check_witness rind.aarch64.setup.xwing_seed using rind.aarch64.witness.hpke.xwing_seed
#check_witness rind.aarch64.setup.mlkem_bad_length using rind.aarch64.witness.hpke.mlkem_bad_length
#check_witness rind.aarch64.setup.xwing_bad_length using rind.aarch64.witness.hpke.xwing_bad_length
#check_witness rind.aarch64.setup.scalar_bytes using rind.aarch64.witness.hpke.scalar_bytes
#check_witness rind.aarch64.setup.dh_private using rind.aarch64.witness.hpke.dh_private
#bv_witness rind.aarch64.setup.first_seal using discharge_witness_hpke_first_seal with [
    compress_aligned_spec, aapcs64_call.sha1, aapcs64_call.sha256, aapcs64_call.vgchacha20poly1305,
    aapcs64_call.vgsha512]
#bv_witness rind.aarch64.setup.first_open using discharge_witness_hpke_first_open with [
    compress_aligned_spec, aapcs64_call.sha1, aapcs64_call.sha256, aapcs64_call.vgchacha20poly1305,
    aapcs64_call.vgsha512]
#bv_witness rind.aarch64.setup.export_context using discharge_witness_hpke_export_context with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.setup.export_only using discharge_witness_hpke_export_only with [rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.constructors.generate_result using rind.aarch64.witness.hpke.generate_result
#check_witness rind.aarch64.constructors.encapsulated_from_bytes_panic_free using rind.aarch64.witness.hpke.parseEncapsulated
#check_witness rind.aarch64.constructors.parse_dh_panic_free using rind.aarch64.witness.hpke.parseDh
#check_witness rind.aarch64.constructors.mlkem_keys_panic_free using rind.aarch64.witness.hpke.mlkemKeys
#check_witness rind.aarch64.constructors.xwing_keys_panic_free using rind.aarch64.witness.hpke.xwingKeys
#bv_witness rind.aarch64.constructors.decap_dh_panic_free using discharge_witness_hpke_decapDh with [aapcs64_call.vgsha512]
#check_witness rind.aarch64.constructors.mlkem_decap_panic_free using rind.aarch64.witness.hpke.mlkem_decap_panic_free
#check_witness rind.aarch64.constructors.xwing_decap_panic_free using rind.aarch64.witness.hpke.xwing_decap_panic_free with [
  curve25519_x25519base_spec_generated,
  mlkem_tobytes_generated,
  mlkem_tomont_generated]
#check_witness rind.aarch64.constructors.parse using rind.aarch64.witness.hpke.parse
#check_witness rind.aarch64.constructors.from_bytes using rind.aarch64.witness.hpke.from_bytes with [curve25519_x25519base_spec_generated]
#check_witness rind.aarch64.constructors.load_x25519 using rind.aarch64.witness.hpke.load_x25519
#check_witness rind.aarch64.constructors.load_x25519_panic_free using rind.aarch64.witness.hpke.load_x25519
#bv_witness rind.aarch64.constructors.load_nist using discharge_witness_hpke_load_nist with [
    aapcs64_call.vgp256, bignum_add_p256_spec_generated, bignum_demont_p256_spec_generated,
    bignum_eq_spec_generated, bignum_mod_n256_spec_generated,
    bignum_montmul_p256_spec_generated, bignum_montsqr_p256_spec_generated,
    bignum_tomont_p256_spec_generated, p256_scalarmulbase_spec_generated]
#bv_witness rind.aarch64.constructors.load_nist_panic_free using discharge_witness_hpke_load_nist with [
    aapcs64_call.vgp256, bignum_add_p256_spec_generated, bignum_demont_p256_spec_generated,
    bignum_eq_spec_generated, bignum_mod_n256_spec_generated,
    bignum_montmul_p256_spec_generated, bignum_montsqr_p256_spec_generated,
    bignum_tomont_p256_spec_generated, p256_scalarmulbase_spec_generated]
#check_witness rind.aarch64.constructors.load_pq_result using rind.aarch64.witness.hpke.load_pq_result
#check_witness rind.aarch64.constructors.parse_pq_result using rind.aarch64.witness.hpke.parse_pq_result
#check_witness rind.aarch64.constructors.derive_x25519 using rind.aarch64.witness.hpke.derive_x25519
#bv_witness rind.aarch64.constructors.derive_p256 using discharge_witness_hpke_derive_p256 with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.constructors.derive_p384 using discharge_witness_hpke_derive_p384 with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.constructors.derive_p521 using discharge_witness_hpke_derive_p521 with [aapcs64_call.vgsha512]
#check_witness rind.aarch64.constructors.derive_mlkem_result using rind.aarch64.witness.hpke.derive_mlkem_result
#check_witness rind.aarch64.constructors.derive_xwing_result using rind.aarch64.witness.hpke.derive_xwing_result
#check_witness rind.aarch64.constructors.encap_dh using rind.aarch64.witness.hpke.encap_dh
#bv_witness rind.aarch64.constructors.decap_dh using discharge_witness_hpke_decap_dh with [aapcs64_call.vgsha512]
#check_witness rind.aarch64.constructors.mlkem_encap_result using rind.aarch64.witness.hpke.mlkem_encap_result
#check_witness rind.aarch64.constructors.mlkem_decap_result using rind.aarch64.witness.hpke.mlkem_decap_result
#check_witness rind.aarch64.constructors.xwing_encap_result using rind.aarch64.witness.hpke.xwing_encap_result with [
    mlkem_tobytes_generated,
    mlkem_tomont_generated]
#check_witness rind.aarch64.constructors.xwing_decap using rind.aarch64.witness.hpke.xwing_decap with [
    curve25519_x25519base_spec_generated,
    mlkem_tobytes_generated,
    mlkem_tomont_generated]
