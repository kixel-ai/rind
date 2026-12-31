module
import Rind.Aarch64.ChaCha20Audit
import Rind.Aarch64.ChaCha20Poly1305Audit
import Rind.Aarch64.ChaCha20StreamApi
import Rind.Aarch64.ChaChaWitnesses
import Rind.Aarch64.VgChaCha20Ct
import Rind.Aarch64.VgChaCha20Poly1305Ct
import Rind.Aarch64.WitnessMarks
import Rind.BvWitness
import all Rind.Aarch64.Checks.BvCertificates
import all Rind.Aarch64.Aes.FunsExternal
import all Rind.Aarch64.ChaCha20.FunsExternal
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

open rind.aarch64

open Aeneas Aeneas.Std Result rind.aarch64.chacha20 in
theorem rind.aarch64.witness.randomNonceSeal
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hc : ∃ t, low.aarch64.cpu.HaveSve2.check = ok (some t)) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec :=
  witness.randomNonceSealOfEmpty (witness.sealsZero ⟨he, hc⟩) hf

open Aeneas Aeneas.Std Result rind.aarch64.chacha20 in
theorem rind.aarch64.witness.randomNonceSealTag
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hc : ∃ t, low.aarch64.cpu.HaveSve2.check = ok (some t)) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_separate_tag :=
  witness.randomNonceSealTagOfEmpty (witness.sealsZero ⟨he, hc⟩) hf

#check_witness rind.aarch64.chacha20_stream using rind.aarch64.witness.chachaStream
#check_witness rind.aarch64.chacha20_stream_apply_spec using rind.aarch64.witness.chachaStreamApply
#check_witness rind.aarch64.chacha20_stream_wiped using rind.aarch64.witness.chachaStreamWiped
#check_witness rind.aarch64.x25519_shared_secret using rind.aarch64.witness.bytes32
#check_witness rind.aarch64.p256_shared_secret using rind.aarch64.witness.bytes32
#check_witness rind.aarch64.p384_shared_secret using rind.aarch64.witness.bytes48
#check_witness rind.aarch64.chacha20_new using rind.aarch64.witness.chachaKey
#check_witness rind.aarch64.chacha20_mask using rind.aarch64.witness.mask
#check_witness rind.aarch64.MlKemCoding.from_message_bits_spec using rind.aarch64.witness.bytes32
#check_witness rind.aarch64.chacha20_poly1305_seal_sve2_spec using rind.aarch64.witness.sealSve2
#check_witness rind.aarch64.chacha20_poly1305_open_sve2_spec using rind.aarch64.witness.openSve2
#check_witness rind.aarch64.chacha20_poly1305_seal_neon_spec using rind.aarch64.witness.sealNeon
#check_witness rind.aarch64.chacha20_poly1305_open_neon_spec using rind.aarch64.witness.openNeon
#check_witness rind.aarch64.chacha20_poly1305_seal_aws_lc_spec using rind.aarch64.witness.sealAwsLc
#check_witness rind.aarch64.chacha20_poly1305_open_aws_lc_spec using rind.aarch64.witness.openAwsLc
#check_witness rind.aarch64.seals using rind.aarch64.witness.sealsDispatch
#check_witness rind.aarch64.opens using rind.aarch64.witness.opensDispatch
#check_witness rind.aarch64.seals_aad using rind.aarch64.witness.sealsAad
#check_witness rind.aarch64.opens_aad using rind.aarch64.witness.opensAad
#check_witness rind.aarch64.chacha20_poly1305_new using rind.aarch64.witness.chachaKey
#bv_witness rind.aarch64.chacha20_poly1305_seal using rind.aarch64.witness.chachaSeal with [aapcs64_call.vgchacha20poly1305]
#bv_witness rind.aarch64.chacha20_poly1305_seal_append_tag using rind.aarch64.witness.chachaSealAppendTag with [aapcs64_call.vgchacha20poly1305]
#bv_witness rind.aarch64.chacha20_poly1305_seal_append_tag_vec using rind.aarch64.witness.chachaSealVec with [aapcs64_call.vgchacha20poly1305]
#bv_witness rind.aarch64.chacha20_poly1305_open_separate_tag using rind.aarch64.witness.chachaOpenTag with [aapcs64_call.vgchacha20poly1305]
#bv_witness rind.aarch64.chacha20_poly1305_open using rind.aarch64.witness.chachaOpen with [aapcs64_call.vgchacha20poly1305]
#check_witness rind.aarch64.randomized_nonce_key_new using rind.aarch64.witness.bytes32
#bv_witness rind.aarch64.randomized_nonce_key_seal_append_tag_vec using rind.aarch64.witness.randomNonceSeal with [
    aapcs64_call.vgchacha20poly1305]
#bv_witness rind.aarch64.randomized_nonce_key_seal_separate_tag using rind.aarch64.witness.randomNonceSealTag with [
    aapcs64_call.vgchacha20poly1305]
#bv_witness rind.aarch64.randomized_nonce_key_open using rind.aarch64.witness.randomNonceOpen with [aapcs64_call.vgchacha20poly1305]
#check_witness rind.aarch64.chacha20_apply_keystream using rind.aarch64.witness.chachaCipher
#check_witness rind.aarch64.poly_simd.Unbounded.mac_spec using rind.aarch64.witness.polyUnbounded
#check_witness rind.aarch64.chacha20_poly1305_sealer using rind.aarch64.witness.chachaSealer
#check_witness rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct using rind.aarch64.vg_chacha20_poly1305_seal_sve2_ct.witness
#check_witness rind.aarch64.vg_chacha20_poly1305_open_sve2_ct using rind.aarch64.vg_chacha20_poly1305_open_sve2_ct.witness
#check_witness rind.aarch64.vg_chacha20_init_ct using rind.aarch64.vg_chacha20_init_ct.witness
#check_witness rind.aarch64.vg_chacha20_apply_neon_ct using rind.aarch64.vg_chacha20_apply_neon_ct.witness
#check_witness rind.aarch64.vg_chacha20_apply_sve2_ct using rind.aarch64.vg_chacha20_apply_sve2_ct.witness
#check_witness rind.aarch64.vg_chacha20_poly1305_seal_neon_ct using rind.aarch64.vg_chacha20_poly1305_seal_neon_ct.witness
#check_witness rind.aarch64.vg_chacha20_poly1305_open_neon_ct using rind.aarch64.vg_chacha20_poly1305_open_neon_ct.witness
#bv_witness rind.aarch64.chacha20_poly1305_open_panic_free using rind.aarch64.witness.chachaOpen with [aapcs64_call.vgchacha20poly1305]
#bv_witness rind.aarch64.chacha20_poly1305_open_separate_tag_panic_free using rind.aarch64.witness.chachaOpenTag with [
    aapcs64_call.vgchacha20poly1305]
#bv_witness rind.aarch64.randomized_nonce_key_open_panic_free using rind.aarch64.witness.randomNonceOpen with [aapcs64_call.vgchacha20poly1305]
