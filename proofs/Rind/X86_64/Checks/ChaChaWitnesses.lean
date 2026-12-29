module
import Rind.X86_64.ChaCha20Audit
import Rind.X86_64.ChaCha20Poly1305Audit
import Rind.X86_64.ChaChaWitnesses
import Rind.X86_64.VgChaCha20Ct
import Rind.X86_64.VgChaCha20Poly1305Ct
import Rind.X86_64.VgPoly1305Ct
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.Aes.FunsExternal
import all Rind.X86_64.ChaCha20.FunsExternal
import all Rind.X86_64.FunsExternal

open rind.x86_64

open Aeneas Aeneas.Std Result rind.x86_64.chacha20 in
theorem rind.x86_64.witness.randomNonceSeal
    (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hc : ∃ t, low.x86_64.cpu.HaveIfmaForVgChaCha20Poly1305.check_seal 0#usize = ok (some t))
    (hs : ∃ s, low.x86_64.cpu.HaveSse41.check = ok s) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec := by
  have h := witness.sealsZero ⟨he, hs, hc⟩
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  have room : 16 ≤ Usize.max := by
    rcases Usize.bounds_eq with w | w <;> simp [w, U32.max_eq, U64.max_eq]
  exact ⟨⟨⟨Array.repeat 32#usize 0#u8⟩⟩, witness.emptyBytes, ⟨witness.emptyBytes⟩, h,
    by decide, room, r, out, hr, trivial⟩

#check_witness rind.x86_64.x25519_shared_secret using rind.x86_64.witness.bytes32
#check_witness rind.x86_64.p256_shared_secret using rind.x86_64.witness.bytes32
#check_witness rind.x86_64.p384_shared_secret using rind.x86_64.witness.bytes48
#check_witness rind.x86_64.chacha20_new using rind.x86_64.witness.chachaKey
#check_witness rind.x86_64.chachaapi.chacha20_new using rind.x86_64.chachaapi.witness.chachaKey
#check_witness rind.x86_64.chacha20_mask using rind.x86_64.witness.mask
#check_witness rind.x86_64.chachaapi.chacha20_mask using rind.x86_64.chachaapi.witness.mask
#check_witness rind.x86_64.chacha20_apply_keystream using rind.x86_64.witness.chachaCipher
#check_witness rind.x86_64.poly_simd.Unbounded.mac_spec using rind.x86_64.witness.polyUnbounded
#check_witness rind.x86_64.chacha20_poly1305_sealer using rind.x86_64.witness.chachaSealer
#check_witness rind.x86_64.chachaapi.chacha20_poly1305_sealer using rind.x86_64.witness.chachaApiSealer
#check_witness rind.x86_64.generic.cipher_spec using rind.x86_64.witness.chachaGeneric
#check_witness rind.x86_64.chacha20_poly1305_new using rind.x86_64.witness.chachaKey
#check_witness rind.x86_64.chachaapi.chacha20_poly1305_new using rind.x86_64.chachaapi.witness.chachaKey
#check_witness rind.x86_64.chacha20_poly1305_seal using rind.x86_64.witness.chachaSeal
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chachaapi.chacha20_poly1305_seal using rind.x86_64.witness.chachaApiSeal
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chacha20_poly1305_seal_append_tag using rind.x86_64.witness.chachaSealAppendTag
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chachaapi.chacha20_poly1305_seal_append_tag using rind.x86_64.witness.chachaApiSealAppendTag
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chacha20_poly1305_seal_append_tag_vec using rind.x86_64.witness.chachaSealVec
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chachaapi.chacha20_poly1305_seal_append_tag_vec using rind.x86_64.witness.chachaApiSealVec
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chacha20_poly1305_open_separate_tag using rind.x86_64.witness.chachaOpenTag
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chachaapi.chacha20_poly1305_open_separate_tag using rind.x86_64.witness.chachaApiOpenTag
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chacha20_poly1305_open using rind.x86_64.witness.chachaOpen
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chachaapi.chacha20_poly1305_open using rind.x86_64.witness.chachaApiOpen
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.randomized_nonce_key_new using rind.x86_64.witness.bytes32
#check_witness rind.x86_64.randomized_nonce_key_seal_append_tag_vec using rind.x86_64.witness.randomNonceSeal
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.randomized_nonce_key_open using rind.x86_64.witness.randomNonceOpen
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.one_pass using rind.x86_64.witness.onePass
#check_witness rind.x86_64.seal_ifma_spec using rind.x86_64.witness.sealIfma
#check_witness rind.x86_64.open_ifma_spec using rind.x86_64.witness.openIfma
#check_witness rind.x86_64.seals using rind.x86_64.witness.sealsDispatch
#check_witness rind.x86_64.opens using rind.x86_64.witness.opensDispatch
#check_witness rind.x86_64.seals_separate using rind.x86_64.witness.sealSeparate
#check_witness rind.x86_64.opens_separate using rind.x86_64.witness.openSeparate
#check_witness rind.x86_64.MlKemCoding.from_message_bits_spec using rind.x86_64.witness.bytes32
#check_witness rind.x86_64.vg_chacha20_init_ct using rind.x86_64.vg_chacha20_init_ct.witness
#check_witness rind.x86_64.vg_chacha20_apply_avx2_ct using rind.x86_64.vg_chacha20_apply_avx2_ct.witness
#check_witness rind.x86_64.vg_chacha20_apply_avx512vl_ct using rind.x86_64.vg_chacha20_apply_avx512vl_ct.witness
#check_witness rind.x86_64.vg_poly1305_update_avx2_ct using rind.x86_64.vg_poly1305_update_avx2_ct.witness
#check_witness rind.x86_64.vg_poly1305_update_ifma_ct using rind.x86_64.vg_poly1305_update_ifma_ct.witness
#check_witness rind.x86_64.vg_chacha20_poly1305_seal_ifma_ct using rind.x86_64.vg_chacha20_poly1305_seal_ifma_ct.witness
#check_witness rind.x86_64.vg_chacha20_poly1305_open_ifma_ct using rind.x86_64.vg_chacha20_poly1305_open_ifma_ct.witness
#check_witness rind.x86_64.XWing.xwing_parse_ciphertext using rind.x86_64.witness.chachaKey
#check_witness rind.x86_64.chacha20_poly1305_open_panic_free using rind.x86_64.witness.chachaOpen
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.chacha20_poly1305_open_separate_tag_panic_free using rind.x86_64.witness.chachaOpenTag
  with [sysv_x86_64_call.vgchacha20poly1305]
#check_witness rind.x86_64.randomized_nonce_key_open_panic_free using rind.x86_64.witness.randomNonceOpen
  with [sysv_x86_64_call.vgchacha20poly1305]
