module
public import Rind.Armv7.HpkeConstructors
import Rind.Armv7.WitnessMarks
import Rind.BvAxioms
-- Inspect the private bv_decide declarations behind the exported proofs.
import all Rind.Aes
import all Rind.AesInverse
import all Rind.AesRoundtrip
import all Rind.Armv7.AesGcm
import all Rind.Armv7.AesHw
import all Rind.Armv7.AesNohw
import all Rind.Armv7.AesNohwCtr
import all Rind.Armv7.AesNohwKey
import all Rind.Armv7.AesNohwLanes
import all Rind.Armv7.AesNohwRound
import all Rind.Armv7.GhashFold
import all Rind.Armv7.GhashNohw
import all Rind.Armv7.HaclPoly1305Block
import all Rind.Armv7.Poly1305Bytes
import all Rind.Armv7.Poly1305Key
import all Rind.FunsExternal
import all Rind.Armv7.FunsExternal
public import Rind.Armv7.AeadWitnesses
public import Rind.Armv7.AgreementKeyWitnesses
public import Rind.Armv7.DigestWitnesses
@[expose] public section
set_option rind.requireWitness true
open rind.armv7

/-! What HPKE's theorems on armv7 rest on, each with a witness that its
hypotheses hold together. The witnesses use the benchmarked suite, except that
decapsulation uses P-384: with scalar one its shared secret is the generator,
so the witness reaches a successful setup, where an X25519 shared secret would
have to be computed to show it is not zero. -/

namespace rind.armv7.witness.hpke
open Aeneas Aeneas.Std Result rind.spec
open rind.armv7.setup rind.armv7.curves rind.armv7.kdf rind.armv7.aes rind.armv7.symmetric

private abbrev emptyBytes : Slice U8 := (Array.repeat 0#usize 0#u8).to_slice
private abbrev secret : Slice U8 := (Array.repeat 32#usize 0#u8).to_slice
private abbrev x : high.hpke.Kem :=
  ⟨32#u16, toStr "DHKEM(X25519, HKDF-SHA256)", .Dh constructors.x25519, 32#usize⟩
private abbrev p384 : high.hpke.Kem :=
  ⟨17#u16, toStr "DHKEM(P-384, HKDF-SHA384)", .Dh constructors.p384, 48#usize⟩
private abbrev suite : high.hpke.Suite := ⟨⟨1#u16, .HMAC_SHA256⟩, ⟨1#u16, aead.AES_128_GCM⟩⟩
private abbrev dhPub (key : high.agreement.PrivateKey) : high.hpke.PublicKey :=
  ⟨p384, .Dh key.public constructors.p384⟩
private abbrev basePoint := ((Array.repeat 32#usize 0#u8).set 0#usize 9#u8).to_slice
private abbrev baseX25519 : curve25519.mid.x25519.PublicKey := (Array.repeat 4#usize 0#u64).set 0#usize 9#u64

private theorem hmac256 (h : HashChecks) : RunsHmac .HMAC_SHA256 :=
  ⟨h.1, sha256Blocks h.1 h.2.1 h.2.2.1 h.2.2.2⟩

private theorem hpkeAes (h : RunsAesGcm) : HpkeAead suite.aead.algorithm (KeyReady .AES_128) :=
  .aes .AES_128 h _ (.inl ⟨rfl, rfl⟩)

theorem schedule (h : HashChecks) (ha : RunsAesGcm) : hypotheses_of% kdf.schedule_spec := by
  obtain ⟨sh, hs⟩ := WP.spec_exists (shared_secret_kem_spec x secret (by decide))
  exact ⟨.HMAC_SHA256, hmac256 h, suite, rfl, x, _, sh, hs, emptyBytes, by decide, _, hpkeAes ha, trivial⟩

/-! A context needs only a key that is ready and a sequence number. -/

private abbrev exporter : high.hpke.Exporter :=
  let s : high.hash.Sha256State := ⟨Array.repeat 8#usize 0#u32, 0#u64⟩
  ⟨.Sha256 ⟨s, s⟩, Array.repeat 10#usize 0#u8⟩

private abbrev sealing (k : symmetric.aead.Key) : high.hpke.Sealing :=
  ⟨k, Array.repeat 12#usize 0#u8, 0#u64⟩

theorem senderSeal (h : HwChecks) : hypotheses_of% kdf.sender_seal_spec := by
  obtain ⟨_, alg, key, k, hk, _⟩ := aesGcmSeal h
  exact ⟨h.1, ⟨sealing k, exporter⟩, key, emptyBytes, ⟨emptyBytes⟩, by decide, by decide,
    _, _, _, .aes alg hk, inferInstance, trivial⟩

theorem recipientOpen (h : HwChecks) (held : Held) : hypotheses_of% kdf.recipient_open_spec := by
  obtain ⟨_, alg, key, k, hk, _⟩ := aesGcmSeal h
  exact ⟨h.1, held, ⟨sealing k, exporter⟩, key, emptyBytes, (Array.repeat 16#usize 0#u8).to_slice,
    by decide, _, _, _, .aes alg hk, inferInstance, trivial⟩

/-! ## DHKEM -/

theorem encapDh (h : Runs) (hh : HashChecks) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% constructors.encap_dh := by
  obtain ⟨o, ho⟩ := hh.2.2.2
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  obtain ⟨peer, _, hpt, hp⟩ := WP.spec_exists
    (from_encoding high.agreement.X25519 basePoint (.X25519 baseX25519) (by decide))
  exact ⟨basePoint, constructors.x25519, _, x, h, hmac256 hh, .x (o := o) ho r out hr, peer,
    constructors.ValidPeer.x25519 ⟨_, baseX25519, hpt, rfl⟩, hp, by decide, trivial⟩

theorem x25519Kem : hypotheses_of% constructors.x25519_kem :=
  ⟨x, by simp [high.hpke.DHKEM_X25519_HKDF_SHA256, high.hkdf.HKDF_SHA256, high.hmac.HMAC_SHA256], trivial⟩

private theorem one_lt : 1 < n384 := by decide

theorem decapDh (h : Runs) (h5 : RunsSha512) : hypotheses_of% constructors.decap_dh := by
  obtain ⟨k, hk⟩ := p384One
  obtain ⟨wire, hw, _⟩ := WP.spec_exists (p384_public_key k 1 hk)
  exact ⟨wire, constructors.p384, k, 1, _, _, h, h5.2.1, ⟨h.1, h5⟩, .p384 one_lt hk, dhPub k,
    by rw [Slice.length, hw]; decide, trivial⟩

/-- The sampler's return is outside, so this either sets up a context or
returns the error encapsulation did. Both cases are `sender_result`'s. -/
theorem senderResult (h : Runs) (hh : HashChecks) (ha : RunsAesGcm) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% setup.sender_result := by
  suffices (hypotheses_of% setup.sender_new) ∨ (hypotheses_of% setup.sender_error) by
    rcases this with ⟨s, _, _, info, _, pk, _, hr, _⟩ | ⟨s, info, pk, he, _⟩
    · exact ⟨hr.1, s.kdf, pk, info, trivial⟩
    · exact ⟨he, s.kdf, pk, info, trivial⟩
  obtain ⟨b, d, G, kem, h, hr, rng, peer, hvp, hp, hl, _⟩ := encapDh h hh hf
  obtain ⟨_, hk, post⟩ := constructors.returned (constructors.encap_dh kem h hr rng peer hvp hp hl)
  rcases post with ⟨_, rfl⟩ | ⟨k, _, _, _, _, _, _, _, _, a, _, post⟩
  · exact .inr ⟨suite, emptyBytes, ⟨kem, .Dh peer d⟩, h.1, .RngFailed, hk, trivial⟩
  · cases a with
    | Err e =>
      subst post
      exact .inr ⟨suite, emptyBytes, ⟨kem, .Dh peer d⟩, h.1, e, hk, trivial⟩
    | Ok s =>
      obtain ⟨sh, rfl, hs⟩ := post
      exact .inl ⟨suite, kem, _, emptyBytes, KeyReady .AES_128, ⟨kem, .Dh peer d⟩, .Dh k.public,
        hmac256 hh, hpkeAes ha, by decide, by rw [hk, WP.spec_ok]; exact ⟨sh, rfl, hs⟩, trivial⟩

/-- Decapsulating P-384's generator with scalar one succeeds. -/
private theorem decap (h : Runs) (h5 : RunsSha512) : hypotheses_of% setup.dh_decap := by
  obtain ⟨k, hk⟩ := p384One
  obtain ⟨sk, hsk, one, _, hpub⟩ := hk
  obtain ⟨wire, ho, hw, h4, hg⟩ := constructors.returned hpub
  change p384G = some (p384Coords wire.val) at hg
  obtain ⟨_, hparse, parsed⟩ := constructors.returned (setup.p384_parse h wire)
  have first : ∃ rest, wire.val = 4#u8 :: rest := by
    cases e : wire.val <;> simp [e] at h4
    exact ⟨_, by rw [h4]⟩
  obtain ⟨rest, first⟩ := first
  simp only [P384.sec1Outcome, first, ↓reduceIte] at parsed
  simp only [← first, P384.x962Outcome, h4, hw, ← hg, p384OnCurve_G, ↓reduceIte] at parsed
  obtain ⟨peer, rfl, _, hpeer, _⟩ := parsed
  obtain ⟨_, ha, ag⟩ := constructors.returned (p384_agree h sk peer p384G hpeer (by rw [one]; exact one_lt))
  simp only [p384Agreement, one, show p384Pow p384G 1 = p384G from rfl] at ag
  have hgn : p384OnCurve p384G := p384OnCurve_G
  simp only [p384G] at ag hgn
  rw [ite_eq_left hgn] at ag
  obtain ⟨s, rfl, _⟩ := ag
  have bound : wire.length < 2 ^ 32 := by rw [Slice.length, hw]; decide
  exact ⟨wire, constructors.p384, ⟨h.1, h5⟩, k, dhPub k, peer, _, wire, .P384 s,
    by change high.agreement.PublicKey.new high.agreement.ECDH_P384 wire ⦃ _ => _ ⦄; rw [hparse, WP.spec_ok],
    by rw [P384.agree_dispatch hsk, ha, WP.spec_ok], (constructors.raw_spec _).1, by rw [ho, WP.spec_ok],
    (constructors.raw_spec _).2, bound, bound, trivial⟩

theorem recipientResult (h : Runs) (hh : HashChecks) (h5 : RunsSha512) (ha : RunsAesGcm) :
    hypotheses_of% setup.recipient_result := by
  suffices hypotheses_of% setup.recipient_new by
    obtain ⟨s, _, _, info, _, sk, wire, hr, _⟩ := this
    exact ⟨hr.1, s.kdf, sk, wire, info, trivial⟩
  obtain ⟨wire, d, hr, k, pub, _, _, _, _, hp, hg, hs, ho, hraw, hw, hown, _⟩ := decap h h5
  exact ⟨suite, pub.kem, _, emptyBytes, KeyReady .AES_128, ⟨.Dh k d, pub⟩, wire, hmac256 hh, hpkeAes ha,
    by decide, setup.dh_decap d hr k pub _ _ _ _ hp hg hs ho hraw hw hown, trivial⟩

end rind.armv7.witness.hpke
namespace rind.armv7
open Aeneas Aeneas.Std Result

/-- info: rind.armv7.witness.hpke.schedule witnesses rind.armv7.kdf.schedule_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = ok e) ∧
   low.entry.Entry.assert_held = ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = ok t) ∧ ∃ t, low.arm.cpu.HaveNeon.check = ok t,
 (∃ e, low.entry.Entry.new_secret = ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = ok none ∧ ∃ o, low.arm.cpu.HaveNeon.check = ok o)] -/
#guard_msgs in
#check_witness kdf.schedule_spec using witness.hpke.schedule
#bv_axioms kdf.schedule_spec
  aes_hw_ctr32_spec_generated aes_hw_encrypt_block_spec_generated aes_hw_key_new_spec_generated
  gcm_ghash_neon_spec_generated gcm_ghash_v8_spec_generated gcm_init_neon_spec_generated
  gcm_init_v8_spec_generated neon_ctr32_bsaes_spec_generated neon_ctr32_vpaes_spec_generated
  neon_encrypt_block_spec_generated vpaes_encrypt_key_to_bsaes_generated vpaes_set_encrypt_key_128_generated
  vpaes_set_encrypt_key_192_generated vpaes_set_encrypt_key_256_generated
  sha1_block_data_order_hw_spec_generated sha1_block_data_order_neon_spec_generated
  sha1_block_data_order_nohw_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_neon_spec_generated sha256_block_data_order_nohw_spec_generated
  sha512_block_data_order_neon_spec_generated sha512_block_data_order_nohw_spec_generated

/-- info: rind.armv7.witness.hpke.senderSeal witnesses rind.armv7.kdf.sender_seal_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = ok e) ∧
   ∃ t,
     low.arm.cpu.HaveCryptoExt.check =
       ok
         (some
           t)]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness kdf.sender_seal_spec using witness.hpke.senderSeal with [
  aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
  gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
  rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
  rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms kdf.sender_seal_spec
  chacha_neon_spec_generated chacha_nohw_spec_generated poly1305_addmulmod_spec_generated poly1305_blocks_spec_generated
  poly1305_square_spec_generated

/-- info: rind.armv7.witness.hpke.recipientOpen witnesses rind.armv7.kdf.recipient_open_spec; outside facts: [(∃ e,
     low.entry.Entry.new_secret = ok e) ∧
   ∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t),
 low.entry.Entry.assert_held =
   ok
     ()]; additional axioms: [rind.armv7.aes_hw_ctr32_spec_generated,
 rind.armv7.aes_hw_encrypt_block_spec_generated,
 rind.armv7.aes_hw_key_new_spec_generated,
 rind.armv7.gcm_ghash_v8_spec_generated,
 rind.armv7.gcm_init_v8_spec_generated,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
 _private.Rind.Armv7.AesHw.0.rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_hi._native.bv_decide.ax_1_5,
 _private.Rind.Armv7.AesHw.0.rind.armv7.join_lo._native.bv_decide.ax_1_5] -/
#guard_msgs in
#check_witness kdf.recipient_open_spec using witness.hpke.recipientOpen with [
  aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
  gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
  rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
  rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_axioms kdf.recipient_open_spec
  chacha_neon_spec_generated chacha_nohw_spec_generated poly1305_addmulmod_spec_generated poly1305_blocks_spec_generated
  poly1305_square_spec_generated ct_compare_16_spec_generated ct_compare_bytes_spec_generated

/-- info: rind.armv7.witness.hpke.x25519Kem witnesses rind.armv7.constructors.x25519_kem; outside facts: [] -/
#guard_msgs in
#check_witness constructors.x25519_kem using witness.hpke.x25519Kem
#bv_axioms constructors.x25519_kem

/-- info: rind.armv7.witness.hpke.encapDh witnesses rind.armv7.constructors.encap_dh; outside facts: [(∃ e,
     low.entry.Entry.new_secret = ok e) ∧
   ∃ e, low.entry.Entry.new_public = ok e,
 (∃ e, low.entry.Entry.new_secret = ok e) ∧
   low.entry.Entry.assert_held = ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = ok t) ∧ ∃ t, low.arm.cpu.HaveNeon.check = ok t,
 ∃ p, getrandom.fillBorrowed (Array.repeat 32#usize 0#u8).to_slice = ok p] -/
#guard_msgs in
#check_witness constructors.encap_dh using witness.hpke.encapDh
#bv_axioms constructors.encap_dh
  curve25519.fiat_25519_add_spec curve25519.fiat_25519_carry_mul_spec
  curve25519.fiat_25519_carry_scmul_121666_spec curve25519.fiat_25519_carry_spec
  curve25519.fiat_25519_carry_square_spec curve25519.fiat_25519_from_bytes_spec
  curve25519.fiat_25519_opp_spec curve25519.fiat_25519_sub_spec curve25519.fiat_25519_to_bytes_spec
  ladder_neon_spec_generated nist.fiat_p256_add_spec
  nist.fiat_p256_from_montgomery_spec nist.fiat_p256_nonzero_spec nist.fiat_p256_opp_spec
  nist.fiat_p256_selectznz_spec nist.fiat_p256_set_one_spec nist.fiat_p256_sub_spec
  nist.fiat_p256_to_montgomery_spec nist.P384.fiat_p384_add_spec nist.P384.fiat_p384_from_montgomery_spec
  nist.P384.fiat_p384_nonzero_spec nist.P384.fiat_p384_opp_spec nist.P384.fiat_p384_selectznz_spec
  nist.P384.fiat_p384_set_one_spec nist.P384.fiat_p384_sub_spec nist.P384.fiat_p384_to_montgomery_spec
  nist.P521.fiat_p521_add_spec nist.P521.fiat_p521_carry_mul_spec nist.P521.fiat_p521_carry_spec
  nist.P521.fiat_p521_carry_square_spec nist.P521.fiat_p521_opp_spec nist.P521.fiat_p521_relax_spec
  nist.P521.fiat_p521_selectznz_spec nist.P521.fiat_p521_sub_spec sha1_block_data_order_hw_spec_generated
  sha1_block_data_order_neon_spec_generated sha1_block_data_order_nohw_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_neon_spec_generated
  sha256_block_data_order_nohw_spec_generated sha512_block_data_order_neon_spec_generated
  sha512_block_data_order_nohw_spec_generated

/-- info: rind.armv7.witness.hpke.decapDh witnesses rind.armv7.constructors.decap_dh; outside facts: [(∃ e,
     low.entry.Entry.new_secret = ok e) ∧
   ∃ e, low.entry.Entry.new_public = ok e,
 (∃ e, low.entry.Entry.new_secret = ok e) ∧
   low.entry.Entry.assert_held = ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = ok o] -/
#guard_msgs in
#check_witness constructors.decap_dh using witness.hpke.decapDh
#bv_axioms constructors.decap_dh
  curve25519.fiat_25519_add_spec curve25519.fiat_25519_carry_mul_spec
  curve25519.fiat_25519_carry_scmul_121666_spec curve25519.fiat_25519_carry_square_spec
  curve25519.fiat_25519_from_bytes_spec curve25519.fiat_25519_sub_spec
  curve25519.fiat_25519_to_bytes_spec
  ladder_neon_spec_generated nist.fiat_p256_add_spec
  nist.fiat_p256_from_montgomery_spec nist.fiat_p256_nonzero_spec nist.fiat_p256_opp_spec
  nist.fiat_p256_selectznz_spec  nist.fiat_p256_sub_spec
  nist.fiat_p256_to_montgomery_spec nist.P384.fiat_p384_add_spec nist.P384.fiat_p384_from_montgomery_spec
  nist.P384.fiat_p384_nonzero_spec nist.P384.fiat_p384_opp_spec nist.P384.fiat_p384_selectznz_spec
   nist.P384.fiat_p384_sub_spec nist.P384.fiat_p384_to_montgomery_spec
  nist.P521.fiat_p521_add_spec nist.P521.fiat_p521_carry_mul_spec nist.P521.fiat_p521_carry_spec
  nist.P521.fiat_p521_carry_square_spec nist.P521.fiat_p521_opp_spec nist.P521.fiat_p521_relax_spec
  nist.P521.fiat_p521_selectznz_spec nist.P521.fiat_p521_sub_spec sha1_block_data_order_hw_spec_generated
  sha1_block_data_order_neon_spec_generated sha1_block_data_order_nohw_spec_generated
  sha256_block_data_order_hw_spec_generated sha256_block_data_order_neon_spec_generated
  sha256_block_data_order_nohw_spec_generated sha512_block_data_order_neon_spec_generated
  sha512_block_data_order_nohw_spec_generated

/-- info: rind.armv7.witness.hpke.senderResult witnesses rind.armv7.setup.sender_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = ok e) ∧
   ∃ e, low.entry.Entry.new_public = ok e,
 (∃ e, low.entry.Entry.new_secret = ok e) ∧
   low.entry.Entry.assert_held = ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = ok t) ∧ ∃ t, low.arm.cpu.HaveNeon.check = ok t,
 (∃ e, low.entry.Entry.new_secret = ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = ok none ∧ ∃ o, low.arm.cpu.HaveNeon.check = ok o),
 ∃ p,
   getrandom.fillBorrowed (Array.repeat 32#usize 0#u8).to_slice =
     ok
       p]; additional axioms: [rind.armv7.ladder_neon_spec_generated,
 rind.armv7.curve25519.fiat_25519_add_spec,
 rind.armv7.curve25519.fiat_25519_carry_mul_spec,
 rind.armv7.curve25519.fiat_25519_carry_scmul_121666_spec,
 rind.armv7.curve25519.fiat_25519_carry_spec,
 rind.armv7.curve25519.fiat_25519_carry_square_spec,
 rind.armv7.curve25519.fiat_25519_from_bytes_spec,
 rind.armv7.curve25519.fiat_25519_opp_spec,
 rind.armv7.curve25519.fiat_25519_sub_spec,
 rind.armv7.curve25519.fiat_25519_to_bytes_spec,
 rind.armv7.nist.fiat_p256_add_spec,
 rind.armv7.nist.fiat_p256_from_montgomery_spec,
 rind.armv7.nist.fiat_p256_nonzero_spec,
 rind.armv7.nist.fiat_p256_opp_spec,
 rind.armv7.nist.fiat_p256_selectznz_spec,
 rind.armv7.nist.fiat_p256_set_one_spec,
 rind.armv7.nist.fiat_p256_sub_spec,
 rind.armv7.nist.fiat_p256_to_montgomery_spec,
 rind.armv7.nist.P384.fiat_p384_add_spec,
 rind.armv7.nist.P384.fiat_p384_from_montgomery_spec,
 rind.armv7.nist.P384.fiat_p384_nonzero_spec,
 rind.armv7.nist.P384.fiat_p384_opp_spec,
 rind.armv7.nist.P384.fiat_p384_selectznz_spec,
 rind.armv7.nist.P384.fiat_p384_set_one_spec,
 rind.armv7.nist.P384.fiat_p384_sub_spec,
 rind.armv7.nist.P384.fiat_p384_to_montgomery_spec,
 rind.armv7.nist.P521.fiat_p521_add_spec,
 rind.armv7.nist.P521.fiat_p521_carry_mul_spec,
 rind.armv7.nist.P521.fiat_p521_carry_spec,
 rind.armv7.nist.P521.fiat_p521_carry_square_spec,
 rind.armv7.nist.P521.fiat_p521_opp_spec,
 rind.armv7.nist.P521.fiat_p521_relax_spec,
 rind.armv7.nist.P521.fiat_p521_selectznz_spec,
 rind.armv7.nist.P521.fiat_p521_sub_spec] -/
#guard_msgs in
#check_witness setup.sender_result using witness.hpke.senderResult with [
  curve25519.fiat_25519_add_spec, curve25519.fiat_25519_carry_mul_spec,
  curve25519.fiat_25519_carry_scmul_121666_spec, curve25519.fiat_25519_carry_spec,
  curve25519.fiat_25519_carry_square_spec, curve25519.fiat_25519_from_bytes_spec,
  curve25519.fiat_25519_opp_spec, curve25519.fiat_25519_sub_spec, curve25519.fiat_25519_to_bytes_spec,
  ladder_neon_spec_generated, nist.fiat_p256_add_spec,
  nist.fiat_p256_from_montgomery_spec, nist.fiat_p256_nonzero_spec, nist.fiat_p256_opp_spec,
  nist.fiat_p256_selectznz_spec, nist.fiat_p256_set_one_spec, nist.fiat_p256_sub_spec,
  nist.fiat_p256_to_montgomery_spec, nist.P384.fiat_p384_add_spec, nist.P384.fiat_p384_from_montgomery_spec,
  nist.P384.fiat_p384_nonzero_spec, nist.P384.fiat_p384_opp_spec, nist.P384.fiat_p384_selectznz_spec,
  nist.P384.fiat_p384_set_one_spec, nist.P384.fiat_p384_sub_spec, nist.P384.fiat_p384_to_montgomery_spec,
  nist.P521.fiat_p521_add_spec, nist.P521.fiat_p521_carry_mul_spec, nist.P521.fiat_p521_carry_spec,
  nist.P521.fiat_p521_carry_square_spec, nist.P521.fiat_p521_opp_spec, nist.P521.fiat_p521_relax_spec,
  nist.P521.fiat_p521_selectznz_spec, nist.P521.fiat_p521_sub_spec]
#bv_axioms setup.sender_result
  aes_hw_ctr32_spec_generated aes_hw_encrypt_block_spec_generated aes_hw_key_new_spec_generated
  gcm_ghash_neon_spec_generated gcm_ghash_v8_spec_generated gcm_init_neon_spec_generated
  gcm_init_v8_spec_generated neon_ctr32_bsaes_spec_generated neon_ctr32_vpaes_spec_generated
  neon_encrypt_block_spec_generated vpaes_encrypt_key_to_bsaes_generated vpaes_set_encrypt_key_128_generated
  vpaes_set_encrypt_key_192_generated vpaes_set_encrypt_key_256_generated
  sha1_block_data_order_hw_spec_generated sha1_block_data_order_neon_spec_generated
  sha1_block_data_order_nohw_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_neon_spec_generated sha256_block_data_order_nohw_spec_generated
  sha512_block_data_order_neon_spec_generated sha512_block_data_order_nohw_spec_generated

/-- info: rind.armv7.witness.hpke.recipientResult witnesses rind.armv7.setup.recipient_result; outside facts: [(∃ e,
     low.entry.Entry.new_secret = ok e) ∧
   ∃ e, low.entry.Entry.new_public = ok e,
 (∃ e, low.entry.Entry.new_secret = ok e) ∧
   low.entry.Entry.assert_held = ok () ∧
     (∃ t, low.arm.cpu.HaveCryptoExt.check = ok t) ∧ ∃ t, low.arm.cpu.HaveNeon.check = ok t,
 (∃ e, low.entry.Entry.new_secret = ok e) ∧
   low.entry.Entry.assert_held = ok () ∧ ∃ o, low.arm.cpu.HaveNeon.check = ok o,
 (∃ e, low.entry.Entry.new_secret = ok e) ∧
   ((∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)) ∨
     low.arm.cpu.HaveCryptoExt.check = ok none ∧
       ∃ o,
         low.arm.cpu.HaveNeon.check =
           ok
             o)]; additional axioms: [rind.armv7.nist.P384.fiat_p384_add_spec,
 rind.armv7.nist.P384.fiat_p384_from_montgomery_spec,
 rind.armv7.nist.P384.fiat_p384_nonzero_spec,
 rind.armv7.nist.P384.fiat_p384_opp_spec,
 rind.armv7.nist.P384.fiat_p384_selectznz_spec,
 rind.armv7.nist.P384.fiat_p384_sub_spec,
 rind.armv7.nist.P384.fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#check_witness setup.recipient_result using witness.hpke.recipientResult with [
  nist.P384.fiat_p384_add_spec, nist.P384.fiat_p384_from_montgomery_spec, nist.P384.fiat_p384_nonzero_spec,
  nist.P384.fiat_p384_opp_spec, nist.P384.fiat_p384_selectznz_spec, nist.P384.fiat_p384_sub_spec,
  nist.P384.fiat_p384_to_montgomery_spec]
#bv_axioms setup.recipient_result
  aes_hw_ctr32_spec_generated aes_hw_encrypt_block_spec_generated aes_hw_key_new_spec_generated
  gcm_ghash_neon_spec_generated gcm_ghash_v8_spec_generated gcm_init_neon_spec_generated
  gcm_init_v8_spec_generated neon_ctr32_bsaes_spec_generated neon_ctr32_vpaes_spec_generated
  neon_encrypt_block_spec_generated vpaes_encrypt_key_to_bsaes_generated vpaes_set_encrypt_key_128_generated
  vpaes_set_encrypt_key_192_generated vpaes_set_encrypt_key_256_generated
  sha1_block_data_order_hw_spec_generated sha1_block_data_order_neon_spec_generated
  sha1_block_data_order_nohw_spec_generated sha256_block_data_order_hw_spec_generated
  sha256_block_data_order_neon_spec_generated sha256_block_data_order_nohw_spec_generated
  sha512_block_data_order_neon_spec_generated sha512_block_data_order_nohw_spec_generated

end rind.armv7
