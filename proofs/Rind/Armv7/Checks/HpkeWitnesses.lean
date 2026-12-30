module
import Rind.Armv7.AeadWitnesses
import Rind.Armv7.AgreementKeyWitnesses
import Rind.Armv7.DigestWitnesses
import Rind.Armv7.HpkeConstructors
import Rind.Armv7.WitnessMarks
import all Rind.Armv7.AesHw
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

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
private abbrev suite : high.hpke.Suite := ⟨⟨1#u16, .HMAC_SHA256⟩, ⟨1#u16, .Aes128Gcm⟩⟩
private abbrev aesHolds (key : List Byte) (k : high.hpke.AeadKey) : Prop :=
  ∃ g, k = .Aes128Gcm g ∧ KeyReady .AES_128 key g
private abbrev dhPub (key : high.agreement.PrivateKey) : high.hpke.PublicKey :=
  ⟨p384, .Dh key.public constructors.p384⟩
private abbrev basePoint := ((Array.repeat 32#usize 0#u8).set 0#usize 9#u8).to_slice

private theorem hmac256 (h : HashChecks) : RunsHmac .HMAC_SHA256 :=
  ⟨h.1, sha256Blocks h.1 h.2.1 h.2.2.1 h.2.2.2⟩

private theorem hpkeAes (h : RunsAesGcm) : HpkeAead suite.aead.cipher aesHolds :=
  .aes128 h

theorem schedule (h : HashChecks) (ha : RunsAesGcm) : hypotheses_of% kdf.schedule_spec := by
  obtain ⟨sh, hs⟩ := WP.spec_exists (shared_secret_kem_spec x secret (by decide))
  exact ⟨.HMAC_SHA256, hmac256 h, suite, rfl, x, _, sh, hs, emptyBytes, by decide, _, hpkeAes ha, trivial⟩

/-! A context needs only a key that is ready and a sequence number. -/

private abbrev exporter : high.hpke.Exporter :=
  let s : high.hash.Sha256State := ⟨Array.repeat 8#usize 0#u32, 0#u64⟩
  ⟨.Sha256 ⟨s, s⟩, Array.repeat 10#usize 0#u8⟩

private abbrev sealing (k : high.hpke.AeadKey) : high.hpke.Sealing :=
  ⟨k, Array.repeat 12#usize 0#u8, 0#u64⟩

theorem senderSeal (h : HwChecks) : hypotheses_of% kdf.sender_seal_spec := by
  obtain ⟨_, k, hk⟩ := someKeyReady h
  exact ⟨h.1, ⟨sealing (.Aes128Gcm k), exporter⟩, _, emptyBytes, ⟨emptyBytes⟩, by decide, by decide,
    _, _, _, .aes128 k hk, inferInstance, trivial⟩

theorem recipientOpen (h : HwChecks) (held : Held) : hypotheses_of% kdf.recipient_open_spec := by
  obtain ⟨_, k, hk⟩ := someKeyReady h
  exact ⟨h.1, held, ⟨sealing (.Aes128Gcm k), exporter⟩, _, emptyBytes, (Array.repeat 16#usize 0#u8).to_slice,
    by decide, by decide, _, _, _, .aes128 k hk, inferInstance, trivial⟩

theorem senderSealSeparate (h : HwChecks) : hypotheses_of% kdf.sender_seal_separate_spec := by
  obtain ⟨_, k, hk⟩ := someKeyReady h
  exact ⟨h.1, ⟨sealing (.Aes128Gcm k), exporter⟩, _, emptyBytes, emptyBytes, by decide, by decide,
    _, _, _, .aes128 k hk, inferInstance, trivial⟩

theorem recipientOpenSeparate (h : HwChecks) (held : Held) :
    hypotheses_of% kdf.recipient_open_separate_spec := by
  obtain ⟨_, k, hk⟩ := someKeyReady h
  exact ⟨h.1, held, ⟨sealing (.Aes128Gcm k), exporter⟩, _, emptyBytes, emptyBytes, Array.repeat 16#usize 0#u8,
    by decide, by decide, _, _, _, .aes128 k hk, inferInstance, trivial⟩

/-! ## DHKEM -/

theorem encapDh (h : Runs) (hh : HashChecks) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% constructors.encap_dh := by
  obtain ⟨o, ho⟩ := hh.2.2.2
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  obtain ⟨peer, _, hp⟩ := WP.spec_exists (from_encoding high.agreement.X25519 basePoint (by decide))
  exact ⟨basePoint, constructors.x25519, _, x, h, hmac256 hh, .x (o := o) ho r out hr, peer, hp,
    by decide, trivial⟩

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
  obtain ⟨b, d, G, kem, h, hr, rng, peer, hp, hl, _⟩ := encapDh h hh hf
  obtain ⟨_, hk, post⟩ := constructors.returned (constructors.encap_dh kem h hr rng peer hp hl)
  rcases post with ⟨_, rfl⟩ | ⟨k, _, _, _, own, _, _, _, _, a, _, post⟩
  · exact .inr ⟨suite, emptyBytes, ⟨kem, .Dh peer d⟩, h.1, .RngFailed, hk, trivial⟩
  · cases a with
    | Err e =>
      subst post
      exact .inr ⟨suite, emptyBytes, ⟨kem, .Dh peer d⟩, h.1, e, hk, trivial⟩
    | Ok s =>
      obtain ⟨sh, rfl, hs⟩ := post
      exact .inl ⟨suite, kem, _, emptyBytes, aesHolds, ⟨kem, .Dh peer d⟩,
        ⟨kem, own⟩,
        hmac256 hh, hpkeAes ha, by decide, by rw [hk, WP.spec_ok]; exact ⟨sh, rfl, hs⟩, trivial⟩

/-- Decapsulating P-384's generator with scalar one succeeds. -/
private theorem decap (h : Runs) (h5 : RunsSha512) : hypotheses_of% setup.dh_decap := by
  obtain ⟨k, hk⟩ := p384One
  obtain ⟨sk, hsk, one, hpub⟩ := hk
  obtain ⟨wire, ho, hw, h4, hg⟩ := constructors.returned hpub
  change p384G = some (p384Coords wire.val) at hg
  obtain ⟨_, hparse, parsed⟩ := constructors.returned (setup.p384_parse h wire)
  have first : ∃ rest, wire.val = 4#u8 :: rest := by
    cases e : wire.val <;> simp [e] at h4
    exact ⟨_, by rw [h4]⟩
  obtain ⟨rest, first⟩ := first
  simp only [P384.sec1Outcome, first, ↓reduceIte] at parsed
  simp only [← first, P384.x962Outcome, h4, hw, ← hg, p384OnCurve_G, ↓reduceIte] at parsed
  obtain ⟨peer, rfl, _, u, hn, hu, ht, hq⟩ := parsed
  obtain ⟨_, ha, ag⟩ := constructors.returned (p384_agree h sk u (by rw [one]; exact one_lt))
  change some (p384Coords u.val) = p384G at hq
  change u.val.length = 97 at hu
  simp only [p384Agreement, ht, one, hu, hq, p384OnCurve_G, ↓reduceIte,
    show p384Pow p384G 1 = p384G from rfl] at ag
  have on := p384OnCurve_G
  rw [← hq] at on ag
  change if p384OnCurve (some (p384Coords u.val)) then _ else _ at ag
  rw [ite_eq_left on] at ag
  obtain ⟨s, rfl, _⟩ := ag
  have bound : wire.length < 2 ^ 32 := by rw [Slice.length, hw]; decide
  exact ⟨wire, constructors.p384, ⟨h.1, h5⟩, k, dhPub k, peer, u, _, wire, .P384 s,
    by change high.agreement.PublicKey.new high.agreement.ECDH_P384 wire ⦃ _ => _ ⦄; rw [hparse, WP.spec_ok],
    hn, by rw [P384.agree_dispatch hsk, ha, WP.spec_ok], (constructors.raw_spec _).1, by rw [ho, WP.spec_ok],
    (constructors.raw_spec _).2, bound, bound, trivial⟩

theorem recipientResult (h : Runs) (hh : HashChecks) (h5 : RunsSha512) (ha : RunsAesGcm) :
    hypotheses_of% setup.recipient_result := by
  suffices hypotheses_of% setup.recipient_new by
    obtain ⟨s, kem, ss, info, _, sk, enc, hr, _, hi, ⟨hkem, hk, _⟩⟩ := this
    exact ⟨h.1, s.kdf, sk, enc, info, hkem, trivial⟩
  obtain ⟨wire, d, hr, k, pub, peer, _, _, _, _, hp, hn, hg, hs, ho, hraw, hw, hown, _⟩ := decap h h5
  exact ⟨suite, pub.kem, _, emptyBytes, aesHolds, ⟨.Dh k d, pub⟩,
    ⟨pub.kem, wire⟩, hmac256 hh, hpkeAes ha, by decide, rfl,
    setup.dh_decap d hr k pub _ _ _ _ _ hp hn hg hs ho hraw hw hown, trivial⟩

theorem nonceCounterNew : hypotheses_of% kdf.nonce_counter_new_spec :=
  ⟨Array.repeat 12#usize 0#u8, trivial⟩

theorem nonceCounterNext : hypotheses_of% kdf.nonce_counter_next_spec :=
  ⟨⟨Array.repeat 12#usize 0#u8, some 0#u64⟩, trivial⟩

end rind.armv7.witness.hpke

#check_witness rind.armv7.kdf.schedule_spec using rind.armv7.witness.hpke.schedule
#check_witness rind.armv7.kdf.nonce_counter_new_spec using rind.armv7.witness.hpke.nonceCounterNew
#check_witness rind.armv7.kdf.nonce_counter_next_spec using rind.armv7.witness.hpke.nonceCounterNext
#check_witness rind.armv7.kdf.sender_seal_spec using rind.armv7.witness.hpke.senderSeal with [
  aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
  gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
  rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
  rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.kdf.sender_seal_separate_spec using rind.armv7.witness.hpke.senderSealSeparate with [
  aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
  gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
  rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
  rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.kdf.recipient_open_spec using rind.armv7.witness.hpke.recipientOpen with [
  aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
  gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
  rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
  rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.kdf.recipient_open_separate_spec using rind.armv7.witness.hpke.recipientOpenSeparate with [
  aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
  gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
  rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
  rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.constructors.x25519_kem using rind.armv7.witness.hpke.x25519Kem
#check_witness rind.armv7.constructors.encap_dh using rind.armv7.witness.hpke.encapDh
#check_witness rind.armv7.constructors.decap_dh using rind.armv7.witness.hpke.decapDh
#check_witness rind.armv7.setup.sender_result using rind.armv7.witness.hpke.senderResult with [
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
#check_witness rind.armv7.setup.recipient_result using rind.armv7.witness.hpke.recipientResult with [
  nist.P384.fiat_p384_add_spec, nist.P384.fiat_p384_from_montgomery_spec, nist.P384.fiat_p384_nonzero_spec,
  nist.P384.fiat_p384_opp_spec, nist.P384.fiat_p384_selectznz_spec, nist.P384.fiat_p384_sub_spec,
  nist.P384.fiat_p384_to_montgomery_spec]
