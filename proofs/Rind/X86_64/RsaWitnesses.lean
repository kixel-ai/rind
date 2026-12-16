module
public import Rind.HypothesisWitness
public import Rind.X86_64.PanicFree
-- BEGIN x86_64
public import Rind.X86_64.RsaOaepApi
public import Rind.X86_64.Sha256Witnesses
public import Rind.X86_64.RsaPrivKey
public import Rind.X86_64.RsaPrivate
-- END x86_64
-- portable: public import Rind.X86_64.Sha256Witnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64.witness
open rind.x86_64.rsa

-- A 1017-bit odd modulus has a positive DER INTEGER encoding without padding.
private def nBytes := (Array.make 128#usize
  ([1#u8] ++ List.replicate 126 0#u8 ++ [1#u8]) (by decide)).to_slice
private def eBytes := (Array.repeat 1#usize 3#u8).to_slice
private def pkcs1 := (Array.make 137#usize
  ([48#u8, 129#u8, 134#u8, 2#u8, 129#u8, 128#u8] ++ nBytes.val ++ [2#u8, 1#u8, 3#u8])
  (by decide)).to_slice
private def spki := (Array.make 159#usize
  ([48#u8, 129#u8, 156#u8, 48#u8, 13#u8, 6#u8, 9#u8, 42#u8, 134#u8, 72#u8,
    134#u8, 247#u8, 13#u8, 1#u8, 1#u8, 1#u8, 5#u8, 0#u8, 3#u8, 129#u8, 138#u8, 0#u8] ++ pkcs1.val)
  (by decide)).to_slice

private theorem valid : KeyOk (beNat nBytes.val) (beNat eBytes.val) := by
  unfold KeyOk
  decide +kernel

private theorem accepted {decode : List U8 → Option (List U8 × List U8)} {der : Slice U8}
    {load : Slice U8 → Result (core.result.Result high.signature.rsa.PublicKey error.Error)}
    (hd : decode der.val = some (nBytes.val, eBytes.val))
    (hs : load der ⦃ r => rsaLoadDer decode der.val r ⦄) :
    ∃ pk, load der = ok (.Ok pk) := by
  obtain ⟨r, hr, hp⟩ := spec_eq_ok hs
  unfold rsaLoadDer at hp
  rw [hd] at hp
  cases r with
  | Ok pk => exact ⟨pk, hr⟩
  | Err _ => exact absurd ⟨by decide, valid⟩ hp

private theorem decodePkcs1 : rind.der.pkcs1Components pkcs1.val = some (nBytes.val, eBytes.val) := by
  decide +kernel

private theorem decodeSpki : rind.der.spkiComponents spki.val = some (nBytes.val, eBytes.val) := by
  have read : rind.der.readSpki spki.val = some ((rind.der.rsaEncryptionOid, some .null), pkcs1.val) := by
    rfl
  simp [rind.der.spkiComponents, read, decodePkcs1]

theorem rsaFromPkcs1 (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_pkcs1_spec := by
  obtain ⟨pk, hp⟩ := accepted (load := high.signature.rsa.PublicKey.from_pkcs1)
    decodePkcs1
    (rsa_signature_from_pkcs1_load_spec h held pkcs1)
  exact ⟨h, held, pkcs1, pk, hp, trivial⟩

theorem rsaSpki (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_spki_spec := by
  obtain ⟨pk, hp⟩ := accepted (load := high.signature.rsa.PublicKey.from_spki)
    decodeSpki
    (rsa_signature_from_spki_load_spec h held spki)
  exact ⟨h, held, spki, pk, hp, trivial⟩

theorem rsaComponents (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_components_spec := by
  obtain ⟨r, hr, hp⟩ := spec_eq_ok (from_components_spec h held nBytes eBytes)
  cases r with
  | Ok k =>
    exact ⟨h, held, nBytes, eBytes, ⟨k⟩, by
      simp [high.signature.rsa.PublicKey.from_components, hr, high.signature.rsa.PublicKey.from_key], trivial⟩
  | Err _ => exact absurd ⟨by decide, by decide, valid⟩ hp

theorem rsaLoad (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_pkcs1_load_spec := ⟨h, held, pkcs1, trivial⟩

-- BEGIN signing keys
private abbrev p : Nat := 2 ^ 1024 - 1
private abbrev q : Nat := 2 ^ 1024 - 3
private abbrev modulus := p * q

private def limbs (capacity used : Usize) (value : Nat) : low.posint.PosInt capacity :=
  ⟨Array.make capacity (List.ofFn fun i : Fin capacity.val =>
    U64.ofNatCore ((value / 2 ^ (64 * i.val)) % 2 ^ 64) (Nat.mod_lt _ (by decide))) (by simp), used⟩

private def words (n value : Nat) : List U64 :=
  List.ofFn fun i : Fin n => U64.ofNatCore ((value / 2 ^ (64 * i.val)) % 2 ^ 64) (Nat.mod_lt _ (by decide))

/-- The block holds the modulus's 32 words, then `R² mod n`'s. -/
private def publicKey : mid.rsa_pub.RsaPublicKey :=
  ⟨Array.make 256#usize (words 32 modulus ++ words 32 (2 ^ 4096 % modulus) ++ List.replicate 192 0#u64)
    (by simp only [words, List.length_append, List.length_ofFn, List.length_replicate]; rfl), 2048#usize, 5#u64, 6148914691236517205#u64⟩

private theorem loaded : KeyLoaded publicKey modulus 5 := by
  unfold KeyLoaded PubKeyInv
  decide +kernel

private def signatureKey : high.signature.rsa.PublicKey :=
  ⟨publicKey⟩

private abbrev emptyBytes := (Array.repeat 0#usize 0#u8).to_slice

private theorem emptyBound : emptyBytes.length ≤ maxInput := by
  unfold maxInput
  scalar_tac

-- BEGIN x86_64
private abbrev oaepBuffer := (Array.repeat 256#usize 0#u8).to_slice

private theorem sha256Output :
    high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State.zeroed_output
      ⦃ d => outLen d.algorithm = 32 ⦄ := by
  simp [high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State.ALGORITHM,
    high.digest.SHA256, high.digest.Digest.zeroed, outLen]

theorem oaepEncode (h : Sha256Checks) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% encode_oaep_spec := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, sha256_hashSpec (sha256Blocks h), sha256_ctx_new_spec,
    sha256Output, by decide, maxInput_ge, _, mid.rng.SystemRandom.Insts.RindMidRngRandomSource, (),
    oaepBuffer, by decide +kernel, emptyBytes, emptyBytes, emptyBound, ?_, trivial⟩
  intro src hsrc _
  exact oaep_seed_draw hf src (by rw [hsrc]; decide +kernel)

theorem oaepDecode (h : Sha256Checks) : hypotheses_of% decode_oaep_spec :=
  ⟨_, _, _, _, _, _, _, _, _, _, sha256_hashSpec (sha256Blocks h), sha256_ctx_new_spec,
    sha256Output, by decide, maxInput_ge, h.2.1, oaepBuffer, emptyBytes, oaepBuffer,
    by decide +kernel, emptyBound, by decide +kernel, trivial⟩

theorem mont (hl : LinuxBuild) (h : ∃ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o) :
    hypotheses_of% mont_products := by
  obtain ⟨o, ho⟩ := h
  exact ⟨32, o, ho, fun _ => hl, trivial⟩

theorem rsa2048Mont (h : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) :
    hypotheses_of% rsa2048_mont_products := by
  obtain ⟨t, ht⟩ := h
  exact ⟨some t, ht, rfl, modulus, by decide +kernel, trivial⟩

def SignatureChecks : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ e, low.entry.Entry.new_public = ok e) ∧
  (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) ∧
  (∃ t, low.x86_64.cpu.HaveAvx2.check = ok t) ∧
  low.entry.Entry.assert_held = ok () ∧
  ∃ t, low.x86_64.sha256_mux.path = ok (.Shaext t)

theorem rsaPkcs1 (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_pkcs1_sha256_verify_spec := by
  obtain ⟨secret, pub, ⟨adx, hadx⟩, avx2, held, ⟨sha, hsha⟩⟩ := hc
  have runs : Runs := ⟨secret, pub, ⟨some adx, hadx⟩, avx2⟩
  have blocks : Sha256Blocks := ⟨secret, held, .Shaext sha, hsha⟩
  exact ⟨runs, blocks, signatureKey, modulus, 5, loaded,
    rsa2048_mont_products _ hadx rfl modulus (by decide +kernel), hi, emptyBytes, emptyBytes, emptyBound, trivial⟩

theorem rsaVerifySafe (hc : SignatureChecks) (hi : IfmaCheckReturns) (hl : LinuxBuild) :
    hypotheses_of% rsa_sha256_verify_panic_free := by
  obtain ⟨secret, pub, ⟨adx, hadx⟩, avx2, held, ⟨sha, hsha⟩⟩ := hc
  exact ⟨⟨secret, pub, ⟨some adx, hadx⟩, avx2⟩, ⟨secret, held, .Shaext sha, hsha⟩,
    some adx, hadx, fun _ => hl, hi, signatureKey, modulus, 5, loaded, emptyBytes, emptyBytes, emptyBound, trivial⟩

theorem rsaSha1VerifySafe (h : Runs) (hs : Sha1Checks) (hi : IfmaCheckReturns) (hl : LinuxBuild) :
    hypotheses_of% rsa_sha1_verify_panic_free := by
  obtain ⟨o, ho⟩ := h.2.2.1
  exact ⟨h, sha1Blocks hs, o, ho, fun _ => hl, hi, signatureKey, modulus, 5, loaded,
    emptyBytes, emptyBytes, emptyBound, trivial⟩

theorem rsaSha512VerifySafe (h : Runs) (hs : RunsSha512) (hi : IfmaCheckReturns) (hl : LinuxBuild) :
    hypotheses_of% rsa_sha512_verify_panic_free := by
  obtain ⟨o, ho⟩ := h.2.2.1
  exact ⟨h, hs, o, ho, fun _ => hl, hi, signatureKey, modulus, 5, loaded,
    emptyBytes, emptyBytes, emptyBound, trivial⟩

theorem rsaLoadVerifySafe (hc : SignatureChecks) (hi : IfmaCheckReturns) (hl : LinuxBuild) :
    hypotheses_of% rsa_spki_verify_panic_free := by
  obtain ⟨secret, pub, ⟨adx, hadx⟩, avx2, held, ⟨sha, hsha⟩⟩ := hc
  exact ⟨⟨secret, pub, ⟨some adx, hadx⟩, avx2⟩, held, ⟨secret, held, .Shaext sha, hsha⟩,
    some adx, hadx, fun _ => hl, hi, spki, trivial⟩

theorem rsaPss (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_pss_sha256_verify_spec := rsaPkcs1 hc hi

-- Five is invertible modulo both p-1 and q-1. The fixture meets rind's
-- checked CRT relations, which do not require primality.
private abbrev d := (3 * (p - 1) * (q - 1) + 1) / 5
private abbrev dp := d % (p - 1)
private abbrev dq := d % (q - 1)

private def privateKey : mid.rsa_priv.RsaPrivateKey :=
  let iqmp := (p - 1) / 2
  { «public» := publicKey
    p := limbs 64#usize 16#usize p
    q := limbs 64#usize 16#usize q
    d := limbs 128#usize 32#usize d
    dp := limbs 64#usize 16#usize dp
    dq := limbs 64#usize 16#usize dq
    iqmp := limbs 64#usize 16#usize iqmp
    iqmp_mont := limbs 64#usize 16#usize (iqmp * 2 ^ 1024 % p)
    p_montifier := limbs 64#usize 16#usize (2 ^ 2048 % p)
    q_montifier := limbs 64#usize 16#usize (2 ^ 2048 % q)
    p0 := 1#u64
    q0 := 12297829382473034411#u64
    p_bits := 1024#usize
    q_bits := 1024#usize
    ifma := ⟨0#usize, Array.repeat 192#usize 0#u64,
      Array.repeat 32#usize 0#u64, Array.repeat 32#usize 0#u64⟩ }

private theorem privateKeyInv : PrivKeyInv privateKey := by
  unfold PrivKeyInv
  refine ⟨loaded.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩ <;>
    decide +kernel

private abbrev pair : high.signature.rsa.KeyPair := ⟨privateKey, signatureKey⟩

private theorem pairOf : RsaKeyPairOf pair modulus 5 d p q dp dq ((p - 1) / 2) := by
  refine ⟨privateKeyInv, rfl, loaded, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | unfold CrtRelations; decide +kernel

theorem sign2048 (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa2048_pkcs1_sha256_sign_spec := by
  obtain ⟨secret, pub, ⟨adx, hadx⟩, avx2, held, ⟨sha, hsha⟩⟩ := hc
  exact ⟨⟨secret, pub, ⟨some adx, hadx⟩, avx2⟩, ⟨secret, held, .Shaext sha, hsha⟩,
    adx, hadx, hi, pair, _, _, _, _, _, _, _, _, pairOf, by decide +kernel, by decide +kernel,
    by decide +kernel, emptyBytes, emptyBound, trivial⟩

theorem rsaSign (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_pkcs1_sha256_sign_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hn, hp, hq, m, hm, _⟩ := sign2048 hc hi
  obtain ⟨_, h16⟩ := rsa2048_widths N P Q hk.2.2.2.2.2.2.2.2.2.2.1 hn hp hq
  exact ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, rsa2048_mont_products _ ht rfl N hn,
    fun _ => ⟨karatsuba_products _ ht rfl (Or.inl h16), Or.inl h16,
      Or.inl ⟨by omega, by omega, hi⟩⟩, m, hm, trivial⟩

theorem oaepEncrypt (hc : SignatureChecks) (hi : IfmaCheckReturns) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% rsa_oaep_encrypt_spec := by
  obtain ⟨h, hb, pk, N, E, hk, hp, hi, m, _, hm, _⟩ := rsaPkcs1 hc hi
  exact ⟨_, _, _, _, _, _, _, _, _, h, 32#usize, sha256_hashSpec hb, sha256_ctx_new_spec,
    sha256Output, by decide, maxInput_ge, hf, ⟨pk.key, high.oaep.OAEP_SHA256⟩, rfl,
    N, E, hk, hp, hi, m, m, hm, trivial⟩

theorem oaepDecrypt (hc : SignatureChecks) (hi : IfmaCheckReturns) :
    hypotheses_of% rsa_oaep_decrypt_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hn, hcrt, m, hm, _⟩ := rsaSign hc hi
  exact ⟨_, _, _, _, _, _, _, _, _, h, 32, sha256_hashSpec hb, sha256_ctx_new_spec,
    sha256Output, by decide, maxInput_ge, hc.2.2.2.2.1, t, ht, hi,
    ⟨kp.key, ⟨kp.public.key, high.oaep.OAEP_SHA256⟩⟩, rfl,
    N, E, D, P, Q, DP, DQ, IQ, hk, hn, hcrt, oaepBuffer, m, hm, trivial⟩

theorem signPss2048 (hc : SignatureChecks) (hi : IfmaCheckReturns) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% rsa2048_pss_sha256_sign_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hn, hp, hq, m, hm, _⟩ := sign2048 hc hi
  exact ⟨h, hb, hf, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hn, hp, hq, m, hm, trivial⟩

theorem rsaSignPss (hc : SignatureChecks) (hi : IfmaCheckReturns)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% rsa_pss_sha256_sign_spec := by
  obtain ⟨h, hb, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hn, hc, m, hm, _⟩ := rsaSign hc hi
  exact ⟨h, hb, hf, t, ht, hi, kp, N, E, D, P, Q, DP, DQ, IQ, hk, hn, hc, m, hm, trivial⟩

theorem rsaLoadPrivate (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : LinuxBuild) : hypotheses_of% rsa_key_pair_from_pkcs1_spec :=
  ⟨h, held, hi, fun _ _ _ => hl, emptyBytes, trivial⟩

theorem rsaLoadComponents (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) :
    hypotheses_of% rsa_key_pair_from_components_spec := by
  obtain ⟨t, ht⟩ := hd
  exact ⟨h, held, hi, nBytes, eBytes, eBytes, nBytes, nBytes, eBytes, eBytes, eBytes,
    karatsuba_products _ ht rfl (Or.inl (by decide +kernel)), trivial⟩

theorem rsaLoad2048 (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) :
    hypotheses_of% rsa2048_key_pair_from_pkcs1_spec := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨h, held, t, ht, hi, emptyBytes, ?_, trivial⟩
  intro k hk
  cases hk

theorem rsaLoad2048Pkcs8 (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) :
    hypotheses_of% rsa2048_key_pair_from_pkcs8_spec := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨h, held, t, ht, hi, emptyBytes, ?_, trivial⟩
  intro k hk
  cases hk

theorem rsa2048Private (ha : ∃ o, low.x86_64.cpu.HaveAvx2.check = ok o)
    (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t)) (hi : IfmaCheckReturns) :
    hypotheses_of% private_op_rsa2048_spec := by
  obtain ⟨t, ht⟩ := hd
  exact ⟨ha, t, ht, hi, privateKey, privateKeyInv, rfl, by decide +kernel, limbs 128#usize 0#usize 0,
    by decide, by decide +kernel, trivial⟩

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 4096 in
theorem rsaPrivateNew (hd : ∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (hn : low.x86_64.cpu.HaveAvx512ForRsa.check = ok none) : hypotheses_of% rsa_private_key_new_spec := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨h, held, ⟨none, hn⟩, privateKey.p, privateKey.q, privateKey.dp, privateKey.dq,
    privateKey.iqmp, privateKey.d, limbs 128#usize 32#usize modulus, 5#u64, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_,
    karatsuba_products _ ht rfl (Or.inl (by decide +kernel)), trivial⟩
  · unfold PrivKey.Clean; decide +kernel
  · unfold PrivKey.Clean; decide +kernel
  · unfold PrivKey.Clean; decide +kernel
  · unfold PrivKey.Clean; decide +kernel
  · unfold PrivKey.Clean; decide +kernel
-- END x86_64

-- portable: theorem rsa2048Mont : hypotheses_of% rsa2048_mont_products :=
-- portable:   ⟨modulus, by decide +kernel, trivial⟩

-- portable: theorem rsaPkcs1 (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% rsa_pkcs1_sha256_verify_spec :=
-- portable:   ⟨h, ⟨h.1, held⟩, signatureKey, modulus, 5, loaded,
-- portable:     rsa2048_mont_products modulus (by decide +kernel), emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaPss (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% rsa_pss_sha256_verify_spec := rsaPkcs1 h held

-- portable: theorem rsaVerifySafe (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% rsa_sha256_verify_panic_free :=
-- portable:   ⟨h, ⟨h.1, held⟩, signatureKey, modulus, 5, loaded,
-- portable:     by decide +kernel, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaSha1VerifySafe (h : Runs) (hs : Sha1Checks) :
-- portable:     hypotheses_of% rsa_sha1_verify_panic_free :=
-- portable:   ⟨h, sha1Blocks hs, signatureKey, modulus, 5, loaded,
-- portable:     by decide +kernel, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaSha512VerifySafe (h : Runs) (hs : RunsSha512) :
-- portable:     hypotheses_of% rsa_sha512_verify_panic_free :=
-- portable:   ⟨h, hs, signatureKey, modulus, 5, loaded,
-- portable:     by decide +kernel, emptyBytes, emptyBytes, emptyBound, trivial⟩

-- portable: theorem rsaLoadVerifySafe (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
-- portable:     hypotheses_of% rsa_spki_verify_panic_free :=
-- portable:   ⟨h, held, ⟨h.1, held⟩, spki, trivial⟩

-- END signing keys
end rind.x86_64.witness
