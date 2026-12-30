module
public import Rind.HypothesisWitness
public import Rind.RsaPrimes
public import Rind.Armv7.Rsa
public import Rind.Armv7.DigestWitnesses
@[expose] public section

/-! Keys that meet the hypotheses of armv7's RSA signing and loading theorems: a
2048-bit and a 4096-bit one, x86_64's `RsaWitnesses` fixtures without the
fields only that target has. -/

open Aeneas Aeneas.Std Result rind.spec

namespace rind.armv7.witness
open rind.armv7.rsa

private def limbs (capacity used : Usize) (value : Nat) : low.posint.PosInt capacity :=
  ⟨Array.make capacity (List.ofFn fun i : Fin capacity.val =>
    U64.ofNatCore ((value / 2 ^ (64 * i.val)) % 2 ^ 64) (Nat.mod_lt _ (by decide))) (by simp), used⟩

private def words (n value : Nat) : List U64 :=
  List.ofFn fun i : Fin n => U64.ofNatCore ((value / 2 ^ (64 * i.val)) % 2 ^ 64) (Nat.mod_lt _ (by decide))

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

private def fixture (pub : mid.rsa_pub.RsaPublicKey) (len wide bits : Usize) (p q d iqmp : Nat)
    (p0 q0 : U64) : mid.rsa_priv.RsaPrivateKey :=
  { «public» := pub
    p := limbs 64#usize len p
    q := limbs 64#usize len q
    d := limbs 128#usize wide d
    dp := limbs 64#usize len (d % (p - 1))
    dq := limbs 64#usize len (d % (q - 1))
    iqmp := limbs 64#usize len iqmp
    iqmp_mont := limbs 64#usize len (iqmp * 2 ^ bits.val % p)
    p_montifier := limbs 64#usize len (2 ^ (2 * bits.val) % p)
    q_montifier := limbs 64#usize len (2 ^ (2 * bits.val) % q)
    p0 := p0
    q0 := q0
    p_bits := bits
    q_bits := bits }

/-- `key`, whose PKCS#1 DER nothing has asked for yet. -/
private def unencoded (key : high.rsa.VerifyingKey) : high.signature.rsa.PublicKey :=
  ⟨key, ⟨⟨⟨Array.repeat 1088#usize 0#u8, 0#usize⟩⟩, Std.Array.empty U64⟩⟩

/-! ## RSA-2048 -/

private abbrev p : Nat := rind.spec.rsa.prime1024P
private abbrev q : Nat := rind.spec.rsa.prime1024Q
private abbrev n := p * q
-- Five is invertible modulo both p - 1 and q - 1.
private abbrev d := (3 * (p - 1) * (q - 1) + 1) / 5
private abbrev iqmp := 32429 * ((151 * p + 1) / (32429 - 32213)) % p

private def publicKey : mid.rsa_pub.RsaPublicKey :=
  ⟨Array.make 256#usize (words 32 n ++ words 32 (2 ^ 4096 % n) ++ List.replicate 192 0#u64)
    (by simp only [words, List.length_append, List.length_ofFn, List.length_replicate]; rfl),
    2048#usize, 5#u64, 18446744073709551615#u64⟩

private theorem loaded2048 : KeyLoaded publicKey n 5 := by
  unfold KeyLoaded PubKeyInv
  decide +kernel

private def privateKey := fixture publicKey 16#usize 32#usize 1024#usize p q d iqmp
  18446744073709551615#u64 18446744073709551615#u64

private theorem inv2048 : PrivKeyInv privateKey := by
  unfold PrivKeyInv
  refine ⟨loaded2048.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

private theorem pair2048 : RsaKeyPairOf ⟨privateKey, unencoded publicKey⟩ n 5 d p q (d % (p - 1)) (d % (q - 1)) iqmp := by
  refine ⟨inv2048, rfl, loaded2048, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | unfold rind.spec.rsa.CrtRelations; decide +kernel

/-! ## RSA-4096 -/

private abbrev pWide : Nat := rind.spec.rsa.prime2048P
private abbrev qWide : Nat := rind.spec.rsa.prime2048Q
private abbrev nWide := pWide * qWide
private abbrev dWide := (4 * (pWide - 1) * (qWide - 1) + 1) / 5
private abbrev iqmpWide := 116009 * ((1135 * pWide + 1) / (116009 - 112061)) % pWide

private def widePublic : mid.rsa_pub.RsaPublicKey :=
  ⟨Array.make 256#usize (words 64 nWide ++ words 64 (2 ^ 8192 % nWide) ++ List.replicate 128 0#u64)
    (by simp only [words, List.length_append, List.length_ofFn, List.length_replicate]; rfl),
    4096#usize, 5#u64, 18446744073709551615#u64⟩

private theorem loaded4096 : KeyLoaded widePublic nWide 5 := by
  unfold KeyLoaded PubKeyInv
  decide +kernel

private def wideKey := fixture widePublic 32#usize 64#usize 2048#usize pWide qWide dWide iqmpWide
  18446744073709551615#u64 18446744073709551615#u64

private theorem inv4096 : PrivKeyInv wideKey := by
  unfold PrivKeyInv
  refine ⟨loaded4096.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

private theorem pair4096 : RsaKeyPairOf ⟨wideKey, unencoded widePublic⟩ nWide 5 dWide pWide qWide (dWide % (pWide - 1))
    (dWide % (qWide - 1)) iqmpWide := by
  refine ⟨inv4096, rfl, loaded4096, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | decide +kernel | unfold rind.spec.rsa.CrtRelations; decide +kernel

/-! ## The witnesses -/

theorem privateOp (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : hypotheses_of% private_op_spec :=
  ⟨hc, privateKey, inv2048, Or.inl rfl, limbs 128#usize 0#usize 0, by decide, trivial⟩

theorem sign2048 (h : Runs) (hc : HashChecks) : hypotheses_of% rsa2048_pkcs1_sha256_sign_spec :=
  ⟨h, sha256Blocks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, _, _, _, _, _, _, _, _, _, pair2048,
    rind.spec.rsa.prime1024P_prime, rind.spec.rsa.prime1024Q_prime,
    by decide +kernel, by decide +kernel, by decide +kernel, empty, by decide, by decide, trivial⟩

theorem signPss2048 (h : Runs) (hc : HashChecks) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% rsa2048_pss_sha256_sign_spec := by
  obtain ⟨_, hb, rest⟩ := sign2048 h hc
  exact ⟨h, hb, hf, rest⟩

theorem signPssWith (h : Runs) (hc : HashChecks) (hf : getrandom.Returns 20#usize) :
    hypotheses_of% rsa_pss_with_sign_spec := by
  have hb := sha256Blocks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  exact ⟨h, .sha256, RsaHash.pssSpec256 hb, .Custom 20#u16, 20#usize, hf, hb.neon, _, _, _, _, _, _, _, _, _,
    pair2048, rind.spec.rsa.prime1024P_prime, rind.spec.rsa.prime1024Q_prime, Or.inl rfl, rfl, empty,
    by decide, by decide, trivial⟩

theorem sign4096 (h : Runs) (hc : HashChecks) : hypotheses_of% rsa4096_pkcs1_sha256_sign_spec :=
  ⟨h, sha256Blocks hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, _, _, _, _, _, _, _, _, _, pair4096,
    rind.spec.rsa.prime2048P_prime, rind.spec.rsa.prime2048Q_prime,
    by decide +kernel, by decide +kernel, by decide +kernel, empty, by decide, by decide, trivial⟩

/-! ## Loading -/

theorem privateNew (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : hypotheses_of% rsa_private_key_new_spec := by
  refine ⟨h, held, hc, privateKey.p, privateKey.q, privateKey.dp, privateKey.dq, privateKey.iqmp,
    privateKey.d, limbs 128#usize 32#usize n, 5#u64, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> unfold PrivKey.Clean <;> decide +kernel

theorem loadKey (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : hypotheses_of% rsa_key_pair_from_pkcs1_spec :=
  ⟨h, held, hc, empty, trivial⟩

end rind.armv7.witness
