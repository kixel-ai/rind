module
public import Rind.PanicFree
public import Rind.Portable.RsaDispatch
public import Rind.Portable.MlKem
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# Panic freedom for RSA and ML-KEM on the portable backend

As `Rind/X86_64/PanicFree.lean` states x86_64's: RSA public-key loading for
every DER input, and SHA-256 verification with any key it loads, of any
signature and any message within `maxInput`. The loaders' bound of 8192 bits
is what `mont_products` needs of the modulus. Then ML-KEM's ciphertexts,
encapsulation and decapsulation keys, and decapsulation, as x86_64's, but
with no CPU check left to assume: `MlKemApi.portable_dispatch` discharges
them, since the portable backend runs rind's own arithmetic everywhere.
-/

namespace rind.portable

theorem rsa_signature_from_pkcs1_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_pkcs1 der) :=
  .of_spec (rsa_signature_from_pkcs1_load_spec h hheld der)

theorem rsa_signature_from_spki_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_spki der) :=
  .of_spec (rsa_signature_from_spki_load_spec h hheld der)

/-- PKCS#1 v1.5 and PSS verification with SHA-256 never panic on a loaded key
of at most 8192 bits, whatever the signature. -/
theorem rsa_sha256_verify_panic_free (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size ≤ 8192) (message signature : Slice U8)
    (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := mont_products (by omega)
  ⟨.of_spec (rsa_pkcs1_sha256_verify_spec h hb pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha256_verify_spec h hb pk N E hk hP message signature hm)⟩

/-- `PublicKey::from_spki` never panics, and neither does SHA-256 verification
with any key it returns. -/
theorem rsa_spki_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (der : Slice U8) :
    high.signature.rsa.PublicKey.from_spki der ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ message signature : Slice U8, message.length ≤ maxInput →
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message
          signature) ∧
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message
          signature) ⦄ := by
  apply WP.spec_mono (rsa_signature_from_spki_load_spec h hheld der)
  rintro r hr pk rfl message signature hm
  unfold rsaLoadDer at hr
  split at hr
  · simp at hr
  · exact rsa_sha256_verify_panic_free h hb pk _ _ hr.1 hr.2.2.1 message signature hm

/-- As `rsa_spki_verify_panic_free`, for `PublicKey::from_pkcs1`'s PKCS#1 DER. -/
theorem rsa_pkcs1_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (der : Slice U8) :
    high.signature.rsa.PublicKey.from_pkcs1 der ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ message signature : Slice U8, message.length ≤ maxInput →
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message
          signature) ∧
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message
          signature) ⦄ := by
  apply WP.spec_mono (rsa_signature_from_pkcs1_load_spec h hheld der)
  rintro r hr pk rfl message signature hm
  unfold rsaLoadDer at hr
  split at hr
  · simp at hr
  · exact rsa_sha256_verify_panic_free h hb pk _ _ hr.1 hr.2.2.1 message signature hm

/-! ## ML-KEM keys, ciphertexts, and decapsulation -/

section
open Spec Spec.MLKEM rind.spec.mlkem rind.portable.mlkem
open MlKemApi MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open scoped Spec.Notations

theorem mlkem_ciphertext_new_panic_free (ps : ParameterSet) (bytes : Slice U8) :
    PanicFree (high.kem.Ciphertext.new (alg ps) bytes) :=
  .of_spec (ciphertext_new_spec ps bytes)

/-- `EncapsulationKey::new` never panics: it returns, or diverges only where
FIPS 203's `SampleNTT` would. -/
theorem mlkem_encapsulation_key_new_panic_free (h : Runs) (h3 : RunsSha3) (ps : ParameterSet)
    (bytes : Slice U8) :
    PanicFree (high.kem.EncapsulationKey.new (alg ps) bytes) := by
  obtain ⟨hs, -, hv, -, -⟩ := portable_dispatch ps
  obtain ⟨h1, h2⟩ := encapsulation_key_new_fips h hs h3 ps hv bytes
  refine Classical.byContradiction fun hpf => hpf (.of_spec (h1 ?_))
  intro hvg hl hkc
  by_contra hH
  exact hpf (.of_dspec (h2 hvg hl hkc hH))

/-- `DecapsulationKey::new` never panics: it returns, or diverges only where
FIPS 203's `SampleNTT` would. -/
theorem mlkem_decapsulation_key_new_panic_free (h : Runs) (h3 : RunsSha3) (ps : ParameterSet)
    (bytes : Slice U8) :
    PanicFree (high.kem.DecapsulationKey.new (params ps) bytes) := by
  obtain ⟨hs, -, hv, -, -⟩ := portable_dispatch ps
  obtain ⟨h1, h2⟩ := new_fips h hs h3 ps hv bytes
  refine Classical.byContradiction fun hpf => hpf (.of_spec (h1 ?_))
  intro hl hacc
  by_contra hH
  exact hpf (.of_dspec (h2 hl hacc hH))

/-- Decapsulating any ciphertext never panics, with a key that holds `D`: it
returns, or diverges only where FIPS 203's `SampleNTT` would. -/
theorem mlkem_decapsulate_panic_free (h : Runs) (h3 : RunsSha3) (ps : ParameterSet)
    (sk : high.kem.DecapsulationKey (alg ps)) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D)
    (c : high.kem.Ciphertext (alg ps)) :
    PanicFree (high.kem.DecapsulationKey.decapsulate (alg ps) sk c) := by
  obtain ⟨hs, hkc, -, -, -⟩ := portable_dispatch ps
  have hd := decapsulate_fips h hs h3 ps sk (fun _ _ => hkc) D hk c
  refine Classical.byContradiction fun hpf => hpf (.of_spec (hd.1 ?_))
  intro hn1 hn2
  by_contra hH
  exact hpf (.of_dspec (hd.2 hn1 hn2 hH))

end

end rind.portable
