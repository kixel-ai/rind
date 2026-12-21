module
public import Rind.X86_64.RsaOaepApi
public import Rind.X86_64.RsaDer
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Loading an RSAES-OAEP key

The signature loaders already pair a private key with its public clone.
Reuse those models here. Their public wrapper holds only the verifying key,
so discarding it leaves exactly the argument of `checked`. `new_unchecked`
is quoted in `RsaOaepApi`, and `Buffer::encode` in `SignatureBuffer`.
`admin/prove` checks these loaders against their Rust definitions.

```rust
use super::signature::rsa::{MIN_BITS as RSA_MIN_BITS, PublicKeyComponents};

    pub fn generate(algorithm: &'static OaepAlgorithm, size: RsaKeySize) -> Result<Self, Error> {
        Self::new(algorithm, rsa::SigningKey::generate(size)?)
    }

    pub fn from_pkcs8(algorithm: &'static OaepAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::new(algorithm, rsa::SigningKey::from_pkcs8_der(der)?)
    }

    pub fn from_pkcs1(algorithm: &'static OaepAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::new(algorithm, rsa::SigningKey::from_pkcs1_der(der)?)
    }

    fn new(algorithm: &'static OaepAlgorithm, key: rsa::SigningKey) -> Result<Self, Error> {
        // A private key's modulus may be 2047 bits, which the public key refuses.
        let public = EncryptingKey::checked(algorithm, key.public_key())?;
        Ok(Self { key, public })
    }

    pub fn from_pkcs1(algorithm: &'static OaepAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::checked(algorithm, rsa::VerifyingKey::from_pkcs1_der(der)?)
    }

    pub fn from_spki(algorithm: &'static OaepAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::checked(algorithm, rsa::VerifyingKey::from_spki_der(der)?)
    }

    pub fn from_components(
        algorithm: &'static OaepAlgorithm,
        components: &PublicKeyComponents<impl AsRef<[u8]>>,
    ) -> Result<Self, Error> {
        Self::checked(
            algorithm,
            rsa::VerifyingKey::from_components(components.n.as_ref(), components.e.as_ref())?,
        )
    }

    fn checked(algorithm: &'static OaepAlgorithm, key: rsa::VerifyingKey) -> Result<Self, Error> {
        match key.modulus_len_bits() >= RSA_MIN_BITS {
            true => Ok(Self::new_unchecked(algorithm, key)),
            false => Err(KeyFormatError::RsaModulus.into()),
        }
    }

```
-/

namespace rind.x86_64
open rind.x86_64.rsa high.oaep

namespace high.oaep

/-- `Buffer::encode` expects the public key to fit. -/
def EncryptingKey.new_unchecked (a : OaepAlgorithm) (key : high.rsa.VerifyingKey) :
    Result EncryptingKey := do
  let r ← high.signature.Buffer.write 1088#usize (high.rsa.VerifyingKey.to_pkcs1_der key)
  match r with
  | .Ok b => ok ⟨key, a, b⟩
  | .Err _ => fail .panic

def EncryptingKey.checked (a : OaepAlgorithm) (key : high.rsa.VerifyingKey) :
    Result (core.result.Result EncryptingKey error.Error) := do
  let bits ← high.rsa.VerifyingKey.modulus_len_bits key
  if bits.val ≥ 2048 then
    let k ← EncryptingKey.new_unchecked a key
    ok (.Ok k)
  else ok (.Err (.KeyRejected .RsaModulus))

def EncryptingKey.load (a : OaepAlgorithm)
    (load : Result (core.result.Result high.signature.rsa.PublicKey error.Error)) :
    Result (core.result.Result EncryptingKey error.Error) := do
  let r ← load
  match r with
  | .Ok key => EncryptingKey.checked a key.key
  | .Err err => ok (.Err err)

def EncryptingKey.from_pkcs1 (a : OaepAlgorithm) (der : Slice U8) :=
  EncryptingKey.load a (high.signature.rsa.PublicKey.from_pkcs1 der)

def EncryptingKey.from_spki (a : OaepAlgorithm) (der : Slice U8) :=
  EncryptingKey.load a (high.signature.rsa.PublicKey.from_spki der)

def EncryptingKey.from_components (a : OaepAlgorithm) (n e : Slice U8) :=
  EncryptingKey.load a (high.signature.rsa.PublicKey.from_components n e)

def DecryptingKey.load (a : OaepAlgorithm)
    (load : Result (core.result.Result high.signature.rsa.KeyPair error.Error)) :
    Result (core.result.Result DecryptingKey error.Error) := do
  let r ← load
  match r with
  | .Ok kp =>
    let pk ← EncryptingKey.checked a kp.public.key
    match pk with
    | .Ok key => ok (.Ok ⟨kp.key, key⟩)
    | .Err err => ok (.Err err)
  | .Err err => ok (.Err err)

def DecryptingKey.from_pkcs1 (a : OaepAlgorithm) (der : Slice U8) :=
  DecryptingKey.load a (high.signature.rsa.KeyPair.from_pkcs1 der)

def DecryptingKey.from_pkcs8 (a : OaepAlgorithm) (der : Slice U8) :=
  DecryptingKey.load a (high.signature.rsa.KeyPair.from_pkcs8 der)

end high.oaep

/-- A loaded OAEP key binds the requested algorithm and contains the
canonical PKCS#1 public key in its cached encoding. -/
def OaepPublic (a : OaepAlgorithm) (N E : Nat) (k : EncryptingKey) : Prop :=
  KeyLoaded k.key N E ∧ 2048 ≤ N.size ∧ k.algorithm = a ∧
    high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref k.encoding ⦃ s =>
      s.val = rind.der.encRsaPub N E ⦄

theorem oaep_checked_spec (h : Runs) (a : OaepAlgorithm) (key : high.rsa.VerifyingKey)
    {N E : Nat} (hk : KeyLoaded key N E) (he : E < 2 ^ 33) :
    EncryptingKey.checked a key ⦃ r =>
      if 2048 ≤ N.size then ∃ k, r = .Ok k ∧ k.key = key ∧ OaepPublic a N E k
      else r = .Err (.KeyRejected .RsaModulus) ⦄ := by
  have hb := hk.1.2.2.2.2.2.2.2.2.2.2
  rw [hk.2.1] at hb
  unfold EncryptingKey.checked high.rsa.VerifyingKey.modulus_len_bits mid.rsa_pub.RsaPublicKey.modulus_len_bits
  simp only [bind_ok, hb, ge_iff_le]
  split
  · rename_i hmin
    have write : high.signature.Buffer.write 1088#usize (high.rsa.VerifyingKey.to_pkcs1_der key) ⦃ r =>
        ∃ b, r = .Ok b ∧ high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref b ⦃ s =>
          s.val = rind.der.encRsaPub N E ⦄ ⦄ := by
      unfold high.signature.Buffer.write high.signature.Buffer.new
      simp only [lift, bind_ok, Array.to_slice_mut]
      have hz : (Array.repeat 1088#usize 0#u8).to_slice.length = 1088 := by
        simp only [Slice.length, Array.val_to_slice]; exact (Array.repeat 1088#usize 0#u8).property
      apply WP.spec_bind (rsaDer.to_pkcs1_der_spec h key hk he _ hz)
      rintro ⟨r, out⟩ ⟨s, rfl, hs, hl, ht⟩
      have hlen : s.length ≤ 1088 := by
        have hh := congrArg List.length ht
        rw [List.length_take] at hh
        unfold Slice.length at *
        omega
      simp only [WP.spec_ok]
      refine ⟨_, rfl, ?_⟩
      apply WP.spec_mono (buffer_as_ref_spec _ (by exact hlen))
      intro b hb'
      rw [hb', Array.from_slice_val _ _ hl]
      exact ht.trans hs
    unfold EncryptingKey.new_unchecked
    step with write as ⟨r, b, hr, hs⟩
    subst r
    simp only [bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, hk, hmin, rfl, hs⟩
  · simp [WP.spec_ok]

/-- Exact additional rejection condition after a successful public parse. -/
def OaepPublicLoad (a : OaepAlgorithm) (decode : List U8 → Option (List U8 × List U8)) (der : List U8)
    (r : core.result.Result EncryptingKey error.Error) : Prop :=
  match decode der with
  | none => ∃ err, r = .Err err
  | some (n, e) => match r with
    | .Ok k => OaepPublic a (beNat n) (beNat e) k ∧ e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e)
    | .Err _ => ¬ (e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e) ∧ 2048 ≤ (beNat n).size)

private theorem oaep_public_load (h : Runs) (a : OaepAlgorithm) (decode : List U8 → Option (List U8 × List U8))
    (der : List U8) (load : Result (core.result.Result high.signature.rsa.PublicKey error.Error))
    (hs : load ⦃ r => rsaLoadDer decode der r ⦄) :
    EncryptingKey.load a load ⦃ r => OaepPublicLoad a decode der r ⦄ := by
  unfold EncryptingKey.load
  step with hs as ⟨r, hr⟩
  unfold rsaLoadDer at hr
  unfold OaepPublicLoad
  rcases hd : decode der with _ | ⟨n, e⟩ <;> simp only [hd] at hr ⊢
  · obtain ⟨_, rfl⟩ := hr
    simp [WP.spec_ok]
  rcases r with pk | err
  · obtain ⟨hk, _, _, hl, ho⟩ := hr
    apply WP.spec_mono (oaep_checked_spec h a pk.key hk ho.2.2.2.2.2)
    intro r hr
    split at hr
    · obtain ⟨k, rfl, _, hp⟩ := hr
      exact ⟨hp, hl, ho⟩
    · subst r
      exact fun ⟨_, _, hmin⟩ => by contradiction
  · simp only [WP.spec_ok]
    exact fun ⟨hl, ho, _⟩ => hr ⟨hl, ho⟩

theorem rsa_oaep_encrypting_from_pkcs1_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (a : OaepAlgorithm) (der : Slice U8) :
    EncryptingKey.from_pkcs1 a der ⦃ r => OaepPublicLoad a rind.der.pkcs1Components der.val r ⦄ :=
  oaep_public_load h a _ _ _ (rsa_signature_from_pkcs1_load_spec h held der)

theorem rsa_oaep_encrypting_from_spki_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (a : OaepAlgorithm) (der : Slice U8) :
    EncryptingKey.from_spki a der ⦃ r => OaepPublicLoad a rind.der.spkiComponents der.val r ⦄ :=
  oaep_public_load h a _ _ _ (rsa_signature_from_spki_load_spec h held der)

theorem rsa_oaep_encrypting_from_components_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (a : OaepAlgorithm) (n e : Slice U8) :
    EncryptingKey.from_components a n e ⦃ r => match r with
      | .Ok k => OaepPublic a (beNat n.val) (beNat e.val) k ∧ e.length ≤ 8 ∧ KeyOk (beNat n.val) (beNat e.val)
      | .Err _ => ¬ (n.val.head? ≠ some 0#u8 ∧ e.val.head? ≠ some 0#u8 ∧
          KeyOk (beNat n.val) (beNat e.val) ∧ 2048 ≤ (beNat n.val).size) ⦄ := by
  unfold EncryptingKey.from_components EncryptingKey.load high.signature.rsa.PublicKey.from_components
  step with from_components_spec h held n e as ⟨r, hr⟩
  rcases r with pk | err
  · obtain ⟨hk, hl, ho⟩ := hr
    simp only [high.signature.rsa.PublicKey.from_key, bind_ok]
    apply WP.spec_mono (oaep_checked_spec h a pk hk ho.2.2.2.2.2)
    intro r hr
    split at hr
    · obtain ⟨k, rfl, _, hp⟩ := hr
      exact ⟨hp, hl, ho⟩
    · subst r
      exact fun ⟨_, _, _, hmin⟩ => by contradiction
  · simp only [bind_ok, WP.spec_ok]
    exact fun ⟨hn, he, ho, _⟩ => hr ⟨hn, he, ho⟩

/-- A private load binds the algorithm to the private key's own public key. -/
def OaepPrivateLoad (a : OaepAlgorithm) (decode : List U8 → Option rind.der.RsaPrivV) (der : List U8)
    (r : core.result.Result DecryptingKey error.Error) : Prop :=
  match decode der with
  | none => ∃ err, r = .Err err
  | some v => match r with
    | .Ok k => RsaKeyPairOfV ⟨k.key, ⟨k.public.key⟩⟩ v ∧ OaepPublic a (beNat v.n) (beNat v.e) k.public
    | .Err _ => ¬ (CanLoad v ∧ 2048 ≤ (beNat v.n).size)

private theorem oaep_private_load (h : Runs) (a : OaepAlgorithm) (decode : List U8 → Option rind.der.RsaPrivV)
    (der : List U8) (load : Result (core.result.Result high.signature.rsa.KeyPair error.Error))
    (hs : load ⦃ r => KeyPairLoad decode der r ⦄) :
    DecryptingKey.load a load ⦃ r => OaepPrivateLoad a decode der r ⦄ := by
  unfold DecryptingKey.load
  step with hs as ⟨r, hr⟩
  unfold KeyPairLoad at hr
  unfold OaepPrivateLoad
  rcases hd : decode der with _ | v <;> simp only [hd] at hr ⊢
  · obtain ⟨_, rfl⟩ := hr
    simp [WP.spec_ok]
  rcases r with kp | err
  · step with oaep_checked_spec h a kp.public.key hr.1.2.2.1 hr.2.2.pub.2.2.2.2.2 as ⟨r, hk⟩
    split at hk
    · obtain ⟨k, rfl, he, hp⟩ := hk
      simp only [WP.spec_ok, he]
      exact ⟨hr.1, hr.2, hp⟩
    · subst r
      simp only [WP.spec_ok]
      exact fun ⟨_, hmin⟩ => by contradiction
  · simp only [WP.spec_ok]
    exact fun ⟨hc, _⟩ => hr hc

theorem rsa_oaep_decrypting_from_pkcs1_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
-- BEGIN x86_64
    (hi : IfmaCheckReturns) (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
-- END x86_64
    (a : OaepAlgorithm) (der : Slice U8) :
    DecryptingKey.from_pkcs1 a der ⦃ r => OaepPrivateLoad a rind.der.privateComponents der.val r ⦄ :=
-- BEGIN x86_64
  oaep_private_load h a _ _ _ (rsa_key_pair_from_pkcs1_spec h held hi hl der)
-- END x86_64
-- aarch64:   oaep_private_load h a _ _ _ (rsa_key_pair_from_pkcs1_spec h held der)

theorem rsa_oaep_decrypting_from_pkcs8_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
-- BEGIN x86_64
    (hi : IfmaCheckReturns) (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
-- END x86_64
    (a : OaepAlgorithm) (der : Slice U8) :
    DecryptingKey.from_pkcs8 a der ⦃ r => OaepPrivateLoad a rind.der.pkcs8PrivateComponents der.val r ⦄ :=
-- BEGIN x86_64
  oaep_private_load h a _ _ _ (rsa_key_pair_from_pkcs8_spec h held hi hl der)
-- END x86_64
-- aarch64:   oaep_private_load h a _ _ _ (rsa_key_pair_from_pkcs8_spec h held der)

/-! ## Panic freedom for every key encoding, message and ciphertext -/

theorem rsa_oaep_encrypting_from_pkcs1_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (a : OaepAlgorithm) (der : Slice U8) :
    PanicFree (EncryptingKey.from_pkcs1 a der) :=
  .of_spec (rsa_oaep_encrypting_from_pkcs1_spec h held a der)

theorem rsa_oaep_encrypting_from_spki_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (a : OaepAlgorithm) (der : Slice U8) :
    PanicFree (EncryptingKey.from_spki a der) :=
  .of_spec (rsa_oaep_encrypting_from_spki_spec h held a der)

theorem rsa_oaep_encrypting_from_components_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (a : OaepAlgorithm) (n e : Slice U8) :
    PanicFree (EncryptingKey.from_components a n e) :=
  .of_spec (rsa_oaep_encrypting_from_components_spec h held a n e)

theorem rsa_oaep_decrypting_from_pkcs1_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
-- BEGIN x86_64
    (hi : IfmaCheckReturns) (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
-- END x86_64
    (a : OaepAlgorithm) (der : Slice U8) :
    PanicFree (DecryptingKey.from_pkcs1 a der) :=
-- BEGIN x86_64
  .of_spec (rsa_oaep_decrypting_from_pkcs1_spec h held hi hl a der)
-- END x86_64
-- aarch64:   .of_spec (rsa_oaep_decrypting_from_pkcs1_spec h held a der)

theorem rsa_oaep_decrypting_from_pkcs8_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
-- BEGIN x86_64
    (hi : IfmaCheckReturns) (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
-- END x86_64
    (a : OaepAlgorithm) (der : Slice U8) :
    PanicFree (DecryptingKey.from_pkcs8 a der) :=
-- BEGIN x86_64
  .of_spec (rsa_oaep_decrypting_from_pkcs8_spec h held hi hl a der)
-- END x86_64
-- aarch64:   .of_spec (rsa_oaep_decrypting_from_pkcs8_spec h held a der)

variable {Self C S : Type} {inst : high.hash.Hash Self C S} {H : List Byte → List Byte}
  {B max : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}

theorem rsa_oaep_encrypt_panic_free (h : Runs) {L : Usize} (hs : HashSpec inst H B L.val max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.algorithm = L.val ⦄)
    (hL : 0 < L.val) (hmax : 2048 ≤ max) (hf : getrandom.Returns L)
    (pk : high.oaep.EncryptingKey) (ha : pk.algorithm = high.oaep.algorithmFor inst)
    (N E : Nat) (hk : KeyLoaded pk.key N E)
-- BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64)) (hi : IfmaCheckReturns)
-- END x86_64
    (message label : Slice U8) (hl : label.length ≤ max) :
    PanicFree (pk.encrypt message label) :=
-- BEGIN x86_64
  .of_spec (rsa_oaep_encrypt_spec h hs hnew hz hL hmax hf pk ha N E hk hp hi message label hl)
-- END x86_64
-- aarch64:   .of_spec (rsa_oaep_encrypt_spec h hs hnew hz hL hmax hf pk ha N E hk message label hl)

theorem rsa_oaep_decrypt_panic_free (h : Runs) {L : Nat} (hs : HashSpec inst H B L max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.algorithm = L ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) (held : low.entry.Entry.assert_held = ok ())
-- BEGIN x86_64
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hi : IfmaCheckReturns)
-- END x86_64
    (dk : high.oaep.DecryptingKey) (ha : dk.public.algorithm = high.oaep.algorithmFor inst)
    (N E D P Q DP DQ QI : Nat) (hk : RsaKeyPairOf ⟨dk.key, ⟨dk.public.key⟩⟩ N E D P Q DP DQ QI)
-- BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64))
    (hcrt : dk.key.ifma.w = 0#usize → MontProducts (keyWords P Q) ∧
      (keyWords P Q = 16 ∨ keyWords P Q = 32))
-- END x86_64
-- aarch64:     (hcrt : dk.key.p.used.val = 16 ∨ dk.key.p.used.val = 32)
    (ciphertext label : Slice U8) (hl : label.length ≤ max) :
    PanicFree (dk.decrypt ciphertext label) :=
-- BEGIN x86_64
  .of_spec (rsa_oaep_decrypt_spec h hs hnew hz hL hmax held t hadx hi dk ha N E D P Q DP DQ QI hk hp hcrt ciphertext label hl)
-- END x86_64
-- aarch64:   .of_spec (rsa_oaep_decrypt_spec h hs hnew hz hL hmax held dk ha N E D P Q DP DQ QI hk hcrt ciphertext label hl)

end rind.x86_64
