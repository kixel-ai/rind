module
public import Rind.X86_64.OaepApi
public import Rind.X86_64.RsaDer
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Loading an RSAES-OAEP key

What `EncryptingKey` and `DecryptingKey` load, over their translation,
`Rind.X86_64.Rsa.Funs`: the RSA keys the signature API's loaders accept, and
those naming `id-RSAES-OAEP`, each bound to its algorithm with its public key's
PKCS#1 DER written at load. That DER always fits its buffer, so
`Buffer::encoded`'s `expect` never panics.
-/

namespace rind.x86_64
open rind.x86_64.rsa high.oaep

/-- A loaded OAEP key binds the requested algorithm and contains the
canonical PKCS#1 public key in its cached encoding. -/
def OaepPublic (a : OaepAlgorithm) (N E : Nat) (k : EncryptingKey) : Prop :=
  KeyLoaded k.key N E ∧ 2048 ≤ N.size ∧ k.algorithm = some a ∧
    high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref k.encoding ⦃ s =>
      s.val = rind.der.encRsaPub N E ⦄

theorem oaep_checked_spec (h : Runs) (a : OaepAlgorithm) (key : high.rsa.VerifyingKey)
    {N E : Nat} (hk : KeyLoaded key N E) (he : E < 2 ^ 33) :
    EncryptingKey.checked a key ⦃ r =>
      if 2048 ≤ N.size then ∃ k, r = .Ok k ∧ k.key = key ∧ OaepPublic a N E k
      else r = .Err (.KeyRejected .RsaModulus) ⦄ := by
  have hb := hk.1.2.2.2.2.2.2.2.2.2.2
  rw [hk.2.1] at hb
  have hm : high.signature.rsa.MIN_BITS.val = 2048 := by simp [global_simps]
  unfold EncryptingKey.checked high.rsa.VerifyingKey.modulus_len_bits mid.rsa_pub.RsaPublicKey.modulus_len_bits
  simp only [bind_ok, UScalar.le_equiv, ge_iff_le, hm, hb]
  split
  · rename_i hmin
    unfold EncryptingKey.new_unchecked
    simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair, Std.bind_assoc]
    apply WP.spec_bind (rsaDer.pkcs1_der_fits h hk he)
    rintro ⟨r, _⟩ ⟨der, rfl, hs, hl⟩
    simp only [uncurry_apply_pair, high.signature.Buffer.encoded, core.result.Result.expect, bind_ok]
    step with buffer_from_slice_spec (N := 1088#usize) der hl as ⟨b, hb⟩
    simp only [rsa.low.generic.zeroise.ZeroableRef.new, bind_ok, WP.spec_ok]
    exact ⟨_, rfl, rfl, hk, hmin, rfl, WP.spec_mono hb fun _ hb => hb.trans hs⟩
  · simp [WP.spec_ok, core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- Exact additional rejection condition after a successful public parse. -/
def OaepPublicLoad (a : OaepAlgorithm) (decode : List U8 → Option (List U8 × List U8)) (der : List U8)
    (r : core.result.Result EncryptingKey error.Error) : Prop :=
  match decode der with
  | none => ∃ err, r = .Err err
  | some (n, e) => match r with
    | .Ok k => OaepPublic a (beNat n) (beNat e) k ∧ e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e)
    | .Err _ => ¬ (e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e) ∧ 2048 ≤ (beNat n).size)

private theorem oaep_public_load (h : Runs) (a : OaepAlgorithm)
    {decode : List U8 → Option (List U8 × List U8)} {der : List U8}
    {m : Result (core.result.Result high.rsa.VerifyingKey error.Error)}
    (hm : m ⦃ r => rsaKeyLoad decode der r ⦄)
    (k : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error)
      high.rsa.VerifyingKey → Result (core.result.Result EncryptingKey error.Error))
    (hok : ∀ key, k (.Continue key) = EncryptingKey.checked a key)
    (herr : ∀ err, k (.Break (.Err err)) = ok (.Err err)) :
    (do
      let r ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      k cf) ⦃ r => OaepPublicLoad a decode der r ⦄ := by
  step with hm as ⟨r, hr⟩
  unfold rsaKeyLoad at hr
  unfold OaepPublicLoad
  rcases hd : decode der with _ | ⟨n, e⟩ <;> simp only [hd] at hr ⊢
  · obtain ⟨_, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, herr]
  rcases r with key | err
  · obtain ⟨hk, hl, ho⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hok]
    apply WP.spec_mono (oaep_checked_spec h a key hk ho.2.2.2.2.2)
    intro r hr
    split at hr
    · obtain ⟨k, rfl, _, hp⟩ := hr
      exact ⟨hp, hl, ho⟩
    · subst r
      exact fun ⟨_, _, hmin⟩ => by contradiction
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, herr, WP.spec_ok]
    exact fun ⟨hl, ho, _⟩ => hr ⟨hl, ho⟩

theorem rsa_oaep_encrypting_from_pkcs1_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (a : OaepAlgorithm) (der : Slice U8) :
    EncryptingKey.from_pkcs1 a der ⦃ r => OaepPublicLoad a rind.der.pkcs1Components der.val r ⦄ := by
  unfold EncryptingKey.from_pkcs1
  refine oaep_public_load h a (rsa_verifying_key_from_pkcs1_der_spec h held der) _ (fun _ => rfl) fun _ => ?_
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem rsa_oaep_encrypting_from_spki_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (a : OaepAlgorithm) (der : Slice U8) :
    EncryptingKey.from_spki a der ⦃ r => OaepPublicLoad a rind.der.spkiEncryptionComponents der.val r ⦄ := by
  unfold EncryptingKey.from_spki
  refine oaep_public_load h a (rsa_verifying_key_from_spki_der_encryption_spec h held der) _ (fun _ => rfl) fun _ => ?_
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- `EncryptingKey::from_components` of components whose bytes are `n` and
`e`, in full. -/
theorem rsa_oaep_encrypting_from_components_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (a : OaepAlgorithm) {T : Type} (inst : core.convert.AsRef T (Slice U8))
    (c : high.signature.rsa.PublicKeyComponents T) (n e : Slice U8)
    (hn : inst.as_ref c.n = ok n) (he : inst.as_ref c.e = ok e) :
    EncryptingKey.from_components inst a c ⦃ r => match r with
      | .Ok k => OaepPublic a (beNat n.val) (beNat e.val) k ∧ e.length ≤ 8 ∧ KeyOk (beNat n.val) (beNat e.val)
      | .Err _ => ¬ (n.val.head? ≠ some 0#u8 ∧ e.val.head? ≠ some 0#u8 ∧
          KeyOk (beNat n.val) (beNat e.val) ∧ 2048 ≤ (beNat n.val).size) ⦄ := by
  unfold EncryptingKey.from_components
  simp only [hn, he, bind_ok]
  step with from_components_spec h held n e as ⟨r, hr⟩
  rcases r with pk | err
  · obtain ⟨hk, hl, ho⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (oaep_checked_spec h a pk hk ho.2.2.2.2.2)
    intro r hr
    split at hr
    · obtain ⟨k, rfl, _, hp⟩ := hr
      exact ⟨hp, hl, ho⟩
    · subst r
      exact fun ⟨_, _, _, hmin⟩ => by contradiction
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
    exact fun ⟨hn, he, ho, _⟩ => hr ⟨hn, he, ho⟩

/-- A private load binds the algorithm to the private key's own public key. -/
def OaepPrivateLoad (a : OaepAlgorithm) (decode : List U8 → Option rind.der.RsaPrivV) (der : List U8)
    (r : core.result.Result DecryptingKey error.Error) : Prop :=
  match decode der with
  | none => ∃ err, r = .Err err
  | some v => match r with
    | .Ok k => RsaKeysOfV k.key k.public.key v ∧ OaepPublic a (beNat v.n) (beNat v.e) k.public
    | .Err _ => ¬ (CanLoad v ∧ 2048 ≤ (beNat v.n).size)

/-- `DecryptingKey::new` binds the key's own public key to the algorithm, and
refuses a modulus under 2048 bits. -/
theorem oaep_decrypting_new_spec (h : Runs) (a : OaepAlgorithm) (key : high.rsa.SigningKey) {N E : Nat}
    {P : high.rsa.VerifyingKey → Prop} (hp : high.rsa.SigningKey.public_key key ⦃ P ⦄)
    (hk : ∀ pk, P pk → KeyLoaded pk N E) (he : E < 2 ^ 33) :
    DecryptingKey.new a key ⦃ r =>
      if 2048 ≤ N.size then ∃ k, r = .Ok k ∧ k.key = key ∧ P k.public.key ∧ OaepPublic a N E k.public
      else r = .Err (.KeyRejected .RsaModulus) ⦄ := by
  unfold DecryptingKey.new
  step with hp as ⟨pk, hpk⟩
  step with oaep_checked_spec h a pk (hk pk hpk) he as ⟨r, hr⟩
  split at hr
  · rename_i hmin
    obtain ⟨k, rfl, rfl, ho⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, hmin, ↓reduceIte]
    exact ⟨_, rfl, rfl, hpk, ho⟩
  · rename_i hmin
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, hmin]

private theorem oaep_private_load (h : Runs) (a : OaepAlgorithm)
    {decode : List U8 → Option rind.der.RsaPrivV} {der : List U8}
    {m : Result (core.result.Result high.rsa.SigningKey error.Error)}
    (hm : m ⦃ r => SigningKeyLoad decode der r ⦄)
    (k : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error)
      high.rsa.SigningKey → Result (core.result.Result DecryptingKey error.Error))
    (hok : ∀ key, k (.Continue key) = DecryptingKey.new a key)
    (herr : ∀ err, k (.Break (.Err err)) = ok (.Err err)) :
    (do
      let r ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      k cf) ⦃ r => OaepPrivateLoad a decode der r ⦄ := by
  step with hm as ⟨r, hr⟩
  unfold SigningKeyLoad at hr
  unfold OaepPrivateLoad
  rcases hd : decode der with _ | v <;> simp only [hd] at hr ⊢
  · obtain ⟨_, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, herr]
  rcases r with key | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hok]
    apply WP.spec_mono (oaep_decrypting_new_spec h a key (rsa_signing_public_key_spec h key v hr)
      (fun _ hpk => hpk.1.2.2.1) hr.2.2.2.2.2.2.2.2.2.2.2.pub.2.2.2.2.2)
    intro r hr
    split at hr
    · obtain ⟨k, rfl, rfl, hk, hp⟩ := hr
      exact ⟨hk, hp⟩
    · subst r
      exact fun ⟨_, hmin⟩ => by contradiction
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, herr, WP.spec_ok]
    exact fun ⟨hc, _⟩ => hr hc

theorem rsa_oaep_decrypting_from_pkcs1_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
-- COPY-BEGIN x86_64
    (hi : IfmaCheckReturns) (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
-- COPY-END x86_64
    (a : OaepAlgorithm) (der : Slice U8) :
    DecryptingKey.from_pkcs1 a der ⦃ r => OaepPrivateLoad a rind.der.privateComponents der.val r ⦄ := by
  unfold DecryptingKey.from_pkcs1
-- COPY-BEGIN x86_64
  refine oaep_private_load h a (rsa_signing_key_from_pkcs1_spec h held hi hl der) _ (fun _ => rfl) fun _ => ?_
-- COPY-END x86_64
-- aarch64:   refine oaep_private_load h a (rsa_signing_key_from_pkcs1_spec h held der) _ (fun _ => rfl) fun _ => ?_
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem rsa_oaep_decrypting_from_pkcs8_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ())
-- COPY-BEGIN x86_64
    (hi : IfmaCheckReturns) (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
-- COPY-END x86_64
    (a : OaepAlgorithm) (der : Slice U8) :
    DecryptingKey.from_pkcs8 a der ⦃ r => OaepPrivateLoad a rind.der.pkcs8PrivateComponentsEncryption der.val r ⦄ := by
  unfold DecryptingKey.from_pkcs8
-- COPY-BEGIN x86_64
  refine oaep_private_load h a (rsa_signing_key_from_pkcs8_encryption_spec h held hi hl der) _ (fun _ => rfl) fun _ => ?_
-- COPY-END x86_64
-- aarch64:   refine oaep_private_load h a (rsa_signing_key_from_pkcs8_encryption_spec h held der) _ (fun _ => rfl) fun _ => ?_
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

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
    (a : OaepAlgorithm) {T : Type} (inst : core.convert.AsRef T (Slice U8))
    (c : high.signature.rsa.PublicKeyComponents T) (n e : Slice U8)
    (hn : inst.as_ref c.n = ok n) (he : inst.as_ref c.e = ok e) :
    PanicFree (EncryptingKey.from_components inst a c) :=
  .of_spec (rsa_oaep_encrypting_from_components_spec h held a inst c n e hn he)

theorem rsa_oaep_decrypting_from_pkcs1_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
-- COPY-BEGIN x86_64
    (hi : IfmaCheckReturns) (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
-- COPY-END x86_64
    (a : OaepAlgorithm) (der : Slice U8) :
    PanicFree (DecryptingKey.from_pkcs1 a der) :=
-- COPY-BEGIN x86_64
  .of_spec (rsa_oaep_decrypting_from_pkcs1_spec h held hi hl a der)
-- COPY-END x86_64
-- aarch64:   .of_spec (rsa_oaep_decrypting_from_pkcs1_spec h held a der)

theorem rsa_oaep_decrypting_from_pkcs8_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
-- COPY-BEGIN x86_64
    (hi : IfmaCheckReturns) (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
-- COPY-END x86_64
    (a : OaepAlgorithm) (der : Slice U8) :
    PanicFree (DecryptingKey.from_pkcs8 a der) :=
-- COPY-BEGIN x86_64
  .of_spec (rsa_oaep_decrypting_from_pkcs8_spec h held hi hl a der)
-- COPY-END x86_64
-- aarch64:   .of_spec (rsa_oaep_decrypting_from_pkcs8_spec h held a der)

variable {Self C S : Type} {inst : high.hash.Hash Self C S} {H : List Byte → List Byte}
  {B max : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}

theorem rsa_oaep_encrypt_panic_free (h : Runs) {L : Usize} (hs : HashSpec inst H B L.val max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.id = L.val ⦄)
    (hL : 0 < L.val) (hmax : 2048 ≤ max) (hf : getrandom.Returns L)
    (pk : high.oaep.EncryptingKey) (ha : OaepBound pk inst)
    (N E : Nat) (hk : KeyLoaded pk.key N E)
-- COPY-BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64)) (hi : IfmaCheckReturns)
-- COPY-END x86_64
    (message label : Slice U8) (hl : label.length ≤ max) :
    PanicFree (pk.encrypt message label) :=
-- COPY-BEGIN x86_64
  .of_spec (rsa_oaep_encrypt_spec h hs hnew hz hL hmax hf pk ha N E hk hp hi message label hl)
-- COPY-END x86_64
-- aarch64:   .of_spec (rsa_oaep_encrypt_spec h hs hnew hz hL hmax hf pk ha N E hk message label hl)

theorem rsa_oaep_decrypt_panic_free (h : Runs) {L : Nat} (hs : HashSpec inst H B L max Abs CAbs)
    (hnew : inst.new ⦃ c => CAbs [] c ⦄) (hz : inst.zeroed_output ⦃ d => outLen d.id = L ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) (held : low.entry.Entry.assert_held = ok ())
-- COPY-BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hi : IfmaCheckReturns)
-- COPY-END x86_64
    (dk : high.oaep.DecryptingKey) (ha : OaepBound dk.public inst)
    (N E D P Q DP DQ QI : Nat) (hk : RsaKeysOf dk.key dk.public.key N E D P Q DP DQ QI)
-- COPY-BEGIN x86_64
    (hp : MontProducts ((N.size + 63) / 64))
    (hcrt : dk.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- COPY-END x86_64
-- aarch64:     (hcrt : dk.key.p.used.val = 16 ∨ dk.key.p.used.val = 32)
    (ciphertext label : Slice U8) (hl : label.length ≤ max) :
    PanicFree (dk.decrypt ciphertext label) :=
-- COPY-BEGIN x86_64
  .of_spec (rsa_oaep_decrypt_spec h hs hnew hz hL hmax held adx hadx hi dk ha N E D P Q DP DQ QI hk hp hcrt ciphertext label hl)
-- COPY-END x86_64
-- aarch64:   .of_spec (rsa_oaep_decrypt_spec h hs hnew hz hL hmax held dk ha N E D P Q DP DQ QI hk hcrt ciphertext label hl)

end rind.x86_64
