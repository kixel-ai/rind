module
public import Rind.Bytes
public import Rind.X86_64.Hpke
public import Rind.X86_64.X25519Agreement
public import Rind.X86_64.P256Agreement
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.P521Agreement
public import Rind.X86_64.Setup.Funs
public import Rind.X86_64.EcdsaPublicKey

-- quote: rind/src/high/agreement.rs|    fn decode_spki<
-- quote: rind/src/high/agreement.rs|    pub fn from_spki(algorithm:

-- COPY-BEGIN assembly
public import Rind.X86_64.XWingApi
-- COPY-END assembly
-- armv7: public import Rind.Armv7.MlKemCoding
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke
open rind.x86_64.curves rind.x86_64.kdf rind.x86_64.nist rind.x86_64.mlkem

/-!
# HPKE base mode over the agreement and KEM APIs

`Ready` connects sender and recipient setup to their first operation.
`ExportOnly` is the corresponding invariant for the export-only suite.
The KEM lemmas take the underlying primitive's result as a hypothesis.
`PublicHandle` and `PrivateHandle` identify the KEM of a boxed key. The
descriptors and matching keys are inputs. `HpkeConstructors` proves the public
constructors and supplies the agreement and KEM results. armv7's copy, which proves
DHKEM alone, leaves out the `assembly` sections: the post-quantum KEMs and private
key serialization.
-/

namespace rind.x86_64.setup
-- armv7: open rind.armv7.chacha20poly1305 (JointInputs)

/-- Base mode binds both contexts to the same suite ID and KEM transcript. -/
def Ready (suite : high.hpke.Suite) (kem : high.hpke.Kem) (ss info : List Byte)
    (holds : List Byte → aead.Key → Prop) (s : high.hpke.Sealing) (ex : high.hpke.Exporter) : Prop :=
  let a := suite.kdf.hkdf
  let sid := hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val
  holds (scheduleKey (hmacOf a) (tagLen a) sid ss info
    (symmetric.aead.Algorithm.key_len suite.aead.algorithm).val) s.key ∧
  bv s.base_nonce.val = scheduleBaseNonce (hmacOf a) (tagLen a) sid ss info 12 ∧
  s.seq = 0#u64 ∧
  ExporterOf a sid (scheduleExporterSecret (hmacOf a) (tagLen a) sid ss info) ex

/-- Export-only setup holds the export-only suite's ID and exporter secret. -/
def ExportOnly (k : high.hpke.Kdf) (kem : high.hpke.Kem) (ss info : List Byte)
    (ex : high.hpke.Exporter) : Prop :=
  ExporterOf k.hkdf (exportOnlySuiteId kem.id.val k.id.val)
    (exportOnlySecret (hmacOf k.hkdf) (tagLen k.hkdf) kem.id.val k.id.val ss info) ex

variable {suite : high.hpke.Suite} {kem : high.hpke.Kem} {ss : List Byte}
  {info : Slice U8} {holds : List Byte → aead.Key → Prop}
  {pk : high.hpke.PublicKey} {sk : high.hpke.PrivateKey}
  {enc : high.hpke.EncapsulatedKey} {wire : Slice U8}

theorem divergent {α : Type} {m : Result α} (h : m ⦃ _ => False ⦄div) : m = .div := by
  cases m with
  | ret x => exact ((WP.dspec_ok x).mp h).elim
  | vis e k => exact ((WP.dspec_vis e k).mp h).elim
  | div => rfl

/-- Base and export-only setup share the KEM invocation. Keep each outcome
conditional so a witness needs neither a successful nor a divergent KEM. -/
theorem sender_result (he : ∃ e, low.entry.Entry.new_secret = ok e) (k : high.hpke.Kdf)
    (pk : high.hpke.PublicKey) (info : Slice U8) :
    (∀ (aead : high.hpke.Aead) {kem : high.hpke.Kem} {ss : List Byte} {enc : high.hpke.EncapsulatedKey}
        {holds : List Byte → kdf.aead.Key → Prop},
      RunsHmac k.hkdf →
      HpkeAead aead.algorithm holds →
      info.length ≤ 2 ^ 56 →
      high.hpke.PublicKey.encapsulate pk ⦃ r =>
        ∃ sh, r = .Ok (enc, sh) ∧ SharedSecretOf kem ss sh ⦄ →
      high.hpke.Sender.new ⟨k, aead⟩ pk info ⦃ r =>
        ∃ s, r = .Ok (enc, s) ∧ Ready ⟨k, aead⟩ kem ss (bv info.val) holds s.sealing s.exporter ⦄) ∧
    (∀ {kem : high.hpke.Kem} {ss : List Byte} {enc : high.hpke.EncapsulatedKey},
      RunsHmac k.hkdf →
      info.length ≤ 2 ^ 56 →
      high.hpke.PublicKey.encapsulate pk ⦃ r =>
        ∃ sh, r = .Ok (enc, sh) ∧ SharedSecretOf kem ss sh ⦄ →
      high.hpke.Exporter.sender k pk info ⦃ r =>
        ∃ ex, r = .Ok (enc, ex) ∧ ExportOnly k kem ss (bv info.val) ex ⦄) ∧
    (∀ (aead : high.hpke.Aead) (e : error.Error),
      high.hpke.PublicKey.encapsulate pk = ok (.Err e) →
      high.hpke.Sender.new ⟨k, aead⟩ pk info = ok (.Err e) ∧
      high.hpke.Exporter.sender k pk info = ok (.Err e)) ∧
    (∀ (aead : high.hpke.Aead),
      high.hpke.PublicKey.encapsulate pk ⦃ _ => False ⦄div →
      high.hpke.Sender.new ⟨k, aead⟩ pk info ⦃ _ => False ⦄div ∧
      high.hpke.Exporter.sender k pk info ⦃ _ => False ⦄div) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro aead kem ss enc holds hr ha hi hk
    obtain ⟨e, he⟩ := hr.1
    unfold high.hpke.Sender.new
    simp only [he, bind_ok]
    apply WP.spec_bind hk
    rintro _ ⟨sh, rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.Sender.schedule,
      Std.bind_assoc]
    apply WP.spec_bind (schedule_spec _ hr ⟨k, aead⟩ rfl kem ss sh hs info hi ha)
    rintro ⟨s, ex⟩ h
    apply WP.spec_bind (Pₘ := fun sender : high.hpke.Sender => sender = ⟨s, ex⟩)
    · exact (WP.spec_ok _).mpr rfl
    rintro _ rfl
    exact (WP.spec_ok _).mpr ⟨_, rfl, h⟩
  · intro kem ss enc hr hi hk
    obtain ⟨e, he⟩ := hr.1
    unfold high.hpke.Exporter.sender
    simp only [he, bind_ok]
    apply WP.spec_bind hk
    rintro _ ⟨sh, rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (exporter_schedule_spec _ hr k rfl kem ss sh hs info hi)
    exact fun ex h => (WP.spec_ok _).mpr ⟨ex, rfl, h⟩
  · intro aead e hk
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Sender.new, high.hpke.Exporter.sender, he, hk,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · intro aead hd
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Sender.new, high.hpke.Exporter.sender, he, divergent hd, WP.dspec_div]

theorem sender_new (hr : RunsHmac suite.kdf.hkdf)
    (ha : HpkeAead suite.aead.algorithm holds) (hi : info.length ≤ 2 ^ 56)
    (hk : high.hpke.PublicKey.encapsulate pk ⦃ r =>
      ∃ sh, r = .Ok (enc, sh) ∧ SharedSecretOf kem ss sh ⦄) :
    high.hpke.Sender.new suite pk info ⦃ r =>
      ∃ s, r = .Ok (enc, s) ∧ Ready suite kem ss (bv info.val) holds s.sealing s.exporter ⦄ :=
  (sender_result hr.1 suite.kdf pk info).1 suite.aead hr ha hi hk

/-- Both recipient paths propagate rejection and divergence before scheduling. -/
theorem recipient_result (he : ∃ e, low.entry.Entry.new_secret = ok e) (k : high.hpke.Kdf)
    (sk : high.hpke.PrivateKey) (enc : high.hpke.EncapsulatedKey) (info : Slice U8)
    (hkem : sk.public.kem.id = enc.kem.id) :
    (∀ (aead : high.hpke.Aead) {kem : high.hpke.Kem} {ss : List Byte}
        {holds : List Byte → kdf.aead.Key → Prop},
      RunsHmac k.hkdf →
      HpkeAead aead.algorithm holds →
      info.length ≤ 2 ^ 56 →
      high.hpke.PrivateKey.decapsulate sk enc.enc ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄ →
      high.hpke.Recipient.new ⟨k, aead⟩ sk enc info ⦃ r =>
        ∃ s, r = .Ok s ∧ Ready ⟨k, aead⟩ kem ss (bv info.val) holds s.sealing s.exporter ⦄) ∧
    (∀ {kem : high.hpke.Kem} {ss : List Byte},
      RunsHmac k.hkdf →
      info.length ≤ 2 ^ 56 →
      high.hpke.PrivateKey.decapsulate sk enc.enc ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄ →
      high.hpke.Exporter.recipient k sk enc info ⦃ r =>
        ∃ ex, r = .Ok ex ∧ ExportOnly k kem ss (bv info.val) ex ⦄) ∧
    (∀ (aead : high.hpke.Aead) (e : error.Error),
      high.hpke.PrivateKey.decapsulate sk enc.enc = ok (.Err e) →
      high.hpke.Recipient.new ⟨k, aead⟩ sk enc info = ok (.Err e) ∧
      high.hpke.Exporter.recipient k sk enc info = ok (.Err e)) ∧
    (∀ (aead : high.hpke.Aead),
      high.hpke.PrivateKey.decapsulate sk enc.enc ⦃ _ => False ⦄div →
      high.hpke.Recipient.new ⟨k, aead⟩ sk enc info ⦃ _ => False ⦄div ∧
      high.hpke.Exporter.recipient k sk enc info ⦃ _ => False ⦄div) := by
  have henc : high.hpke.EncapsulatedKey.Insts.CoreConvertAsRefSliceU8.as_ref enc = ok enc.enc := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro aead kem ss holds hr ha hi hk
    obtain ⟨e, he⟩ := hr.1
    unfold high.hpke.Recipient.new
    simp only [he, bind_ok]
    simp [high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get, hkem]
    simp [henc]
    apply WP.spec_bind hk
    rintro _ ⟨sh, rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (schedule_spec _ hr ⟨k, aead⟩ rfl kem ss sh hs info hi ha)
    rintro ⟨s, ex⟩ h
    exact (WP.spec_ok _).mpr ⟨_, rfl, h⟩
  · intro kem ss hr hi hk
    obtain ⟨e, he⟩ := hr.1
    unfold high.hpke.Exporter.recipient
    simp only [he, bind_ok]
    simp [high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get, hkem]
    simp [henc]
    apply WP.spec_bind hk
    rintro _ ⟨sh, rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (exporter_schedule_spec _ hr k rfl kem ss sh hs info hi)
    exact fun ex h => (WP.spec_ok _).mpr ⟨ex, rfl, h⟩
  · intro aead e hk
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Recipient.new, high.hpke.Exporter.recipient, he, hkem, henc, hk,
      high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · intro aead hd
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Recipient.new, high.hpke.Exporter.recipient, he, hkem, henc,
      high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get,
      divergent hd, WP.dspec_div]

/-- A typed encapsulation for another KEM is rejected before decapsulation. -/
theorem recipient_mismatch (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (suite : high.hpke.Suite) (sk : high.hpke.PrivateKey)
    (enc : high.hpke.EncapsulatedKey) (info : Slice U8)
    (hkem : sk.public.kem.id ≠ enc.kem.id) :
    high.hpke.Recipient.new suite sk enc info = ok (.Err .Unsupported) ∧
    high.hpke.Exporter.recipient suite.kdf sk enc info = ok (.Err .Unsupported) := by
  obtain ⟨e, he⟩ := he
  have hkem' : (↑sk.public.kem.id : Nat) ≠ ↑enc.kem.id := by
    intro h
    exact hkem (UScalar.eq_of_val_eq h)
  simp [high.hpke.Recipient.new, high.hpke.Exporter.recipient, he, hkem',
    high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
    high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get]

theorem recipient_new (hr : RunsHmac suite.kdf.hkdf)
    (ha : HpkeAead suite.aead.algorithm holds) (hi : info.length ≤ 2 ^ 56)
    (hkem : sk.public.kem.id = enc.kem.id)
    (hk : high.hpke.PrivateKey.decapsulate sk enc.enc ⦃ r =>
      ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄) :
    high.hpke.Recipient.new suite sk enc info ⦃ r =>
      ∃ s, r = .Ok s ∧ Ready suite kem ss (bv info.val) holds s.sealing s.exporter ⦄ :=
  (recipient_result hr.1 suite.kdf sk enc info hkem).1 suite.aead hr ha hi hk

/-- Export-only sender setup preserves the KEM output and derives only an exporter. -/
theorem export_sender (k : high.hpke.Kdf) (hr : RunsHmac k.hkdf) (hi : info.length ≤ 2 ^ 56)
    (hk : high.hpke.PublicKey.encapsulate pk ⦃ r =>
      ∃ sh, r = .Ok (enc, sh) ∧ SharedSecretOf kem ss sh ⦄) :
    high.hpke.Exporter.sender k pk info ⦃ r =>
      ∃ ex, r = .Ok (enc, ex) ∧ ExportOnly k kem ss (bv info.val) ex ⦄ :=
  (sender_result hr.1 k pk info).2.1 hr hi hk

/-- Export-only recipient setup binds the exporter to the decapsulated secret. -/
theorem export_recipient (k : high.hpke.Kdf) (hr : RunsHmac k.hkdf) (hi : info.length ≤ 2 ^ 56)
    (hkem : sk.public.kem.id = enc.kem.id)
    (hk : high.hpke.PrivateKey.decapsulate sk enc.enc ⦃ r =>
      ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄) :
    high.hpke.Exporter.recipient k sk enc info ⦃ r =>
      ∃ ex, r = .Ok ex ∧ ExportOnly k kem ss (bv info.val) ex ⦄ :=
  (recipient_result hr.1 k sk enc info hkem).2.1 hr hi hk

/-- Errors during encapsulation reach both sender entry points unchanged. -/
theorem sender_error (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (e : error.Error) (hk : high.hpke.PublicKey.encapsulate pk = ok (.Err e)) :
    high.hpke.Sender.new suite pk info = ok (.Err e) ∧
    high.hpke.Exporter.sender suite.kdf pk info = ok (.Err e) :=
  (sender_result he suite.kdf pk info).2.2.1 suite.aead e hk

/-- Rejected wire inputs never reach either recipient key schedule. -/
theorem recipient_error (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (e : error.Error) (hkem : sk.public.kem.id = enc.kem.id)
    (hk : high.hpke.PrivateKey.decapsulate sk enc.enc = ok (.Err e)) :
    high.hpke.Recipient.new suite sk enc info = ok (.Err e) ∧
    high.hpke.Exporter.recipient suite.kdf sk enc info = ok (.Err e) :=
  (recipient_result he suite.kdf sk enc info hkem).2.2.1 suite.aead e hk

/-! ## Agreement public keys -/

theorem from_encoding (a : high.agreement.Algorithm) (b : Slice U8) (hb : b.length ≤ 133) :
    high.agreement.PublicKey.from_encoding a b ⦃ pk =>
      pk.algorithm = a ∧ high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = b ⦄ ⦄ := by
  unfold high.agreement.PublicKey.from_encoding low.generic.zeroise.ZeroableRef.new
  simp only [bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 133#usize 0#u8)
    { «end» := b.len } (by scalar_tac))
  rintro ⟨s, back⟩ ⟨_, hs, hback⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s b
    (by simp [Slice.length] at hs ⊢; omega))
  rintro _ rfl
  refine (WP.spec_ok _).mpr ⟨rfl, ?_⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout, _⟩
  apply Slice.ext
  rw [hout, Array.val_to_slice, hback, List.slice]
  rw [setSlice!_eq _ _ _ (by simpa [Slice.length] using hb)]
  simp

theorem public_key_clone (pk : high.agreement.PublicKey) :
    high.agreement.PublicKey.Insts.CoreCloneClone.clone pk = ok pk := by
  have h : core.array.CloneArray.clone core.clone.CloneU8 pk.bytes = ok pk.bytes :=
    mid.mlkem.array_clone _ core.marker.CopyU8 core.fmt.DebugU8 (fun _ => rfl) _
  simp [high.agreement.PublicKey.Insts.CoreCloneClone.clone,
    low.generic.zeroise.ZeroableRef.Insts.CoreCloneClone.clone, h, lift]

theorem x25519_parse (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new high.agreement.X25519 b ⦃ r =>
      if b.length = 32 then ∃ pk, r = .Ok pk ∧ pk.algorithm = high.agreement.X25519 ∧
        high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = b ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.X25519
  simp only [high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.parse_public]
  apply WP.spec_bind (try_from_slice_spec h b)
  intro r hr
  split at hr
  · obtain ⟨_, rfl, _⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_eq_left (show b.length = 32 by assumption)]
    apply WP.spec_bind (from_encoding _ b (by omega))
    exact fun pk hp => (WP.spec_ok _).mpr ⟨pk, rfl, hp⟩
  · subst r
    simp [*, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The normalized encoding is what the agreement operation will read. -/
def Normalized (a : high.agreement.Algorithm) (n : Nat)
    (coords : List U8 → nist.Point) (q : nist.Point) (pk : high.agreement.PublicKey) : Prop :=
  pk.algorithm = a ∧ ∃ u, high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = u ⦄ ∧
    u.length = n ∧ u.val.head? = some 4#u8 ∧ coords u.val = q

/-- A curve's `parse_public` once the point is uncompressed. -/
def parsePoint {P : Type} (a : high.agreement.Algorithm)
    (parse : Slice U8 → Result (core.result.Result P error.Error)) (point : Slice U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) := do
  let result ← parse point
  match result with
  | .Err e => ok (.Err e)
  | .Ok _ =>
    let pk ← high.agreement.PublicKey.from_encoding a point
    ok (.Ok pk)

/-- `?` on each side of a bind over the same result, by cases of the result. -/
macro "try_by_cases" : tactic => `(tactic| (
  congr 1; funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]))

/-- An arm that writes the uncompressed point first. -/
macro "rewritten_arm" : tactic => `(tactic| (
  simp only [uncurry_apply_pair]
  congr 1; funext ⟨r, _⟩
  cases r
  · simp [core.result.Result.Insts.CoreOpsTry.branch, parsePoint]
    try_by_cases
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]))

/-- `parse_public`, whose arms repeat the curve's check, reads the point by its
first byte as `sec1::uncompressed` does. -/
macro "parse_public_by_prefix" : tactic => `(tactic| (
  split
  · rw [ite_eq_left (by decide)]
    simp only [bind_ok, uncurry_apply_pair, parsePoint]
    try_by_cases
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rewritten_arm
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rewritten_arm
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    rewritten_arm
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    rewritten_arm
  · rename_i h4 h2 h3 h6 h7
    have ne : ∀ {t u v : U8}, t ≠ u → u = v → t ≠ v := fun h e => e ▸ h
    simp [ne h4 (UScalar.eq_of_val_eq rfl : _ = 4#u8), ne h2 (UScalar.eq_of_val_eq rfl : _ = 2#u8),
      ne h3 (UScalar.eq_of_val_eq rfl : _ = 3#u8), ne h6 (UScalar.eq_of_val_eq rfl : _ = 6#u8),
      ne h7 (UScalar.eq_of_val_eq rfl : _ = 7#u8), core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]))

theorem P256.parse_public_eq (a : high.agreement.Algorithm) (bytes : Slice U8) :
    high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.parse_public a bytes = (do
      let (u, _) ← high.sec1.uncompressed bytes mid.p256.PublicKey.decompress (Array.repeat 65#usize 0#u8).to_slice
      match u with
      | .Err e => ok (.Err e)
      | .Ok point => parsePoint a mid.p256.PublicKey.from_x962_uncompressed point) := by
  unfold high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.parse_public high.sec1.uncompressed
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp [core.slice.Slice.first, hb, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only [core.slice.Slice.first, hb, bind_ok, lift, Array.to_slice_mut]
    show (match t with
      | 4#uscalar => _ | 2#uscalar => _ | 3#uscalar => _ | 6#uscalar => _ | 7#uscalar => _ | _ => _) = _
    parse_public_by_prefix

theorem P384.parse_public_eq (a : high.agreement.Algorithm) (bytes : Slice U8) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.parse_public a bytes = (do
      let (u, _) ← high.sec1.uncompressed bytes mid.p384.PublicKey.decompress (Array.repeat 97#usize 0#u8).to_slice
      match u with
      | .Err e => ok (.Err e)
      | .Ok point => parsePoint a mid.p384.PublicKey.from_x962_uncompressed point) := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.parse_public high.sec1.uncompressed
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp [core.slice.Slice.first, hb, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only [core.slice.Slice.first, hb, bind_ok, lift, Array.to_slice_mut]
    show (match t with
      | 4#uscalar => _ | 2#uscalar => _ | 3#uscalar => _ | 6#uscalar => _ | 7#uscalar => _ | _ => _) = _
    parse_public_by_prefix

theorem P521.parse_public_eq (a : high.agreement.Algorithm) (bytes : Slice U8) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.parse_public a bytes = (do
      let (u, _) ← high.sec1.uncompressed bytes mid.p521.PublicKey.decompress (Array.repeat 133#usize 0#u8).to_slice
      match u with
      | .Err e => ok (.Err e)
      | .Ok point => parsePoint a mid.p521.PublicKey.from_x962_uncompressed point) := by
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.parse_public high.sec1.uncompressed
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp [core.slice.Slice.first, hb, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only [core.slice.Slice.first, hb, bind_ok, lift, Array.to_slice_mut]
    show (match t with
      | 4#uscalar => _ | 2#uscalar => _ | 3#uscalar => _ | 6#uscalar => _ | 7#uscalar => _ | _ => _) = _
    parse_public_by_prefix

theorem p256_parse (h : Runs) (held : Held) (b : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P256 b ⦃ r =>
      P256.sec1Outcome b.val (Normalized high.agreement.ECDH_P256 65 (fun u => some (x962Coords u))) r ⦄ := by
  rw [show high.agreement.PublicKey.new high.agreement.ECDH_P256 b =
      high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.parse_public high.agreement.ECDH_P256 b by
    unfold high.agreement.PublicKey.new high.agreement.ECDH_P256; rfl, P256.parse_public_eq]
  refine P256.parse_sec1 h held 65#usize (by decide)
    (good := Normalized high.agreement.ECDH_P256 65 (fun u => some (x962Coords u)))
    (parsePoint high.agreement.ECDH_P256 mid.p256.PublicKey.from_x962_uncompressed) ?_ b
  intro u
  unfold parsePoint
  apply WP.spec_bind (P256.public_from_x962_spec h u)
  intro r hr
  unfold P256.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨_, rfl, _⟩ := hr
        apply WP.spec_bind (from_encoding _ u (by simp only [Slice.length]; omega))
        rintro pk ⟨ha, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ha, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

theorem p384_parse (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P384 b ⦃ r =>
      P384.sec1Outcome b.val (Normalized high.agreement.ECDH_P384 97 (fun u => some (p384Coords u))) r ⦄ := by
  rw [show high.agreement.PublicKey.new high.agreement.ECDH_P384 b =
      high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.parse_public high.agreement.ECDH_P384 b by
    unfold high.agreement.PublicKey.new high.agreement.ECDH_P384; rfl, P384.parse_public_eq]
  refine P384.parse_sec1 h 97#usize (by decide)
    (good := Normalized high.agreement.ECDH_P384 97 (fun u => some (p384Coords u)))
    (parsePoint high.agreement.ECDH_P384 mid.p384.PublicKey.from_x962_uncompressed) ?_ b
  intro u
  unfold parsePoint
  apply WP.spec_bind (P384.public_from_x962_spec h u)
  intro r hr
  unfold P384.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨_, rfl, _⟩ := hr
        apply WP.spec_bind (from_encoding _ u (by simp only [Slice.length]; omega))
        rintro pk ⟨ha, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ha, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

theorem p521_parse (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P521 b ⦃ r =>
      P521.sec1Outcome b.val (Normalized high.agreement.ECDH_P521 133 (fun u => some (p521Coords u))) r ⦄ := by
  rw [show high.agreement.PublicKey.new high.agreement.ECDH_P521 b =
      high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.parse_public high.agreement.ECDH_P521 b by
    unfold high.agreement.PublicKey.new high.agreement.ECDH_P521; rfl, P521.parse_public_eq]
  refine P521.parse_sec1 h 133#usize (by decide)
    (good := Normalized high.agreement.ECDH_P521 133 (fun u => some (p521Coords u)))
    (parsePoint high.agreement.ECDH_P521 mid.p521.PublicKey.from_x962_uncompressed) ?_ b
  intro u
  unfold parsePoint
  apply WP.spec_bind (P521.public_from_x962_spec h u)
  intro r hr
  unfold P521.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨_, rfl, _⟩ := hr
        apply WP.spec_bind (from_encoding _ u (by simp only [Slice.length]; omega))
        rintro pk ⟨ha, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ha, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

/-! ## DHKEM -/

/-- The recipient key loader requires the canonical length, even when the
agreement parser alone would accept the point. -/
theorem recipient_length (d : high.hpke.DhKem) (b : Slice U8) (hn : b.len ≠ d.public_len) :
    high.hpke.DhKem.parse d b = ok (.Err (.KeyRejected .WrongLength)) := by
  simp [high.hpke.DhKem.parse, hn, core.convert.IntoFrom.into,
    error.Error.Insts.CoreConvertFromKeyFormatError.from]

theorem recipient_hybrid (d : high.hpke.DhKem) (b : Slice U8) (hn : b.len = d.public_len)
    (hm : d.candidate_mask.isSome) (ht : b.val.head? = some 6#u8 ∨ b.val.head? = some 7#u8) :
    high.hpke.DhKem.parse d b = ok (.Err (.KeyRejected .PointEncoding)) := by
  rcases ht with ht | ht <;>
    simp [high.hpke.DhKem.parse, hn, core.option.Option.is_some, hm, core.slice.Slice.first,
      ht, core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from] <;> rfl

/-- Pairing a DH private key preserves its cached public key, the algorithm
descriptor and the public encoding returned by the agreement layer. -/
theorem dh_pair (d : high.hpke.DhKem) (k : high.agreement.PrivateKey) (kem : high.hpke.Kem) :
    (do
      let pair ← high.hpke.DhKem.pair d k
      high.hpke.PrivateKey.new kem pair) ⦃ sk =>
        sk.key = .Dh k d ∧ sk.public = ⟨kem, .Dh k.public d⟩ ∧
        high.hpke.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref sk.public =
          high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦄ := by
  simp [high.hpke.DhKem.pair, high.agreement.PrivateKey.public_key,
    public_key_clone, low.generic.zeroise.ZeroableRef.new,
    high.hpke.PrivateKey.new, high.hpke.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref]

/-- A canonical recipient key is accepted exactly when agreement accepts it. -/
theorem recipient_parse (d : high.hpke.DhKem) (b : Slice U8) (hn : b.len = d.public_len)
    (canonical : d.candidate_mask.isSome → b.val.head? = some 4#u8)
    (p : core.result.Result high.agreement.PublicKey error.Error → Prop)
    (hp : high.agreement.PublicKey.new d.agreement b ⦃ r => p r ⦄) :
    high.hpke.DhKem.parse d b ⦃ r => ∃ x, p x ∧
      r = match x with
        | .Ok pk => .Ok (.Dh pk d)
        | .Err e => .Err e ⦄ := by
  have go : (do
      let r ← high.agreement.PublicKey.new d.agreement b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let zr ← low.generic.zeroise.ZeroableRef.new d
        ok (core.result.Result.Ok (high.hpke.Encap.Dh val zr))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          high.hpke.Encap (core.convert.FromSame error.Error) residual) ⦃ r => ∃ x, p x ∧
      r = match x with
        | .Ok pk => .Ok (.Dh pk d)
        | .Err e => .Err e ⦄ := by
    apply WP.spec_bind hp
    intro x hx
    cases x <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      low.generic.zeroise.ZeroableRef.new, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok] <;> exact ⟨_, hx, rfl⟩
  by_cases hm : d.candidate_mask.isSome
  · simp only [high.hpke.DhKem.parse, hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      core.option.Option.is_some, hm, core.slice.Slice.first, canonical hm, bind_ok]
    exact go
  · simp [high.hpke.DhKem.parse, hn, core.option.Option.is_some, hm]
    exact go

/-- Decapsulation runs agreement on the normalized encoding. The transcript
uses the original bytes, including the prefix and original coordinate count. -/
theorem dh_decap_result (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (k : high.agreement.PrivateKey) (pub : high.hpke.PublicKey) (hw : wire.length ≤ 2 ^ 56) :
    (∀ (peer : high.agreement.PublicKey) (normalized raw own : Slice U8)
        (secret : high.agreement.SharedSecret),
      high.agreement.PublicKey.new d.agreement wire ⦃ r => r = .Ok peer ⦄ →
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b => b = normalized ⦄ →
      high.agreement.PrivateKey.agree k normalized ⦃ r => r = .Ok secret ⦄ →
      high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref secret ⦃ b => b = raw ⦄ →
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦃ b => b = own ⦄ →
      raw.length ≤ 2 ^ 56 →
      own.length ≤ 2 ^ 56 →
      high.hpke.PrivateKey.decapsulate ⟨.Dh k d, pub⟩ wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf pub.kem
          (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) pub.kem.id.val (bv raw.val)
            (bv wire.val ++ bv own.val)) sh ⦄) ∧
    (∀ e, high.agreement.PublicKey.new d.agreement wire = ok (.Err e) →
      high.hpke.PrivateKey.decapsulate ⟨.Dh k d, pub⟩ wire = ok (.Err e)) := by
  constructor
  · intro peer normalized raw own secret hp hn ha hs ho hraw hown
    simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, bind_ok]
    apply WP.spec_bind hp
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind hn
    rintro _ rfl
    apply WP.spec_bind ha
    rintro _ rfl
    simp only [bind_ok, high.agreement.PrivateKey.public_key]
    apply WP.spec_bind hs
    rintro _ rfl
    apply WP.spec_bind ho
    rintro _ rfl
    apply WP.spec_bind (shared_secret_dh_spec _ hr _ _ _ _ hraw hw hown)
    exact fun sh h => (WP.spec_ok _).mpr ⟨sh, rfl, h⟩
  · intro e hp
    simp [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, hp, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem dh_decap (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (k : high.agreement.PrivateKey) (pub : high.hpke.PublicKey)
    (peer : high.agreement.PublicKey) (normalized raw own : Slice U8)
    (secret : high.agreement.SharedSecret)
    (hp : high.agreement.PublicKey.new d.agreement wire ⦃ r => r = .Ok peer ⦄)
    (hn : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b => b = normalized ⦄)
    (ha : high.agreement.PrivateKey.agree k normalized ⦃ r => r = .Ok secret ⦄)
    (hs : high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref secret ⦃ b => b = raw ⦄)
    (ho : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦃ b => b = own ⦄)
    (hraw : raw.length ≤ 2 ^ 56) (hw : wire.length ≤ 2 ^ 56) (hown : own.length ≤ 2 ^ 56) :
    high.hpke.PrivateKey.decapsulate ⟨.Dh k d, pub⟩ wire ⦃ r =>
      ∃ sh, r = .Ok sh ∧ SharedSecretOf pub.kem
        (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) pub.kem.id.val (bv raw.val)
          (bv wire.val ++ bv own.val)) sh ⦄ :=
  (dh_decap_result (wire := wire) d hr k pub hw).1 peer normalized raw own secret hp hn ha hs ho hraw hown

theorem dh_encap_result (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (peer : high.agreement.PublicKey) (remote : Slice U8)
    (hp : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b => b = remote ⦄)
    (hrm : remote.length ≤ 2 ^ 56) :
    (∀ (k : high.agreement.PrivateKey) (own raw : Slice U8) (secret : high.agreement.SharedSecret),
      high.agreement.PrivateKey.generate d.agreement ⦃ r => r = .Ok k ⦄ →
      high.agreement.PrivateKey.agree k remote ⦃ r => r = .Ok secret ⦄ →
      high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref secret ⦃ b => b = raw ⦄ →
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦃ b => b = own ⦄ →
      raw.length ≤ 2 ^ 56 →
      own.length ≤ 2 ^ 56 →
      high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer d⟩ ⦃ r =>
        ∃ sh, r = .Ok (⟨kem, own⟩, sh) ∧ SharedSecretOf kem
          (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) kem.id.val (bv raw.val)
            (bv own.val ++ bv remote.val)) sh ⦄) ∧
    (∀ e, high.agreement.PrivateKey.generate d.agreement = ok (.Err e) →
      high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer d⟩ = ok (.Err e)) := by
  constructor
  · intro k own raw secret hg ha hs ho hraw hown
    simp only [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, bind_ok]
    apply WP.spec_bind hg
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.PublicKey.encapsulate_dh,
      high.hpke.PublicKey.impl.kem, low.generic.zeroise.ZeroableRef.get,
      high.hpke.EncapsulatedKey.new, low.generic.zeroise.ZeroableRef.new]
    apply WP.spec_bind hp
    rintro _ rfl
    apply WP.spec_bind ha
    rintro _ rfl
    simp only [bind_ok, high.agreement.PrivateKey.public_key]
    apply WP.spec_bind hs
    rintro _ rfl
    apply WP.spec_bind ho
    rintro _ rfl
    apply WP.spec_bind (shared_secret_dh_spec _ hr _ _ _ _ hraw hown hrm)
    intro sh h
    simp only [high.hpke.Enc.new, core.convert.IntoFrom.into,
      BoxSlice.Insts.CoreConvertFromShared0Slice.from,
      bind_ok, WP.spec_ok]
    exact ⟨sh, rfl, h⟩
  · intro e hg
    simp [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, hg, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem dh_encap (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (k : high.agreement.PrivateKey) (peer : high.agreement.PublicKey)
    (own raw remote : Slice U8) (secret : high.agreement.SharedSecret)
    (hg : high.agreement.PrivateKey.generate d.agreement ⦃ r => r = .Ok k ⦄)
    (hp : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b => b = remote ⦄)
    (ha : high.agreement.PrivateKey.agree k remote ⦃ r => r = .Ok secret ⦄)
    (hs : high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref secret ⦃ b => b = raw ⦄)
    (ho : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref k.public ⦃ b => b = own ⦄)
    (hraw : raw.length ≤ 2 ^ 56) (hown : own.length ≤ 2 ^ 56) (hrm : remote.length ≤ 2 ^ 56) :
    high.hpke.PublicKey.encapsulate ⟨kem, .Dh peer d⟩ ⦃ r =>
      ∃ sh, r = .Ok (⟨kem, own⟩, sh) ∧ SharedSecretOf kem
        (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) kem.id.val (bv raw.val)
          (bv own.val ++ bv remote.val)) sh ⦄ :=
  (dh_encap_result (kem := kem) d hr peer remote hp hrm).1 k own raw secret hg ha hs ho hraw hown

-- COPY-BEGIN assembly
/-! ## Post-quantum KEMs -/

/-- A key as `Encap` boxes it, with its KEM. -/
inductive PublicHandle : {S Dk Ek Ct Ss Seed : Type} → (A : high.kem.Algorithm S Dk Ek Ct Ss Seed) →
    high.kem.EncapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Encap → Prop where
  | ml512 k : PublicHandle (MlKemApi.inst .ML_KEM_512) k (.MlKem512 (some k))
  | ml768 k : PublicHandle (MlKemApi.inst .ML_KEM_768) k (.MlKem768 (some k))
  | ml1024 k : PublicHandle (MlKemApi.inst .ML_KEM_1024) k (.MlKem1024 (some k))
  | xwing k : PublicHandle XWing.inst k (.XWing (some k))

/-- A key as `Decap` boxes it, with its KEM. -/
inductive PrivateHandle : {S Dk Ek Ct Ss Seed : Type} → (A : high.kem.Algorithm S Dk Ek Ct Ss Seed) →
    high.kem.DecapsulationKey S Dk Ek Ct Ss Seed → high.hpke.Decap → Prop where
  | ml512 k : PrivateHandle (MlKemApi.inst .ML_KEM_512) k (.MlKem512 (some k))
  | ml768 k : PrivateHandle (MlKemApi.inst .ML_KEM_768) k (.MlKem768 (some k))
  | ml1024 k : PrivateHandle (MlKemApi.inst .ML_KEM_1024) k (.MlKem1024 (some k))
  | xwing k : PrivateHandle XWing.inst k (.XWing (some k))

variable {S Dk Ek Ct Ss Seed : Type} {A : high.kem.Algorithm S Dk Ek Ct Ss Seed}
  {ek : high.kem.EncapsulationKey S Dk Ek Ct Ss Seed} {dk : high.kem.DecapsulationKey S Dk Ek Ct Ss Seed}
  {sender : high.hpke.Encap} {recipient : high.hpke.Decap}

/-- Opening the box a handle wraps gives its key. The generated and named types
of a key agree only by unfolding, which `simp` does not do. -/
private theorem unboxed {T U : Type} (k : T) (f : T → Result U) :
    (do let x ← low.generic.zeroable_box.ZeroableBox.get (some k); f x) = f k := by
  simp [low.generic.zeroable_box.ZeroableBox.get,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref]

/-- `?` on a result whose error is already an `Error`, then `Ok`, is the result. -/
private theorem rewrapped {T : Type} (m : Result T) (f : T → Result T)
    (hf : ∀ r, f r = ok r) : (do let r ← m; f r) = m := by
  simp [hf]

theorem pq_public (h : PublicHandle A ek sender) :
    high.hpke.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref ⟨kem, sender⟩ =
      high.kem.EncapsulationKey.Insts.CoreConvertAsRefSliceU8.as_ref A ek := by
  unfold high.hpke.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  cases h <;> exact unboxed _ _

/-- A post-quantum key's encapsulation is its KEM's. -/
theorem pq_encap_dispatch (h : PublicHandle A ek sender) :
    high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ = high.hpke.encapsulate A kem ek := by
  simp only [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
    low.generic.zeroise.ZeroableRef.get, bind_ok]
  cases h <;> refine (unboxed _ _).trans ?_ <;> rfl

/-- A post-quantum key's decapsulation is its KEM's. -/
theorem pq_decap_dispatch (h : PrivateHandle A dk recipient) (pub : high.hpke.PublicKey) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire = high.hpke.decapsulate A pub.kem dk wire := by
  simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
    low.generic.zeroise.ZeroableRef.get, bind_ok]
  cases h <;> exact unboxed _ _

theorem pq_ciphertext (kem : high.hpke.Kem) (b : Slice U8) :
    high.hpke.Enc.new b = ok b ∧
    high.hpke.EncapsulatedKey.Insts.CoreConvertAsRefSliceU8.as_ref ⟨kem, b⟩ = ok b :=
  by
    simp [high.hpke.Enc.new, core.convert.IntoFrom.into, BoxSlice.Insts.CoreConvertFromShared0Slice.from,
      high.hpke.EncapsulatedKey.Insts.CoreConvertAsRefSliceU8.as_ref]

theorem pq_encap_result (h : PublicHandle A ek sender) :
    (∀ (ct raw : Slice U8),
      raw.length ≤ 64 →
      high.kem.EncapsulationKey.encapsulate A ek ⦃ r =>
        ∃ c s, r = .Ok (c, s) ∧ high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref A c ⦃ b => b = ct ⦄ ∧
          high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A s ⦃ b => b = raw ⦄ ⦄ →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r =>
        ∃ sh, r = .Ok (⟨kem, ct⟩, sh) ∧ SharedSecretOf kem (bv raw.val) sh ⦄) ∧
    (high.kem.EncapsulationKey.encapsulate A ek ⦃ _ => False ⦄div →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ _ => False ⦄div) ∧
    (∀ e, high.kem.EncapsulationKey.encapsulate A ek ⦃ r => r = .Err e ⦄ →
      high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r => r = .Err e ⦄) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ct raw hr hk
    have hp : high.hpke.encapsulate A kem ek ⦃ r =>
        ∃ sh, r = .Ok (⟨kem, ct⟩, sh) ∧ SharedSecretOf kem (bv raw.val) sh ⦄ := by
      unfold high.hpke.encapsulate
      apply WP.spec_bind hk
      rintro _ ⟨c, s, rfl, hc, hs⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      apply WP.spec_bind hc
      rintro _ rfl
      simp only [(pq_ciphertext kem _).1, bind_ok]
      simp only [high.hpke.EncapsulatedKey.new, low.generic.zeroise.ZeroableRef.new, bind_ok]
      apply WP.spec_bind hs
      rintro _ rfl
      apply WP.spec_bind (shared_secret_kem_spec kem _ hr)
      exact fun sh hsh => (WP.spec_ok _).mpr ⟨sh, rfl, hsh⟩
    rwa [pq_encap_dispatch h]
  · intro hd
    have hp : high.hpke.encapsulate A kem ek ⦃ _ => False ⦄div := WP.dspec_bind hd (fun _ hf => hf.elim)
    rwa [pq_encap_dispatch h]
  · intro e he
    have hp : high.hpke.encapsulate A kem ek ⦃ r => r = .Err e ⦄ := by
      unfold high.hpke.encapsulate
      apply WP.spec_bind he
      rintro _ rfl
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rwa [pq_encap_dispatch h]

theorem pq_encap (h : PublicHandle A ek sender) (ct raw : Slice U8) (hr : raw.length ≤ 64)
    (hk : high.kem.EncapsulationKey.encapsulate A ek ⦃ r =>
      ∃ c s, r = .Ok (c, s) ∧ high.kem.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref A c ⦃ b => b = ct ⦄ ∧
        high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A s ⦃ b => b = raw ⦄ ⦄) :
    high.hpke.PublicKey.encapsulate ⟨kem, sender⟩ ⦃ r =>
      ∃ sh, r = .Ok (⟨kem, ct⟩, sh) ∧ SharedSecretOf kem (bv raw.val) sh ⦄ :=
  (pq_encap_result (kem := kem) h).1 ct raw hr hk

theorem pq_decap_result (h : PrivateHandle A dk recipient) (pub : high.hpke.PublicKey) :
    (∀ (raw : Slice U8),
      raw.length ≤ 64 →
      high.kem.Ciphertext.new A wire ⦃ r =>
        ∃ c, r = .Ok c ∧ high.kem.DecapsulationKey.decapsulate A dk c ⦃ s =>
          high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A s ⦃ b => b = raw ⦄ ⦄ ⦄ →
      high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf pub.kem (bv raw.val) sh ⦄) ∧
    (high.kem.Ciphertext.new A wire ⦃ r => r = .Err .WrongLength ⦄ →
      high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
        r = .Err (.KeyRejected .WrongLength) ⦄) := by
  constructor
  · intro raw hr hk
    rw [pq_decap_dispatch h]
    unfold high.hpke.decapsulate
    apply WP.spec_bind hk
    rintro _ ⟨c, rfl, hc⟩
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind hc
    intro s hs
    apply WP.spec_bind hs
    rintro _ rfl
    apply WP.spec_bind (shared_secret_kem_spec pub.kem _ hr)
    exact fun sh hsh => (WP.spec_ok _).mpr ⟨sh, rfl, hsh⟩
  · intro hk
    rw [pq_decap_dispatch h]
    unfold high.hpke.decapsulate
    apply WP.spec_bind hk
    rintro _ rfl
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      high.hpke.decapsulate.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      error.Error.Insts.CoreConvertFromKeyFormatError.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem pq_decap (h : PrivateHandle A dk recipient) (pub : high.hpke.PublicKey)
    (raw : Slice U8) (hr : raw.length ≤ 64)
    (hk : high.kem.Ciphertext.new A wire ⦃ r =>
      ∃ c, r = .Ok c ∧ high.kem.DecapsulationKey.decapsulate A dk c ⦃ s =>
        high.kem.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref A s ⦃ b => b = raw ⦄ ⦄ ⦄) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
      ∃ sh, r = .Ok sh ∧ SharedSecretOf pub.kem (bv raw.val) sh ⦄ :=
  (pq_decap_result (wire := wire) h pub).1 raw hr hk

theorem pq_bad_length (h : PrivateHandle A dk recipient) (pub : high.hpke.PublicKey)
    (hk : high.kem.Ciphertext.new A wire ⦃ r => r = .Err .WrongLength ⦄) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
      r = .Err (.KeyRejected .WrongLength) ⦄ :=
  (pq_decap_result (wire := wire) h pub).2 hk

/-! ## Private key serialization -/

def Encodes (p : List U8 → Prop) (b : high.hpke.PrivateKeyBytes) : Prop :=
  high.hpke.PrivateKeyBytes.Insts.CoreConvertAsRefSliceU8.as_ref b ⦃ out => p out.val ⦄

theorem private_bytes (b : Slice U8) (hb : b.length ≤ 66) :
    high.signature.Buffer.from_slice 66#usize b ⦃ out => Encodes (· = b.val) out ⦄ := by
  exact buffer_from_slice_spec b hb

theorem pq_seed (he : ∃ e, low.entry.Entry.new_secret = ok e) (h : PrivateHandle A dk recipient)
    (pub : high.hpke.PublicKey) (b : Slice U8) (hb : b.length ≤ 66)
    (hk : high.kem.DecapsulationKey.to_seed A dk ⦃ r =>
      ∃ seed, r = some seed ∧ high.kem.Seed.Insts.CoreConvertAsRefSliceU8.as_ref A seed ⦃ out => out = b ⦄ ⦄) :
    high.hpke.PrivateKey.to_bytes ⟨recipient, pub⟩ ⦃ out => Encodes (· = b.val) out ⦄ := by
  obtain ⟨_, he⟩ := he
  simp only [high.hpke.PrivateKey.to_bytes, he, bind_ok]
  suffices high.hpke.serialize A dk ⦃ out => Encodes (· = b.val) out ⦄ by
    cases h <;> (refine (congrArg (WP.spec · _) (unboxed _ _)).mpr ?_; exact this)
  unfold high.hpke.serialize
  apply WP.spec_bind hk
  rintro _ ⟨seed, rfl, hs⟩
  simp only [core.option.Option.expect, Result.ofOption, bind_ok]
  apply WP.spec_bind hs
  rintro _ rfl
  simpa [high.hpke.PrivateKeyBytes.new] using private_bytes _ hb

/-- ML-KEM HPKE serializes the 64-byte seed retained by `from_seed` and
`generate`, never the expanded decapsulation key. -/
theorem mlkem_seed (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ()) (ps : Spec.MLKEM.ParameterSet)
    (key : MlKemApi.DecapsulationKey ps)
    (hh : PrivateHandle (MlKemApi.inst ps) key recipient) (pub : high.hpke.PublicKey)
    (kept : key.seed.held ≠ 0#u64) :
    high.hpke.PrivateKey.to_bytes ⟨recipient, pub⟩ ⦃ out => Encodes (· = key.seed.bytes.val) out ⦄ := by
  rw [← Array.val_to_slice key.seed.bytes]
  apply pq_seed h.1 hh pub key.seed.bytes.to_slice (by simp)
  apply WP.spec_mono (MlKemApi.to_seed_spec h held ps key)
  intro opt ho
  rw [ite_eq_right kept] at ho
  exact ⟨key.seed.bytes, ho, (WP.spec_ok _).mpr rfl⟩

/-- X-Wing retains the 32-byte input to its expansion. -/
theorem xwing_seed (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ())
    (key : XWing.DecapsulationKey)
    (pub : high.hpke.PublicKey) (kept : key.seed.held ≠ 0#u64) :
    high.hpke.PrivateKey.to_bytes ⟨.XWing (some key), pub⟩ ⦃ out => Encodes (· = key.seed.bytes.val) out ⦄ := by
  rw [← Array.val_to_slice key.seed.bytes]
  apply pq_seed h.1 (.xwing key) pub key.seed.bytes.to_slice (by simp)
  unfold high.kem.DecapsulationKey.to_seed
  rw [ite_eq_right kept]
  have copied : core.array.CloneArray.clone core.clone.CloneU8 key.seed.bytes = ok key.seed.bytes :=
    mid.mlkem.array_clone _ core.marker.CopyU8 core.fmt.DebugU8 (fun _ => rfl) _
  step with new_secret_spec h
  simp only [held, copied, bind_ok]
  exact (WP.spec_ok _).mpr ⟨key.seed.bytes, rfl, (WP.spec_ok _).mpr rfl⟩

/-- The concrete ciphertext parsers, including the exact wire lengths, feed
the same HPKE error path. -/
theorem mlkem_bad_length (ps : Spec.MLKEM.ParameterSet)
    (key : MlKemApi.DecapsulationKey ps)
    (hh : PrivateHandle (MlKemApi.inst ps) key recipient) (pub : high.hpke.PublicKey)
    (hn : wire.length ≠ 32 * (Spec.MLKEM.dᵤ ps * Spec.MLKEM.k ps + Spec.MLKEM.dᵥ ps)) :
    high.hpke.PrivateKey.decapsulate ⟨recipient, pub⟩ wire ⦃ r =>
      r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply pq_bad_length hh
  simpa only [ite_eq_right hn] using MlKemApi.ciphertext_new_spec ps wire

theorem xwing_bad_length (key : XWing.DecapsulationKey)
    (pub : high.hpke.PublicKey) (hn : wire.length ≠ 1120) :
    high.hpke.PrivateKey.decapsulate ⟨.XWing (some key), pub⟩ wire ⦃ r =>
      r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply pq_bad_length (.xwing key)
  simpa only [ite_eq_right hn] using XWing.ciphertext_new wire

/-- The serialized scalar is little-endian on X25519 and big-endian on NIST curves. -/
def ScalarOf (k : high.agreement.Private) (b : List U8) : Prop :=
  match k with
  | .X25519 x => b.length = 32 ∧ leNat b = wordsNat x.val
  | .P256 x => b.length = 32 ∧ beNat b = wordsNat x.scalar.val
  | .P384 x => b.length = 48 ∧ beNat b = wordsNat x.scalar.val
  | .P521 x => b.length = 66 ∧ beNat b = P521.scNat x.scalar

def HpkeScalar (k : high.agreement.Private) : Prop :=
  match k with
  | .P521 x => P521.scNat x.scalar < n521
  | _ => True

private theorem copy_scalar {n : Usize} (hn : n.val ≤ 66)
    (src : Result (Std.Array U8 n)) (p : List U8 → Prop) (h : src ⦃ a => p a.val ⦄) :
    (do
      let (o, back) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.repeat 66#usize 0#u8).to_slice ⟨n⟩
      match o with
      | none => ok (core.result.Result.Err error.Error.WrongLength, back none)
      | some s =>
        let a ← src
        let b ← lift a.to_slice
        let v ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s b
        ok (core.result.Result.Ok v, back (some v))) ⦃ r =>
          ∃ b, r.1 = .Ok b ∧ b.length ≤ 66 ∧ r.2.length = 66 ∧
            r.2.val.take b.length = b.val ∧ p b.val ⦄ := by
  have bound : n.val ≤ (Array.repeat 66#usize 0#u8).to_slice.length := by simpa using hn
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,
    bound, ↓reduceIte, bind_ok, lift]
  apply WP.spec_bind h
  intro a ha
  step as ⟨s, hs⟩
  subst s
  refine ⟨_, rfl, by simpa using hn, ?_, ?_, by simpa using ha⟩
  · simp [Slice.length]
  · have ht := take_setSlice! (Array.repeat 66#usize 0#u8).val a.val 0 (by simpa using hn)
    simpa [Slice.length] using ht

theorem scalar_bytes (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_secret_held = ok ()) (k : high.agreement.PrivateKey)
    (hk : HpkeScalar k.private) :
    high.agreement.PrivateKey.to_scalar k ⦃ s =>
      high.agreement.Scalar.Insts.CoreConvertAsRefSliceU8.as_ref s ⦃ b =>
        b.length ≤ 66 ∧ ScalarOf k.private b.val ⦄ ⦄ := by
  obtain ⟨_, he⟩ := he
  simp only [high.agreement.PrivateKey.to_scalar, he, held, bind_ok]
  have hw : (match k.private with
    | .X25519 x => high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x
    | .P256 x => high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x
    | .P384 x => high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x
    | .P521 x => high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_scalar x) (Array.repeat 66#usize 0#u8).to_slice ⦃ r =>
      ∃ b, r.1 = .Ok b ∧ b.length ≤ 66 ∧ r.2.length = 66 ∧
        r.2.val.take b.length = b.val ∧ ScalarOf k.private b.val ⦄ := by
    cases hkey : k.private <;> rw [hkey] at hk
    · rename_i x
      exact copy_scalar (n := 32#usize) (by decide) _ _ (WP.spec_mono (u64x4_to_le_spec x)
        fun a ha => ⟨a.property, ha⟩)
    · rename_i x
      simp only [high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_scalar, mid.p256.Scalar.BYTES]
      exact copy_scalar (n := 32#usize) (by decide) _ (ScalarOf (.P256 x)) (WP.spec_mono (P256.u64x4_to_be_spec x.scalar)
        fun a ha => ⟨a.property, ha⟩)
    · rename_i x
      simp only [high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_scalar, mid.p384.Scalar.BYTES]
      exact copy_scalar (n := 48#usize) (by decide) _ (ScalarOf (.P384 x)) (WP.spec_mono (P384.u64x6_to_be_spec x.scalar)
        fun a ha => ⟨a.property, ha⟩)
    · rename_i x
      simp only [high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_scalar, mid.p521.Scalar.BYTES]
      exact copy_scalar (n := 66#usize) (by decide) _ (ScalarOf (.P521 x)) (WP.spec_mono (P521.scalar_as_bytes_spec x.scalar hk)
        fun a ha => ⟨a.property, ha⟩)
  cases hkey : k.private <;> rw [hkey] at hw <;>
    simp only [Array.to_slice_mut, lift, bind_ok, uncurry_apply_pair] <;>
    refine WP.spec_bind (WP.spec_bind hw (Pₖ := fun r => ∃ b, r = .Ok b ∧ b.length ≤ 66 ∧ ScalarOf _ b.val)
      fun ⟨r, out⟩ ⟨b, hb, hlen, _, _, hp⟩ => (WP.spec_ok _).mpr ⟨b, hb, hlen, hp⟩) ?_ <;>
    rintro _ ⟨b, rfl, hlen, hp⟩ <;>
    simp only [high.signature.Buffer.encoded, core.result.Result.expect, bind_ok] <;>
    refine WP.spec_bind (buffer_from_slice_spec (N := 66#usize) b hlen) fun _ hs => (WP.spec_ok _).mpr (WP.spec_mono hs fun s hs => ?_) <;>
    exact ⟨by simpa [Slice.length, hs] using hlen, hs ▸ hp⟩

theorem dh_private (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_secret_held = ok ()) (k : high.agreement.PrivateKey)
    (hk : HpkeScalar k.private) (d : high.hpke.DhKem) (pub : high.hpke.PublicKey) :
    high.hpke.PrivateKey.to_bytes ⟨.Dh k d, pub⟩ ⦃ out => Encodes (ScalarOf k.private) out ⦄ := by
  obtain ⟨e, hentry⟩ := he
  simp only [high.hpke.PrivateKey.to_bytes, hentry, bind_ok, high.hpke.PrivateKeyBytes.new]
  apply WP.spec_bind (scalar_bytes ⟨e, hentry⟩ held k hk)
  intro s hs
  apply WP.spec_bind hs
  rintro b ⟨hb, hp⟩
  apply WP.spec_bind (private_bytes b hb)
  intro out hout
  exact (WP.spec_ok _).mpr (WP.spec_mono hout fun _ h => h ▸ hp)
-- COPY-END assembly

/-! ## The first message and export -/

def suiteId (s : high.hpke.Suite) (k : high.hpke.Kem) :=
  hpkeSuiteId k.id.val s.kdf.id.val s.aead.id.val

def firstKey (s : high.hpke.Suite) (k : high.hpke.Kem) (ss info : List Byte) :=
  scheduleKey (hmacOf s.kdf.hkdf) (tagLen s.kdf.hkdf) (suiteId s k) ss info
    (symmetric.aead.Algorithm.key_len s.aead.algorithm).val

def firstNonce (s : high.hpke.Suite) (k : high.hpke.Kem) (ss info : List Byte) :=
  computeNonce (scheduleBaseNonce (hmacOf s.kdf.hkdf) (tagLen s.kdf.hkdf) (suiteId s k) ss info 12)
    (U64.bv 0#u64)

theorem first_seal (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (s : high.hpke.Sender) (h : Ready suite kem ss (bv info.val) holds s.sealing s.exporter)
    (aad : Slice U8) (buf : alloc.vec.Vec U8) /- armv7: (haad32 : aad.length < 2 ^ 32) -/ (room : buf.length + 16 ≤ Usize.max)
    {encrypt : List Byte → List Byte → List Byte → List Byte → List Byte × List Byte}
    {decrypt : List Byte → List Byte → List Byte → List Byte → List Byte → List Byte × Bool}
    {limit : Nat → Prop}
    (hc : ∀ key k, holds key k → Cipher key k buf.length (fun len => aad.length < 2 ^ 63 ∧ Seals aad len)
      (encrypt key) (decrypt key) limit)
    [Decidable (limit aad.length)] :
    high.hpke.Sender.seal_in_place_append_tag VecAsMut VecExtend s aad buf ⦃ r =>
      if limit aad.length then r.1 = .Err .WrongLength ∧
        r.2.1 = s ∧
        r.2.2.length = buf.length + 16 ∧
        List.take buf.length r.2.2.val = buf.val ∧
        List.drop buf.length r.2.2.val = List.replicate 16 0#u8
      else ∃ next : U64, next.val = 1 ∧ r.1 = .Ok () ∧
        r.2.1 = {s with sealing := {s.sealing with seq := next}} ∧
        r.2.2.length = buf.length + 16 ∧
        (bv (r.2.2.val.take buf.length), bv (r.2.2.val.drop buf.length)) =
          encrypt (firstKey suite kem ss (bv info.val)) (firstNonce suite kem ss (bv info.val))
            (bv aad.val) (bv buf.val) ⦄ := by
  obtain ⟨hk, hn, hz, _⟩ := h
  have hzero : (0#u64).val = 0 := rfl
  simpa only [hz, hn, hzero, show 0 < 2^64 - 1 by decide, ↓reduceIte, Nat.zero_add, firstKey, firstNonce, suiteId]
    using sender_seal_spec he s _ aad buf /- armv7: haad32 -/ room (hc _ _ hk)

theorem first_open (he : ∃ e, low.entry.Entry.new_secret = ok e) (held : Held)
    (s : high.hpke.Recipient) (h : Ready suite kem ss (bv info.val) holds s.sealing s.exporter)
    (aad buf : Slice U8) /- armv7: (haad32 : aad.length < 2 ^ 32) -/ {encrypt : List Byte → List Byte → List Byte → List Byte → List Byte × List Byte}
    {decrypt : List Byte → List Byte → List Byte → List Byte → List Byte → List Byte × Bool}
    {limit : Nat → Prop}
    (hc : ∀ key k, holds key k → Cipher key k (buf.length - 16) (fun len => aad.length < 2 ^ 63 ∧ Opens aad len)
      (encrypt key) (decrypt key) limit)
    [Decidable (limit aad.length)] :
    high.hpke.Recipient.open_in_place s aad buf ⦃ r =>
      if buf.length < 16 then r.1 = .Err .DecryptFailed ∧ r.2.2 = s else
      if limit aad.length then r.1 = .Err .WrongLength ∧ r.2.2 = s else
      let out := decrypt (firstKey suite kem ss (bv info.val)) (firstNonce suite kem ss (bv info.val))
        (bv aad.val) (bv (buf.val.take (buf.length - 16))) (bv (buf.val.drop (buf.length - 16)))
      if out.2 then ∃ pt next, r.1 = .Ok pt ∧ bv pt.val = out.1 ∧
        r.2.2 = {s with sealing := {s.sealing with seq := next}} ∧ next.val = 1
      else r.1 = .Err .DecryptFailed ∧ r.2.2 = s ⦄ := by
  obtain ⟨hk, hn, hz, _⟩ := h
  have hzero : (0#u64).val = 0 := rfl
  have hop := recipient_open_spec he held s _ aad buf /- armv7: haad32 -/ (hc _ _ hk)
  simp only [hz, hn, hzero, show 0 < 2^64 - 1 by decide, ↓reduceIte, Nat.zero_add] at hop
  exact hop

def Exported (k : high.hpke.Kdf) (sid ss info : List Byte) (ctx out : Slice U8)
    (r : core.result.Result Unit error.Error × Slice U8) : Prop :=
  let a := k.hkdf
  if out.length ≤ 255 * tagLen a then
    r.1 = .Ok () ∧ r.2.length = out.length ∧
      bv r.2.val = secretExport (hmacOf a) (tagLen a) sid
        (scheduleExporterSecret (hmacOf a) (tagLen a) sid ss info) (bv ctx.val) out.length
  else r = (.Err .WrongLength, out)

theorem export_context (hr : RunsHmac suite.kdf.hkdf) (ctx out : Slice U8) (hc : ctx.length ≤ 2 ^ 56) :
    (∀ s : high.hpke.Sender, Ready suite kem ss (bv info.val) holds s.sealing s.exporter →
      high.hpke.Sender.export s ctx out ⦃ r =>
        Exported suite.kdf (suiteId suite kem) ss (bv info.val) ctx out r ⦄) ∧
    (∀ s : high.hpke.Recipient, Ready suite kem ss (bv info.val) holds s.sealing s.exporter →
      high.hpke.Recipient.export s ctx out ⦃ r =>
        Exported suite.kdf (suiteId suite kem) ss (bv info.val) ctx out r ⦄) := by
  constructor <;> intro s h
  · exact (context_export_spec _ hr _ _ ctx out hc).1 s h.2.2.2
  · exact (context_export_spec _ hr _ _ ctx out hc).2 s h.2.2.2

theorem export_only (k : high.hpke.Kdf) (hr : RunsHmac k.hkdf)
    (ex : high.hpke.Exporter) (h : ExportOnly k kem ss (bv info.val) ex)
    (ctx out : Slice U8) (hc : ctx.length ≤ 2 ^ 56) :
    high.hpke.Exporter.export ex ctx out ⦃ r =>
      Exported k (exportOnlySuiteId kem.id.val k.id.val) ss (bv info.val) ctx out r ⦄ :=
  exporter_export_spec _ hr _ _ _ h ctx out hc

private theorem scalarValue_bv (l : List U8) : scalarValue (bv l) = beNat l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    simp only [bv, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [scalarValue, List.foldl_append, ← scalarValue, ih, beNat_append]
    simp [beNat, leNat, Nat.mul_comm]

private theorem full_mask (xs : List Byte) : xs.modify 0 (· &&& 255) = xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change (x &&& 255) :: xs = x :: xs
    congr 1
    bv_decide

/-- The scalar loader accepts exactly the nonzero integers below the group order. -/
def LoadsScalar (alg : high.agreement.Algorithm) (n order : Nat)
    (holds : Nat → high.agreement.PrivateKey → Prop) : Prop :=
  ∀ b : Slice U8, high.agreement.PrivateKey.from_scalar alg b ⦃ key =>
    if b.length = n then
      if 0 < beNat b.val ∧ beNat b.val < order then
        ∃ k, key = .Ok k ∧ holds (beNat b.val) k
      else key = .Err (.KeyRejected .ScalarOutOfRange)
    else key = .Err (.KeyRejected .WrongLength) ⦄

/-- The search from counter `i` tries each candidate through 255 and stops at the first valid scalar. -/
private theorem derive_nist_from_spec (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (id order : Nat) (l : high.hpke.Labels) (hl : LabelsOf a (kemSuiteId id) l)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k)
    (n : Usize) (hn : n.val ≤ 66) (mask : U8) (hm : mask = if id == 18 then 1#u8 else 255#u8)
    (alg : high.agreement.Algorithm) (holds : Nat → high.agreement.PrivateKey → Prop)
    (load : LoadsScalar alg n.val order holds) (c : Nat) (i : U8) (hc : i.val + c = 255) :
    high.hpke.derive_nist alg l k i n mask ⦃ r =>
      match (List.range' i.val (c + 1)).findSome? (candidate (hmacOf a) (tagLen a) id n.val order prk) with
      | some sk => ∃ key, r = .Ok key ∧ holds (scalarValue sk) key
      | none => r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  induction c using Nat.strong_induction_on generalizing i with
  | _ c ih =>
  rw [high.hpke.derive_nist]
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_expand_scalar_spec a hr _ l hl _ k hk _ _ n mask
    (by simp [Slice.length]) (by simp [Slice.length]) hn)
  intro bytes hv
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs, hlen⟩
  apply WP.spec_bind (load s)
  intro r h
  rw [ite_eq_left hlen] at h
  have he : bv s.val = bv (bytes.val.take n.val) := by
    rw [hs]; simp [List.slice, Array.val_to_slice]
  have hi : BitVec.ofNat 8 i.val = i.bv := by change BitVec.ofNat 8 i.bv.toNat = i.bv; simp
  have hsk : bv s.val =
      (let raw := labeledExpand (hmacOf a) (tagLen a) (kemSuiteId id) prk
        (ascii ['c','a','n','d','i','d','a','t','e']) [i.bv] n.val
       if id == 18 then raw.modify 0 (· &&& 1) else raw) := by
    rw [he, hv, hm]
    split
    · rfl
    · exact full_mask _
  have hcand : candidate (hmacOf a) (tagLen a) id n.val order prk i.val =
      if 0 < beNat s.val ∧ beNat s.val < order then some (bv s.val) else none := by
    unfold candidate
    simp only [hi]
    rw [← hsk, scalarValue_bv]
  rw [List.range'_succ, List.findSome?_cons, hcand]
  split at h
  · rename_i hvalid
    obtain ⟨key, rfl, hkey⟩ := h
    simp only [ite_eq_left hvalid, WP.spec_ok]
    exact ⟨key, rfl, by rwa [scalarValue_bv]⟩
  · rename_i hinvalid
    subst r
    simp only [ite_eq_right hinvalid]
    have hadd := U8.checked_add_bv_spec i 1#u8
    cases c with
    | zero =>
      rcases h : U8.checked_add i 1#u8 with _ | x
      · simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
      · simp only [h] at hadd; scalar_tac
    | succ c =>
      rcases h : U8.checked_add i 1#u8 with _ | x
      · simp only [h] at hadd; scalar_tac
      · simp only [h] at hadd
        have hx : x.val = i.val + 1 := by scalar_tac
        have := ih c (by omega) x (by omega)
        rwa [hx] at this

/-- The recursion stops at the first valid scalar, including counter 255. -/
theorem derive_nist_spec (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (id order : Nat) (l : high.hpke.Labels) (hl : LabelsOf a (kemSuiteId id) l)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k)
    (n : Usize) (hn : n.val ≤ 66) (mask : U8) (hm : mask = if id == 18 then 1#u8 else 255#u8)
    (alg : high.agreement.Algorithm) (holds : Nat → high.agreement.PrivateKey → Prop)
    (load : LoadsScalar alg n.val order holds) :
    high.hpke.derive_nist alg l k 0#u8 n mask ⦃ r =>
      match (List.range 256).findSome? (candidate (hmacOf a) (tagLen a) id n.val order prk) with
      | some sk => ∃ key, r = .Ok key ∧ holds (scalarValue sk) key
      | none => r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  rw [List.range_eq_range']
  exact derive_nist_from_spec a hr id order l hl prk k hk n hn mask hm alg holds load 255 0#u8 rfl

/-- DeriveKeyPair returns the matching agreement keys or exhausts all 256 counters. -/
def Derived (d : high.hpke.DhKem) (holds : Nat → high.agreement.PrivateKey → Prop)
    (expected : Option (List Byte)) (r : core.result.Result (high.hpke.Decap × high.hpke.Encap)
      error.Error) : Prop :=
  match expected with
  | none => r = .Err (.KeyRejected .ScalarOutOfRange)
  | some sk => ∃ key, r = .Ok (.Dh key d, .Dh key.public d) ∧ holds (scalarValue sk) key

/-- RFC 9180 §7.1.3 for the NIST DHKEMs, including rejection and exhaustion. -/
theorem dh_derive_nist (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (hn : d.scalar_len.val ≤ 66)
    (hm : d.candidate_mask = some (if kem.id.val == 18 then 1#u8 else 255#u8))
    (order : Nat) (holds : Nat → high.agreement.PrivateKey → Prop)
    (load : LoadsScalar d.agreement d.scalar_len.val order holds)
    (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d holds (deriveNist (hmacOf d.kdf) (tagLen d.kdf) kem.id.val d.scalar_len.val
        order (bv ikm.val)) r ⦄ := by
  unfold high.hpke.DhKem.derive_dh
  apply WP.spec_bind (labels_kem_spec kem d.kdf)
  intro l hl
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_extract_prk_spec _ hr _ l hl _ _ ikm (by simp [Slice.length])
    (by simp [Slice.length]) hi)
  intro k hk
  rw [hm]
  apply WP.spec_bind (derive_nist_spec _ hr kem.id.val order l hl _ k hk _ hn _ rfl _ _ load)
  intro r h
  change (match deriveNist (hmacOf d.kdf) (tagLen d.kdf) kem.id.val d.scalar_len.val order
      (bv ikm.val) with
    | some sk => ∃ key, r = .Ok key ∧ holds (scalarValue sk) key
    | none => r = .Err (.KeyRejected .ScalarOutOfRange)) at h
  unfold Derived
  split at h
  · rename_i sk he
    obtain ⟨key, rfl, hkey⟩ := h
    rw [he]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.DhKem.pair,
      low.generic.zeroise.ZeroableRef.new, high.agreement.PrivateKey.public_key,
      public_key_clone, Std.uncurry_apply_pair, WP.spec_ok]
    exact ⟨key, rfl, hkey⟩
  · rename_i he
    subst r
    rw [he]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- DHKEM(P-256) derives the RFC scalar and its matching public key. -/
theorem dh_derive_p256 (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (h : Runs) (hvg : RunsP256) (ha : d.agreement = high.agreement.ECDH_P256)
    (hn : d.scalar_len.val = 32) (hm : d.candidate_mask = some 255#u8)
    (hid : kem.id.val = 16) (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d p256Key (deriveNist (hmacOf d.kdf) (tagLen d.kdf) 16 32 n256 (bv ikm.val)) r ⦄ := by
  have load : LoadsScalar d.agreement d.scalar_len.val n256 p256Key := by
    rw [ha, hn]
    -- armv7: simp only [LoadsScalar, high.agreement.PrivateKey.from_scalar, P256.load_dispatch]
    exact p256_from_scalar h hvg
  simpa only [hid, hn] using dh_derive_nist (kem := kem) d hr (by omega)
    (by rw [hid, hm]; rfl) n256 p256Key load ikm hi

/-- DHKEM(P-384) derives the RFC scalar and its matching public key. -/
theorem dh_derive_p384 (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (h : Runs) (hvg384 : RunsP384) (ha : d.agreement = high.agreement.ECDH_P384)
    (hn : d.scalar_len.val = 48) (hm : d.candidate_mask = some 255#u8)
    (hid : kem.id.val = 17) (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d p384Key (deriveNist (hmacOf d.kdf) (tagLen d.kdf) 17 48 n384 (bv ikm.val)) r ⦄ := by
  have load : LoadsScalar d.agreement d.scalar_len.val n384 p384Key := by
    rw [ha, hn]
    -- armv7: simp only [LoadsScalar, high.agreement.PrivateKey.from_scalar, P384.load_dispatch]
    exact p384_from_scalar h hvg384
  simpa only [hid, hn] using dh_derive_nist (kem := kem) d hr (by omega)
    (by rw [hid, hm]; rfl) n384 p384Key load ikm hi

/-- DHKEM(P-521) derives the RFC scalar and its matching public key. -/
theorem dh_derive_p521 (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (h : Runs) (ha : d.agreement = high.agreement.ECDH_P521)
    (hn : d.scalar_len.val = 66) (hm : d.candidate_mask = some 1#u8)
    (hid : kem.id.val = 18) (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d p521Key (deriveNist (hmacOf d.kdf) (tagLen d.kdf) 18 66 n521 (bv ikm.val)) r ⦄ := by
  have load : LoadsScalar d.agreement d.scalar_len.val n521 p521Key := by
    rw [ha, hn]
    -- armv7: simp only [LoadsScalar, high.agreement.PrivateKey.from_scalar, P521.load_dispatch]
    exact p521_from_scalar h
  simpa only [hid, hn] using dh_derive_nist (kem := kem) d hr (by omega)
    (by rw [hid, hm]; rfl) n521 p521Key load ikm hi

/-- Montgomery curves load the expanded bytes directly, without a rejection loop. -/
private theorem derive_montgomery (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (hn : d.scalar_len.val ≤ 66) (hm : d.candidate_mask = none)
    (holds : Nat → high.agreement.PrivateKey → Prop)
    (load : ∀ b : Slice U8, high.agreement.PrivateKey.from_scalar d.agreement b ⦃ r =>
      if b.length = d.scalar_len.val then ∃ k, r = .Ok k ∧ holds (leNat b.val) k
      else r = .Err (.KeyRejected .WrongLength) ⦄)
    (ikm : Slice U8) (hlen : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      ∃ key, r = .Ok (.Dh key d, .Dh key.public d) ∧
        holds (leNat (ofBv (labeledExpand (hmacOf d.kdf) (tagLen d.kdf) (kemSuiteId kem.id.val)
          (labeledExtract (hmacOf d.kdf) (kemSuiteId kem.id.val) [] (ascii ['d','k','p','_','p','r','k']) (bv ikm.val))
          (ascii ['s','k']) [] d.scalar_len.val))) key ⦄ := by
  unfold high.hpke.DhKem.derive_dh
  apply WP.spec_bind (labels_kem_spec kem d.kdf)
  intro l hl
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_extract_prk_spec _ hr _ l hl _ _ ikm (by simp [Slice.length])
    (by simp [Slice.length]) hlen)
  intro k hk
  simp only [hm]
  apply WP.spec_bind (labels_expand_scalar_spec _ hr _ l hl _ k hk _ _ d.scalar_len 255#u8
    (by simp [Slice.length]) (by simp [Slice.length]) (by omega))
  intro bytes hv
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs, hsl⟩
  apply WP.spec_bind (load s)
  intro r hr'
  rw [ite_eq_left (by omega)] at hr'
  obtain ⟨key, rfl, hkey⟩ := hr'
  have he : bv s.val = bv (bytes.val.take d.scalar_len.val) := by
    rw [hs]; simp [List.slice, Array.val_to_slice]
  have heq : bv s.val = labeledExpand (hmacOf d.kdf) (tagLen d.kdf) (kemSuiteId kem.id.val)
      (labeledExtract (hmacOf d.kdf) (kemSuiteId kem.id.val) [] (ascii ['d','k','p','_','p','r','k']) (bv ikm.val))
      (ascii ['s','k']) [] d.scalar_len.val := by
    rw [he, hv]
    exact full_mask _
  rw [← heq, ofBv_bv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, high.hpke.DhKem.pair,
    low.generic.zeroise.ZeroableRef.new, high.agreement.PrivateKey.public_key,
    public_key_clone, Std.uncurry_apply_pair, WP.spec_ok]
  exact ⟨key, rfl, hkey⟩

/-- RFC 9180 §7.1.3 for X25519 loads all 32 expanded bytes without rejection. -/
theorem dh_derive_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (d : high.hpke.DhKem) (hr : RunsHmac d.kdf) (h : Runs) (hi : CurveIfma o)
    (ha : d.agreement = high.agreement.X25519)
    (hn : d.scalar_len.val = 32) (hm : d.candidate_mask = none)
    (hid : kem.id.val = 32) (ht : tagLen d.kdf = 32)
    (ikm : Slice U8) (hlen : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      ∃ key, r = .Ok (.Dh key d, .Dh key.public d) ∧
        x25519Key o (leNat (ofBv (deriveX25519 (hmacOf d.kdf) (bv ikm.val)))) key ⦄ := by
  simpa only [hid, ht, hn, deriveX25519] using
    derive_montgomery (kem := kem) d hr (by omega) hm (x25519Key o)
      (by rw [ha, hn]; exact x25519_from_scalar h hi) ikm hlen

/-!
# Agreement SPKI

`agreement::PublicKey::from_spki`, by hand over DER's own translation of the
reader. NIST accepts both RFC 5480 algorithm identifiers.

```rust
    fn decode_spki<'a>(&self, der: &'a [u8]) -> Result<&'a [u8], Error> {
        let ec = [&asn1::oid::id_ecPublicKey, &asn1::oid::id_ecDH];
        let curve = |oid: asn1::ObjectId| Some(asn1::Any::ObjectId(oid));
        match self.id {
            AlgorithmId::X25519 => spki::decode(der, &[&asn1::oid::id_X25519], None),
            AlgorithmId::EcdhP256 => spki::decode(der, &ec, curve(curve::P256::oid())),
            AlgorithmId::EcdhP384 => spki::decode(der, &ec, curve(curve::P384::oid())),
            AlgorithmId::EcdhP521 => spki::decode(der, &ec, curve(curve::P521::oid())),
        }
    }

    pub fn from_spki(algorithm: &'static Algorithm, der: &[u8]) -> Result<Self, Error> {
        Self::new(algorithm, algorithm.decode_spki(der)?)
    }

```
-/

/-- `agreement::PublicKey::from_spki`. -/
def high.agreement.PublicKey.from_spki (a : high.agreement.Algorithm) (der : Slice U8) :=
  let ec := (Array.make 2#usize [rind.der.ecPublicKeyOid, rind.der.ecDHOid]).to_slice
  let parse := high.agreement.PublicKey.new a
  match a.id with
  | .X25519 => spkiThen (Array.make 1#usize [rind.der.x25519Oid]).to_slice none parse der
  | .EcdhP256 => spkiThen ec (some (.ObjectId rind.der.prime256v1Oid)) parse der
  | .EcdhP384 => spkiThen ec (some (.ObjectId rind.der.secp384r1Oid)) parse der
  | .EcdhP521 => spkiThen ec (some (.ObjectId rind.der.secp521r1Oid)) parse der

theorem agreement_spki_panic_free (h : Runs) (held : Held) (a : high.agreement.Algorithm) (der : Slice U8) :
    PanicFree (high.agreement.PublicKey.from_spki a der) := by
  rcases a with ⟨_ | _ | _ | _⟩ <;> unfold high.agreement.PublicKey.from_spki <;> apply spkiThen_safe <;> intro b
  · have hp := x25519_parse h b
    unfold high.agreement.X25519 at hp
    exact .of_spec hp
  · have hp := p256_parse h held b
    unfold high.agreement.ECDH_P256 at hp
    exact .of_spec hp
  · have hp := p384_parse h b
    unfold high.agreement.ECDH_P384 at hp
    exact .of_spec hp
  · have hp := p521_parse h b
    unfold high.agreement.ECDH_P521 at hp
    exact .of_spec hp

end rind.x86_64.setup
