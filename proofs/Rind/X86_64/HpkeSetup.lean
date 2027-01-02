module
public import Rind.Bytes
public import Rind.X86_64.Hpke
public import Rind.X86_64.X25519Agreement
public import Rind.X86_64.AgreementPublicKey
public import Rind.X86_64.Setup.Funs
public import Rind.X86_64.EcdsaPublicKey

-- quote: rind/src/high/agreement.rs|scope: impl Algorithm for X25519 {|    fn decode_spki(
-- quote: rind/src/high/agreement.rs|scope: from:macro_rules! nist_curve {|            fn decode_spki(
-- quote: rind/src/high/agreement.rs|    pub fn from_spki(der:

-- COPY-BEGIN assembly
public import Rind.X86_64.XWingApi
-- COPY-END assembly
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
constructors and supplies the agreement and KEM results.
-/

namespace rind.x86_64.setup

-- `impl Algorithm for X25519`, which the API's generic functions call.
open rind.x86_64.curves.high.agreement.X25519.Insts renaming RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832 → x25519Algorithm

/-- Base mode binds both contexts to the same suite ID and KEM transcript. -/
def Ready (suite : high.hpke.Suite) (kem : high.hpke.Kem) (ss info : List Byte)
    (holds : List Byte → kdf.high.hpke.AeadKey → Prop) (s : high.hpke.Sealing) (ex : high.hpke.Exporter) : Prop :=
  let a := suite.kdf.hkdf
  let sid := hpkeSuiteId kem.id.val suite.kdf.id.val suite.aead.id.val
  holds (scheduleKey (hmacOf a) (tagLen a) sid ss info
    suite.aead.cipher.keyBytes) s.key ∧
  bv s.base_nonce.val = scheduleBaseNonce (hmacOf a) (tagLen a) sid ss info 12 ∧
  s.seq = 0#u64 ∧
  ExporterOf a sid (scheduleExporterSecret (hmacOf a) (tagLen a) sid ss info) ex

/-- Export-only setup holds the export-only suite's ID and exporter secret. -/
def ExportOnly (k : high.hpke.Kdf) (kem : high.hpke.Kem) (ss info : List Byte)
    (ex : high.hpke.Exporter) : Prop :=
  ExporterOf k.hkdf (exportOnlySuiteId kem.id.val k.id.val)
    (exportOnlySecret (hmacOf k.hkdf) (tagLen k.hkdf) kem.id.val k.id.val ss info) ex

variable {suite : high.hpke.Suite} {kem : high.hpke.Kem} {ss : List Byte}
  {info : Slice U8} {holds : List Byte → kdf.high.hpke.AeadKey → Prop}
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
        {holds : List Byte → kdf.high.hpke.AeadKey → Prop},
      RunsHmac k.hkdf →
      HpkeAead aead.cipher holds →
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
    (ha : HpkeAead suite.aead.cipher holds) (hi : info.length ≤ 2 ^ 56)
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
        {holds : List Byte → kdf.high.hpke.AeadKey → Prop},
      RunsHmac k.hkdf →
      HpkeAead aead.cipher holds →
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
    simp [high.hpke.PrivateKey.kem, core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref,
      high.hpke.PublicKey.impl.kem, high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get, hkem]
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
    simp [high.hpke.PrivateKey.kem, core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref,
      high.hpke.PublicKey.impl.kem, high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get, hkem]
    simp [henc]
    apply WP.spec_bind hk
    rintro _ ⟨sh, rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (exporter_schedule_spec _ hr k rfl kem ss sh hs info hi)
    exact fun ex h => (WP.spec_ok _).mpr ⟨ex, rfl, h⟩
  · intro aead e hk
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Recipient.new, high.hpke.Exporter.recipient, he, hkem, henc, hk,
      high.hpke.PrivateKey.kem, core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref,
      high.hpke.PublicKey.impl.kem, high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · intro aead hd
    obtain ⟨_, he⟩ := he
    simp [high.hpke.Recipient.new, high.hpke.Exporter.recipient, he, hkem, henc,
      high.hpke.PrivateKey.kem, core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref,
      high.hpke.PublicKey.impl.kem, high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get,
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
    high.hpke.PrivateKey.kem, core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref,
    high.hpke.PublicKey.impl.kem, high.hpke.EncapsulatedKey.impl.kem, low.generic.zeroise.ZeroableRef.get]

theorem recipient_new (hr : RunsHmac suite.kdf.hkdf)
    (ha : HpkeAead suite.aead.cipher holds) (hi : info.length ≤ 2 ^ 56)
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

/-! ## The agreement groups

`DhKem` picks its agreement at run time and runs the one of the matching type.
`OnGroup` relates the two, so one theorem covers all four groups. -/

abbrev x25519Group :=
  high.agreement.X25519.Insts.RindHighHpkeDhGroupPrivateKeyArrayU832ArrayU832ArrayU832

abbrev p256Group :=
  high.agreement.EcdhP256.Insts.RindHighHpkeDhGroupPrivateKeyPointPublicKey65ArrayU832ArrayU832

abbrev p384Group :=
  high.agreement.EcdhP384.Insts.RindHighHpkeDhGroupPrivateKeyPointPublicKey97ArrayU848ArrayU848

noncomputable abbrev p521Group :=
  high.agreement.EcdhP521.Insts.RindHighHpkeDhGroupPrivateKeyPointPublicKey133ArrayU866ArrayU866

/-- `D` is the agreement `g` names. HPKE boxes its private keys with `hold` and
its public keys with `pub`. -/
inductive OnGroup : high.hpke.Group → {C Sk Pk Sh Sc : Type} → high.hpke.DhGroup C Sk Pk Sh Sc →
    (high.agreement.PrivateKey C Sk Pk Sh Sc → high.hpke.DhPrivate) →
    (high.agreement.PublicKey C Sk Pk Sh Sc → high.hpke.DhPublic) → Prop where
  | x25519 : OnGroup .X25519 x25519Group .X25519 .X25519
  | p256 : OnGroup .P256 p256Group .P256 .P256
  | p384 : OnGroup .P384 p384Group .P384 .P384
  | p521 : OnGroup .P521 p521Group .P521 .P521

/-- The encoding a public key holds. -/
def publicBytes : high.hpke.DhPublic → Slice U8
  | .X25519 k => k.to_slice
  | .P256 k => k.encoded.to_slice
  | .P384 k => k.encoded.to_slice
  | .P521 k => k.encoded.to_slice

variable {g : high.hpke.Group} {C Sk Pk Sh Sc : Type} {D : high.hpke.DhGroup C Sk Pk Sh Sc}
  {hold : high.agreement.PrivateKey C Sk Pk Sh Sc → high.hpke.DhPrivate}
  {pub : high.agreement.PublicKey C Sk Pk Sh Sc → high.hpke.DhPublic}

theorem OnGroup.clone (hg : OnGroup g D hold pub) (k : high.agreement.PublicKey C Sk Pk Sh Sc) :
    high.agreement.PublicKey.Insts.CoreCloneClone.clone D.agreementAlgorithmInst k = ok k := by
  have bytes : ∀ {n : Usize} (a : Std.Array U8 n), core.array.CloneArray.clone core.clone.CloneU8 a = ok a :=
    fun a => mid.mlkem.array_clone _ core.marker.CopyU8 core.fmt.DebugU8 (fun _ => rfl) a
  cases hg <;>
    simp [high.agreement.PublicKey.Insts.CoreCloneClone.clone, high.agreement.Point.Insts.CoreCloneClone.clone,
      mid.p256.PublicKey.Insts.CoreCloneClone.clone, mid.p256.AffineMontPoint.Insts.CoreCloneClone.clone,
      mid.p384.PublicKey.Insts.CoreCloneClone.clone, mid.p384.AffineMontPoint.Insts.CoreCloneClone.clone,
      mid.p521.PublicKey.Insts.CoreCloneClone.clone, mid.p521.AffinePoint.Insts.CoreCloneClone.clone, bytes]

/-- `AsRef` gives the encoding the key holds. -/
theorem OnGroup.public_bytes (hg : OnGroup g D hold pub) (k : high.agreement.PublicKey C Sk Pk Sh Sc) :
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref D.agreementAlgorithmInst k =
      ok (publicBytes (pub k)) := by
  cases hg <;> rfl

@[simp] theorem publicBytes_x25519 (k) : (publicBytes (.X25519 k)).val = k.val := by simp [publicBytes]
@[simp] theorem publicBytes_p256 (k) : (publicBytes (.P256 k)).val = k.encoded.val := by simp [publicBytes]
@[simp] theorem publicBytes_p384 (k) : (publicBytes (.P384 k)).val = k.encoded.val := by simp [publicBytes]
@[simp] theorem publicBytes_p521 (k) : (publicBytes (.P521 k)).val = k.encoded.val := by simp [publicBytes]

theorem publicBytes_length (k : high.hpke.DhPublic) : (publicBytes k).length ≤ 133 := by
  cases k <;> simp [publicBytes, Slice.length]

/-- `DhKem::pair` boxes a private key and the public key it holds. -/
theorem OnGroup.pair (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (k : high.agreement.PrivateKey C Sk Pk Sh Sc) :
    high.hpke.DhKem.pair D d k = ok (.Dh (hold k) d, .Dh (pub k.«public») d) := by
  simp only [high.hpke.DhKem.pair, low.generic.zeroise.ZeroableRef.new,
    high.agreement.PrivateKey.public_key, bind_ok, hg.clone]
  have hp : D.«public» k.«public» = ok (pub k.«public») := by cases hg <;> rfl
  have hk : D.«private» k = ok (hold k) := by cases hg <;> rfl
  rw [hp, bind_ok, hk, bind_ok]

/-- `Ok(self.pair(key?))`. -/
def boxed (hold : high.agreement.PrivateKey C Sk Pk Sh Sc → high.hpke.DhPrivate)
    (pub : high.agreement.PublicKey C Sk Pk Sh Sc → high.hpke.DhPublic) (d : high.hpke.DhKem) :
    core.result.Result (high.agreement.PrivateKey C Sk Pk Sh Sc) error.Error →
      core.result.Result (high.hpke.Decap × high.hpke.Encap) error.Error
  | .Ok k => .Ok (.Dh (hold k) d, .Dh (pub k.«public») d)
  | .Err e => .Err e

/-- A bind that ends in `Ok(self.pair(key?))`, given `OnGroup.pair` as `hp`. -/
local macro "box_pair" hp:ident : tactic => `(tactic| (
  congr 1; funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, $hp:ident, boxed,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]))

theorem OnGroup.generate (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (hd : d.group = g) :
    high.hpke.DhKem.generate d = (do
      let r ← high.agreement.PrivateKey.generate D.agreementAlgorithmInst
      ok (boxed hold pub d r)) := by
  have hp := hg.pair d
  unfold high.hpke.DhKem.generate
  cases hg <;> rw [hd] <;> dsimp only <;> box_pair hp

theorem OnGroup.load (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (hd : d.group = g) (b : Slice U8) :
    high.hpke.DhKem.load d b = (do
      let r ← high.agreement.PrivateKey.from_scalar D.agreementAlgorithmInst b
      ok (boxed hold pub d r)) := by
  have hp := hg.pair d
  unfold high.hpke.DhKem.load
  cases hg <;> rw [hd] <;> dsimp only <;> box_pair hp

/-- `Ok(Encap::Dh(key?.into(), self))`. -/
def boxedPublic (pub : high.agreement.PublicKey C Sk Pk Sh Sc → high.hpke.DhPublic) (d : high.hpke.DhKem) :
    core.result.Result (high.agreement.PublicKey C Sk Pk Sh Sc) error.Error →
      core.result.Result high.hpke.Encap error.Error
  | .Ok k => .Ok (.Dh (pub k) d)
  | .Err e => .Err e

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
theorem dh_pair (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (k : high.agreement.PrivateKey C Sk Pk Sh Sc)
    (kem : high.hpke.Kem) :
    (do
      let pair ← high.hpke.DhKem.pair D d k
      high.hpke.PrivateKey.new kem pair) ⦃ sk =>
        sk.key = .Dh (hold k) d ∧ sk.public = ⟨kem, .Dh (pub k.public) d⟩ ∧
        high.hpke.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref sk.public =
          high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref D.agreementAlgorithmInst k.public ⦄ := by
  rw [hg.pair]
  simp only [bind_ok, low.generic.zeroise.ZeroableRef.new, high.hpke.PrivateKey.new,
    core.mem.manually_drop.ManuallyDrop.new, Std.uncurry_apply_pair,
    WP.spec_ok, true_and]
  cases hg <;> rfl

/-- A bind that ends in `Ok(Encap::Dh(key?.into(), self))`. -/
local macro "box_public" : tactic => `(tactic| (
  congr 1; funext r
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, boxedPublic,
    high.agreement.X25519.Insts.RindHighHpkeDhGroupPrivateKeyArrayU832ArrayU832ArrayU832.public,
    high.agreement.EcdhP256.Insts.RindHighHpkeDhGroupPrivateKeyPointPublicKey65ArrayU832ArrayU832.public,
    high.agreement.EcdhP384.Insts.RindHighHpkeDhGroupPrivateKeyPointPublicKey97ArrayU848ArrayU848.public,
    high.agreement.EcdhP521.Insts.RindHighHpkeDhGroupPrivateKeyPointPublicKey133ArrayU866ArrayU866.public,
    low.generic.zeroise.ZeroableRef.new, bind_ok, core.convert.FromSame.from, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]))

/-- Past `recipient_length` and `recipient_hybrid`, a recipient key is accepted
exactly when agreement accepts it. -/
theorem recipient_parse (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (hd : d.group = g)
    (b : Slice U8) (hn : b.len = d.public_len)
    (canonical : d.candidate_mask.isSome → b.val.head? ≠ some 6#u8 ∧ b.val.head? ≠ some 7#u8) :
    high.hpke.DhKem.parse d b = (do
      let r ← high.agreement.PublicKey.new D.agreementAlgorithmInst b
      ok (boxedPublic pub d r)) := by
  by_cases hm : d.candidate_mask.isSome
  · obtain ⟨h6, h7⟩ := canonical hm
    simp only [high.hpke.DhKem.parse, hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      core.option.Option.is_some, hm, core.slice.Slice.first, bind_ok]
    cases hh : b.val.head? with
    | none => cases hg <;> rw [hd] <;> dsimp only <;> box_public
    | some t =>
      dsimp only
      split
      · exact absurd hh h6
      · exact absurd hh h7
      · cases hg <;> rw [hd] <;> dsimp only <;> box_public
  · simp only [high.hpke.DhKem.parse, hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      core.option.Option.is_some, hm]
    cases hg <;> rw [hd] <;> dsimp only <;> box_public

/-- `EncapsulatedKey::parse_dh` keeps the bytes the agreement accepts. -/
theorem OnGroup.parse_dh (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (hd : d.group = g) (b : Slice U8) :
    high.hpke.EncapsulatedKey.parse_dh d b = (do
      let r ← high.agreement.PublicKey.new D.agreementAlgorithmInst b
      ok (match r with
        | .Ok _ => core.result.Result.Ok b
        | .Err e => .Err e)) := by
  unfold high.hpke.EncapsulatedKey.parse_dh
  cases hg <;> rw [hd] <;> dsimp only <;> congr 1 <;> funext r <;>
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, high.hpke.Enc.new, core.convert.IntoFrom.into,
      BoxSlice.Insts.CoreConvertFromShared0Slice.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem OnGroup.decapsulate (hg : OnGroup g D hold pub) (d : high.hpke.DhKem)
    (k : high.agreement.PrivateKey C Sk Pk Sh Sc) (pk : high.hpke.PublicKey) :
    high.hpke.PrivateKey.decapsulate ⟨.Dh (hold k) d, pk⟩ wire =
      high.hpke.decapsulate_dh D.agreementAlgorithmInst pk.kem d k wire := by
  cases hg <;> simp [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref,
    high.hpke.PublicKey.impl.kem, low.generic.zeroise.ZeroableRef.get]

private theorem OnGroup.encapsulate (hg : OnGroup g D hold pub) (d : high.hpke.DhKem)
    (peer : high.agreement.PublicKey C Sk Pk Sh Sc) :
    high.hpke.PublicKey.encapsulate ⟨kem, .Dh (pub peer) d⟩ = (do
      let r ← high.agreement.PrivateKey.generate D.agreementAlgorithmInst
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val => high.hpke.encapsulate_dh D.agreementAlgorithmInst kem d peer val
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (high.hpke.EncapsulatedKey × high.hpke.SharedSecret) (core.convert.FromSame error.Error) residual) := by
  cases hg <;> simp only [high.hpke.PublicKey.encapsulate, high.hpke.PublicKey.impl.kem,
    low.generic.zeroise.ZeroableRef.get, bind_ok] <;> congr 1 <;> funext r <;>
    cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

/-- Decapsulation runs agreement on the parsed key. The transcript uses the
original bytes, including the prefix and original coordinate count. A key the
agreement refuses, or a refused agreement, is the error. -/
theorem dh_decap_result (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (k : high.agreement.PrivateKey C Sk Pk Sh Sc) (pk : high.hpke.PublicKey) :
    (∀ (peer : high.agreement.PublicKey C Sk Pk Sh Sc) (secret : high.agreement.SharedSecret C Sk Pk Sh Sc)
        (raw : Slice U8),
      high.agreement.PublicKey.new D.agreementAlgorithmInst wire = ok (.Ok peer) →
      high.agreement.PrivateKey.agree D.agreementAlgorithmInst k peer = ok (.Ok secret) →
      high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref D.agreementAlgorithmInst secret = ok raw →
      raw.length ≤ 2 ^ 56 → wire.length ≤ 2 ^ 56 →
      high.hpke.PrivateKey.decapsulate ⟨.Dh (hold k) d, pk⟩ wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf pk.kem
          (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) pk.kem.id.val (bv raw.val)
            (bv wire.val ++ bv (publicBytes (pub k.public)).val)) sh ⦄) ∧
    (∀ e, high.agreement.PublicKey.new D.agreementAlgorithmInst wire = ok (.Err e) →
      high.hpke.PrivateKey.decapsulate ⟨.Dh (hold k) d, pk⟩ wire = ok (.Err e)) ∧
    (∀ (peer : high.agreement.PublicKey C Sk Pk Sh Sc) e,
      high.agreement.PublicKey.new D.agreementAlgorithmInst wire = ok (.Ok peer) →
      high.agreement.PrivateKey.agree D.agreementAlgorithmInst k peer = ok (.Err e) →
      high.hpke.PrivateKey.decapsulate ⟨.Dh (hold k) d, pk⟩ wire = ok (.Err e)) := by
  rw [hg.decapsulate]
  refine ⟨?_, ?_, ?_⟩
  · intro peer secret raw hp ha hs hraw hw
    simp only [high.hpke.decapsulate_dh, hp, ha, hs, hg.public_bytes, high.agreement.PrivateKey.public_key,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (shared_secret_dh_spec _ hr _ _ _ _ hraw hw
      ((publicBytes_length _).trans (by decide)))
    exact fun sh h => (WP.spec_ok _).mpr ⟨sh, rfl, h⟩
  · intro e hp
    simp [high.hpke.decapsulate_dh, hp, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · intro peer e hp ha
    simp [high.hpke.decapsulate_dh, hp, ha, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Encapsulation agrees on a fresh key and hashes both encodings. A failed
draw, or a refused agreement, is the error. -/
theorem dh_encap_result (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (peer : high.agreement.PublicKey C Sk Pk Sh Sc) :
    (∀ (k : high.agreement.PrivateKey C Sk Pk Sh Sc) (secret : high.agreement.SharedSecret C Sk Pk Sh Sc)
        (raw : Slice U8),
      high.agreement.PrivateKey.generate D.agreementAlgorithmInst = ok (.Ok k) →
      high.agreement.PrivateKey.agree D.agreementAlgorithmInst k peer = ok (.Ok secret) →
      high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref D.agreementAlgorithmInst secret = ok raw →
      raw.length ≤ 2 ^ 56 →
      high.hpke.PublicKey.encapsulate ⟨kem, .Dh (pub peer) d⟩ ⦃ r =>
        ∃ sh, r = .Ok (⟨kem, publicBytes (pub k.public)⟩, sh) ∧ SharedSecretOf kem
          (extractAndExpand (hmacOf d.kdf) (tagLen d.kdf) kem.id.val (bv raw.val)
            (bv (publicBytes (pub k.public)).val ++ bv (publicBytes (pub peer)).val)) sh ⦄) ∧
    (∀ e, high.agreement.PrivateKey.generate D.agreementAlgorithmInst = ok (.Err e) →
      high.hpke.PublicKey.encapsulate ⟨kem, .Dh (pub peer) d⟩ = ok (.Err e)) ∧
    (∀ (k : high.agreement.PrivateKey C Sk Pk Sh Sc) e,
      high.agreement.PrivateKey.generate D.agreementAlgorithmInst = ok (.Ok k) →
      high.agreement.PrivateKey.agree D.agreementAlgorithmInst k peer = ok (.Err e) →
      high.hpke.PublicKey.encapsulate ⟨kem, .Dh (pub peer) d⟩ = ok (.Err e)) := by
  rw [hg.encapsulate]
  refine ⟨?_, ?_, ?_⟩
  · intro k secret raw hk ha hs hraw
    simp only [hk, high.hpke.encapsulate_dh, ha, hs, hg.public_bytes, high.agreement.PrivateKey.public_key,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (shared_secret_dh_spec _ hr _ _ _ _ hraw
      ((publicBytes_length _).trans (by decide)) ((publicBytes_length _).trans (by decide)))
    intro sh h
    simp only [high.hpke.Enc.new, core.convert.IntoFrom.into, high.hpke.EncapsulatedKey.new,
      low.generic.zeroise.ZeroableRef.new, BoxSlice.Insts.CoreConvertFromShared0Slice.from,
      bind_ok, WP.spec_ok]
    exact ⟨sh, rfl, h⟩
  · intro e hk
    simp [hk, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · intro k e hk ha
    simp [hk, high.hpke.encapsulate_dh, ha, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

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
  simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref,
    high.hpke.PublicKey.impl.kem, low.generic.zeroise.ZeroableRef.get, bind_ok]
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
  simp only [high.hpke.PrivateKey.to_bytes, he,
    core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref, bind_ok]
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
def ScalarOf (k : high.hpke.DhPrivate) (b : List U8) : Prop :=
  match k with
  | .X25519 x => b.length = 32 ∧ leNat b = wordsNat x.private.val
  | .P256 x => b.length = 32 ∧ beNat b = wordsNat x.private.scalar.val
  | .P384 x => b.length = 48 ∧ beNat b = wordsNat x.private.scalar.val
  | .P521 x => b.length = 66 ∧ beNat b = P521.scNat x.private.scalar

def HpkeScalar (k : high.hpke.DhPrivate) : Prop :=
  match k with
  | .P521 x => P521.scNat x.private.scalar < n521
  | _ => True

theorem scalar_bytes (hg : OnGroup g D hold pub) (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_secret_held = ok ()) (k : high.agreement.PrivateKey C Sk Pk Sh Sc)
    (hk : HpkeScalar (hold k)) :
    high.agreement.PrivateKey.to_scalar D.agreementAlgorithmInst k ⦃ s =>
      high.agreement.Scalar.Insts.CoreConvertAsRefSliceU8.as_ref D.agreementAlgorithmInst s ⦃ b =>
        b.length ≤ 66 ∧ ScalarOf (hold k) b.val ⦄ ⦄ := by
  obtain ⟨_, he⟩ := he
  simp only [high.agreement.PrivateKey.to_scalar, he, held, bind_ok]
  cases hg
  · apply WP.spec_bind (u64x4_to_le_spec k.private)
    exact fun s hs => (WP.spec_ok _).mpr ((WP.spec_ok _).mpr ⟨by simp [Slice.length], by simp [ScalarOf, hs]⟩)
  · apply WP.spec_bind (P256.u64x4_to_be_spec k.private.scalar)
    exact fun s hs => (WP.spec_ok _).mpr ((WP.spec_ok _).mpr ⟨by simp [Slice.length], by simp [ScalarOf, hs]⟩)
  · apply WP.spec_bind (P384.u64x6_to_be_spec k.private.scalar)
    exact fun s hs => (WP.spec_ok _).mpr ((WP.spec_ok _).mpr ⟨by simp [Slice.length], by simp [ScalarOf, hs]⟩)
  · apply WP.spec_bind (P521.scalar_as_bytes_spec k.private.scalar hk)
    exact fun s hs => (WP.spec_ok _).mpr ((WP.spec_ok _).mpr ⟨by simp [Slice.length], by simp [ScalarOf, hs]⟩)

private theorem OnGroup.to_bytes (hg : OnGroup g D hold pub) (d : high.hpke.DhKem)
    (k : high.agreement.PrivateKey C Sk Pk Sh Sc) (pk : high.hpke.PublicKey) :
    high.hpke.PrivateKey.to_bytes ⟨.Dh (hold k) d, pk⟩ = (do
      let _ ← low.entry.Entry.new_secret
      let s ← high.agreement.PrivateKey.to_scalar D.agreementAlgorithmInst k
      let b ← high.agreement.Scalar.Insts.CoreConvertAsRefSliceU8.as_ref D.agreementAlgorithmInst s
      high.hpke.PrivateKeyBytes.new b) := by
  simp only [high.hpke.PrivateKey.to_bytes, core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref, bind_ok]
  cases hg <;> rfl

theorem dh_private (hg : OnGroup g D hold pub) (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_secret_held = ok ()) (k : high.agreement.PrivateKey C Sk Pk Sh Sc)
    (hk : HpkeScalar (hold k)) (d : high.hpke.DhKem) (pk : high.hpke.PublicKey) :
    high.hpke.PrivateKey.to_bytes ⟨.Dh (hold k) d, pk⟩ ⦃ out => Encodes (ScalarOf (hold k)) out ⦄ := by
  obtain ⟨e, hentry⟩ := he
  simp only [hg.to_bytes, hentry, bind_ok, high.hpke.PrivateKeyBytes.new]
  apply WP.spec_bind (scalar_bytes hg ⟨e, hentry⟩ held k hk)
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
    s.aead.cipher.keyBytes

def firstNonce (s : high.hpke.Suite) (k : high.hpke.Kem) (ss info : List Byte) :=
  computeNonce (scheduleBaseNonce (hmacOf s.kdf.hkdf) (tagLen s.kdf.hkdf) (suiteId s k) ss info 12)
    (U64.bv 0#u64)

theorem first_seal (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (s : high.hpke.Sender) (h : Ready suite kem ss (bv info.val) holds s.sealing s.exporter)
    (aad : Slice U8) (buf : alloc.vec.Vec U8) (room : buf.length + 16 ≤ Usize.max)
    {encrypt : List Byte → List Byte → List Byte → List Byte → List Byte × List Byte}
    {decrypt : List Byte → List Byte → List Byte → List Byte → List Byte → List Byte × Bool}
    {limit : Nat → Prop}
    (hc : ∀ key k, holds key k → Cipher key buf.length (fun len => aad.length < 2 ^ 63 ∧ Seals aad len) k
      (encrypt key) (decrypt key) limit)
    [Decidable (limit aad.length)] :
    high.hpke.Sender.seal_in_place_append_tag VecAsMut VecExtend s aad buf ⦃ r =>
      if limit aad.length then r = (.Err .WrongLength, s, buf)
      else ∃ next : U64, next.val = 1 ∧ r.1 = .Ok () ∧
        r.2.1 = {s with sealing := {s.sealing with seq := next}} ∧
        r.2.2.length = buf.length + 16 ∧
        (bv (r.2.2.val.take buf.length), bv (r.2.2.val.drop buf.length)) =
          encrypt (firstKey suite kem ss (bv info.val)) (firstNonce suite kem ss (bv info.val))
            (bv aad.val) (bv buf.val) ⦄ := by
  obtain ⟨hk, hn, hz, _⟩ := h
  have hzero : (0#u64).val = 0 := rfl
  simpa only [hz, hn, hzero, show 0 < 2^64 - 1 by decide, ↓reduceIte, Nat.zero_add, firstKey, firstNonce, suiteId]
    using sender_seal_spec he s _ aad buf room (hc _ _ hk)

theorem first_open (he : ∃ e, low.entry.Entry.new_secret = ok e) (held : Held)
    (s : high.hpke.Recipient) (h : Ready suite kem ss (bv info.val) holds s.sealing s.exporter)
    (aad buf : Slice U8) {encrypt : List Byte → List Byte → List Byte → List Byte → List Byte × List Byte}
    {decrypt : List Byte → List Byte → List Byte → List Byte → List Byte → List Byte × Bool}
    {limit : Nat → Prop}
    (hc : ∀ key k, holds key k → Cipher key (buf.length - 16) (fun len => aad.length < 2 ^ 63 ∧ Opens aad len) k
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
  have hop := recipient_open_spec he held s _ aad buf (hc _ _ hk)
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
def LoadsScalar (alg : high.agreement.Algorithm C Sk Pk Sh Sc) (n order : Nat)
    (holds : Nat → high.agreement.PrivateKey C Sk Pk Sh Sc → Prop) : Prop :=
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
    (alg : high.agreement.Algorithm C Sk Pk Sh Sc) (holds : Nat → high.agreement.PrivateKey C Sk Pk Sh Sc → Prop)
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
    (alg : high.agreement.Algorithm C Sk Pk Sh Sc) (holds : Nat → high.agreement.PrivateKey C Sk Pk Sh Sc → Prop)
    (load : LoadsScalar alg n.val order holds) :
    high.hpke.derive_nist alg l k 0#u8 n mask ⦃ r =>
      match (List.range 256).findSome? (candidate (hmacOf a) (tagLen a) id n.val order prk) with
      | some sk => ∃ key, r = .Ok key ∧ holds (scalarValue sk) key
      | none => r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  rw [List.range_eq_range']
  exact derive_nist_from_spec a hr id order l hl prk k hk n hn mask hm alg holds load 255 0#u8 rfl

/-- `derive_dh` extracts the pseudorandom key, then derives on its group. -/
private theorem OnGroup.derive_dh (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (hd : d.group = g)
    (ikm : Slice U8) :
    high.hpke.DhKem.derive_dh d kem ikm = (do
      let labels ← high.hpke.Labels.for_kem kem d.kdf
      let s ← lift (Array.to_slice (Std.Array.empty U8))
      let s1 ← lift (Array.to_slice (Array.make 7#usize [100#u8, 107#u8, 112#u8, 95#u8, 112#u8, 114#u8, 107#u8]))
      let prk ← high.hpke.Labels.extract_prk labels s s1 ikm
      high.hpke.DhKem.derive_on D d labels prk) := by
  unfold high.hpke.DhKem.derive_dh
  cases hg <;> rw [hd]

/-- DeriveKeyPair returns the matching agreement keys or exhausts all 256 counters. -/
def Derived (d : high.hpke.DhKem) (hold : high.agreement.PrivateKey C Sk Pk Sh Sc → high.hpke.DhPrivate)
    (pub : high.agreement.PublicKey C Sk Pk Sh Sc → high.hpke.DhPublic)
    (holds : Nat → high.agreement.PrivateKey C Sk Pk Sh Sc → Prop) (expected : Option (List Byte))
    (r : core.result.Result (high.hpke.Decap × high.hpke.Encap) error.Error) : Prop :=
  match expected with
  | none => r = .Err (.KeyRejected .ScalarOutOfRange)
  | some sk => ∃ key, r = .Ok (.Dh (hold key) d, .Dh (pub key.public) d) ∧ holds (scalarValue sk) key

/-- RFC 9180 §7.1.3 for the NIST DHKEMs, including rejection and exhaustion. -/
theorem dh_derive_nist (hg : OnGroup g D hold pub) (d : high.hpke.DhKem) (hd : d.group = g)
    (hr : RunsHmac d.kdf) (hn : d.scalar_len.val ≤ 66)
    (hm : d.candidate_mask = some (if kem.id.val == 18 then 1#u8 else 255#u8))
    (order : Nat) (holds : Nat → high.agreement.PrivateKey C Sk Pk Sh Sc → Prop)
    (load : LoadsScalar D.agreementAlgorithmInst d.scalar_len.val order holds)
    (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d hold pub holds (deriveNist (hmacOf d.kdf) (tagLen d.kdf) kem.id.val d.scalar_len.val
        order (bv ikm.val)) r ⦄ := by
  rw [hg.derive_dh d hd]
  apply WP.spec_bind (labels_kem_spec kem d.kdf)
  intro l hl
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_extract_prk_spec _ hr _ l hl _ _ ikm (by simp [Slice.length])
    (by simp [Slice.length]) hi)
  intro k hk
  rw [high.hpke.DhKem.derive_on, hm]
  dsimp only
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
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hg.pair, Std.uncurry_apply_pair, WP.spec_ok]
    exact ⟨key, rfl, hkey⟩
  · rename_i he
    subst r
    rw [he]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- DHKEM(P-256) derives the RFC scalar and its matching public key. -/
theorem dh_derive_p256 (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (h : Runs) (hvg : RunsP256) (hd : d.group = .P256)
    (hn : d.scalar_len.val = 32) (hm : d.candidate_mask = some 255#u8)
    (hid : kem.id.val = 16) (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d .P256 .P256 p256Key (deriveNist (hmacOf d.kdf) (tagLen d.kdf) 16 32 n256 (bv ikm.val)) r ⦄ := by
  have load : LoadsScalar p256Algorithm d.scalar_len.val n256 p256Key := by
    rw [hn]
    exact p256_from_scalar h hvg
  simpa only [hid, hn] using dh_derive_nist (kem := kem) .p256 d hd hr (by omega)
    (by rw [hid, hm]; rfl) n256 p256Key load ikm hi

/-- DHKEM(P-384) derives the RFC scalar and its matching public key. -/
theorem dh_derive_p384 (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (h : Runs) (hvg384 : RunsP384) (hd : d.group = .P384)
    (hn : d.scalar_len.val = 48) (hm : d.candidate_mask = some 255#u8)
    (hid : kem.id.val = 17) (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d .P384 .P384 p384Key (deriveNist (hmacOf d.kdf) (tagLen d.kdf) 17 48 n384 (bv ikm.val)) r ⦄ := by
  have load : LoadsScalar p384Algorithm d.scalar_len.val n384 p384Key := by
    rw [hn]
    exact p384_from_scalar h hvg384
  simpa only [hid, hn] using dh_derive_nist (kem := kem) .p384 d hd hr (by omega)
    (by rw [hid, hm]; rfl) n384 p384Key load ikm hi

/-- DHKEM(P-521) derives the RFC scalar and its matching public key. -/
theorem dh_derive_p521 (d : high.hpke.DhKem) (hr : RunsHmac d.kdf)
    (h : Runs) (hd : d.group = .P521)
    (hn : d.scalar_len.val = 66) (hm : d.candidate_mask = some 1#u8)
    (hid : kem.id.val = 18) (ikm : Slice U8) (hi : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      Derived d .P521 .P521 p521Key (deriveNist (hmacOf d.kdf) (tagLen d.kdf) 18 66 n521 (bv ikm.val)) r ⦄ := by
  have load : LoadsScalar p521Algorithm d.scalar_len.val n521 p521Key := by
    rw [hn]
    exact p521_from_scalar h
  simpa only [hid, hn] using dh_derive_nist (kem := kem) .p521 d hd hr (by omega)
    (by rw [hid, hm]; rfl) n521 p521Key load ikm hi

/-- With no candidate mask, `derive_on` takes the first 32 bytes of
the expansion. These fit in the scalar buffer and X25519 accepts them all. -/
private theorem derive_on_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (d : high.hpke.DhKem) (hr : RunsHmac d.kdf) (h : Runs) (hi : CurveIfma o)
    (hn : d.scalar_len.val = 32) (hm : d.candidate_mask = none) (ht : tagLen d.kdf = 32)
    (l : high.hpke.Labels) (hl : LabelsOf d.kdf (kemSuiteId 32) l)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf d.kdf prk k) :
    high.hpke.DhKem.derive_on x25519Group d l k ⦃ r =>
      ∃ key, r = .Ok (.Dh (.X25519 key) d, .Dh (.X25519 key.public) d) ∧
        x25519Key o (leNat (ofBv (labeledExpand (hmacOf d.kdf) 32 (kemSuiteId 32) prk (ascii ['s','k']) [] 32))) key ⦄ := by
  rw [high.hpke.DhKem.derive_on, hm]
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_expand_scalar_spec _ hr _ l hl _ k hk _ _ d.scalar_len 255#u8
    (by simp [Slice.length]) (by simp [Slice.length]) (by omega))
  intro bytes hv
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs, hsl⟩
  apply WP.spec_bind (x25519_from_scalar h hi s)
  intro r hr'
  rw [ite_eq_left (by omega)] at hr'
  obtain ⟨key, rfl, hkey⟩ := hr'
  have he : bv s.val = bv (bytes.val.take d.scalar_len.val) := by
    rw [hs]; simp [List.slice, Array.val_to_slice]
  have heq : bv s.val = labeledExpand (hmacOf d.kdf) 32 (kemSuiteId 32) prk (ascii ['s','k']) [] 32 := by
    rw [he, hv]
    refine (full_mask _).trans ?_
    simp only [ht, hn]
    rfl
  rw [← heq, ofBv_bv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, OnGroup.x25519.pair, Std.uncurry_apply_pair,
    WP.spec_ok]
  exact ⟨key, rfl, hkey⟩

/-- RFC 9180 §7.1.3 for X25519 loads all 32 expanded bytes without rejection. -/
theorem dh_derive_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (d : high.hpke.DhKem) (hr : RunsHmac d.kdf) (h : Runs) (hi : CurveIfma o)
    (hd : d.group = .X25519)
    (hn : d.scalar_len.val = 32) (hm : d.candidate_mask = none)
    (hid : kem.id.val = 32) (ht : tagLen d.kdf = 32)
    (ikm : Slice U8) (hlen : ikm.length ≤ 2 ^ 56) :
    high.hpke.DhKem.derive_dh d kem ikm ⦃ r =>
      ∃ key, r = .Ok (.Dh (.X25519 key) d, .Dh (.X25519 key.public) d) ∧
        x25519Key o (leNat (ofBv (deriveX25519 (hmacOf d.kdf) (bv ikm.val)))) key ⦄ := by
  rw [OnGroup.x25519.derive_dh d hd]
  apply WP.spec_bind (labels_kem_spec kem d.kdf)
  intro l hl
  simp only [lift, bind_ok]
  apply WP.spec_bind (labels_extract_prk_spec _ hr _ l hl _ _ ikm (by simp [Slice.length])
    (by simp [Slice.length]) hlen)
  intro k hk
  rw [hid] at hl hk
  exact derive_on_x25519 d hr h hi hn hm ht l hl _ k hk

/-!
# Agreement SPKI

`agreement::PublicKey::from_spki`, by hand over DER's own translation of the
reader. NIST accepts both RFC 5480 algorithm identifiers.

```rust
    fn decode_spki(_: Internal, der: &[u8]) -> Result<&[u8], Error> {
        spki::decode(der, &[&asn1::oid::id_X25519], None)
    }

            fn decode_spki(_: Internal, der: &[u8]) -> Result<&[u8], Error> {
                spki::decode(
                    der,
                    &[&asn1::oid::id_ecPublicKey, &asn1::oid::id_ecDH],
                    Some(asn1::Any::ObjectId(<$curve_type>::oid())),
                )
            }

    pub fn from_spki(der: &[u8]) -> Result<Self, Error> {
        Self::new(A::decode_spki(Internal(()), der)?)
    }

```
-/

/-- `agreement::PublicKey::from_spki` with the algorithm's SPKI parameters,
absent for X25519 and the named curve's OID for NIST. -/
def high.agreement.PublicKey.from_spki (a : high.agreement.Algorithm C Sk Pk Sh Sc)
    (curve : Option rind.der.high.asn1.ObjectId) (der : Slice U8) :=
  match curve with
  | none => spkiThen (Array.make 1#usize [rind.der.x25519Oid]).to_slice none
      (high.agreement.PublicKey.new a) der
  | some oid => spkiThen (Array.make 2#usize [rind.der.ecPublicKeyOid, rind.der.ecDHOid]).to_slice
      (some (.ObjectId oid)) (high.agreement.PublicKey.new a) der

theorem agreement_spki_panic_free (h : Runs) (held : Held) (der : Slice U8) :
    PanicFree (high.agreement.PublicKey.from_spki x25519Algorithm none der) ∧
    PanicFree (high.agreement.PublicKey.from_spki p256Algorithm (some rind.der.prime256v1Oid) der) ∧
    PanicFree (high.agreement.PublicKey.from_spki p384Algorithm (some rind.der.secp384r1Oid) der) ∧
    PanicFree (high.agreement.PublicKey.from_spki p521Algorithm (some rind.der.secp521r1Oid) der) :=
  ⟨spkiThen_safe _ _ _ _ fun b => .of_spec (x25519_public_key_new h b),
    spkiThen_safe _ _ _ _ fun b => .of_spec (p256_public_key_new h held b),
    spkiThen_safe _ _ _ _ fun b => .of_spec (p384_public_key_new h b),
    spkiThen_safe _ _ _ _ fun b => .of_spec (p521_public_key_new h b)⟩

end rind.x86_64.setup
