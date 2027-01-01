module
public import Rind.X86_64.HpkeWitnesses
public import Rind.X86_64.Sha2Audit
public section

open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke
open rind.x86_64.setup rind.x86_64.kdf rind.x86_64.curves

/-!
# HPKE setup over SHA-2

`HpkeHacl` takes `RunsHmac` for the suite's KDF, which for an arbitrary
algorithm covers SHA-1's block functions (`Sha1Blocks`) and VG's joint key setup
(`RunsHmacVg`). HPKE registers no KDF over SHA-1, and `hmacVg` proves the key
setup. These are the same theorems for the KDFs HPKE has, which assume only that
the entry checks pass and that each CPU dispatch picks a path.
-/

namespace rind.x86_64.sha2
open rind.haclHpke (suite deserializePublicKey)
open rind.x86_64.constructors (publicBytes DhKey DhPublic)
open rind.x86_64.HpkeHacl

/-- Each of HPKE's KDFs runs on SHA-2. -/
theorem runsKdf (kdf : KdfId) (h256 : Sha256Blocks) (h512 : RunsSha512) : RunsHmac (kdfAlgorithm kdf) :=
  runsHmac (by cases kdf <;> simp [kdfAlgorithm]) h256 h512

variable (kdf : KdfId) (aead : AeadId) {a : high.hpke.Aead} {holds : List Byte → high.hpke.AeadKey → Prop}

/-- `Sender::new` for DHKEM(X25519, HKDF-SHA256) is `setupBaseS` of the scalar it
drew. -/
theorem sender_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (ha : rustAead aead = some a) (kem : high.hpke.Kem) (hid : kem.id.val = 32) (h : Runs)
    (h256 : Sha256Blocks) (h512 : RunsSha512) (hk : HpkeAead a.cipher holds)
    (hc : CurveIfmaLadder o) (d : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hf : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (d, out))
    (peer : DhPublic) (b : Slice U8) (hp : publicBytes peer ⦃ p => p = b ⦄) (hl : b.length = 32)
    (info : Slice U8) (hi : info.length ≤ 2 ^ 56) :
    high.hpke.Sender.new ⟨rustKdf kdf, a⟩ ⟨kem, .Dh peer constructors.x25519⟩ info ⦃ r =>
      match (generalizing := false) d with
      | .Err _ => r = core.result.Result.Err error.Error.RngFailed
      | .Ok _ => ∃ k own, x25519Key o (leNat out.val) k ∧ publicBytes k.public = ok own ∧
        SenderSetup .x25519 kdf aead kem holds k own (senderOf .x25519 kdf aead (bv out.val)
          (deserializePublicKey (suite .x25519 kdf aead) (bv b.val)) (bv info.val)) r ⦄ :=
  HpkeHacl.sender_x25519 ha kem hid h (runsKdf .hkdfSha256 h256 h512) (runsKdf kdf h256 h512) hk hc d out hf
    peer b hp hl info hi

/-- `Recipient::new` for DHKEM(X25519, HKDF-SHA256) is `setupBaseR`. -/
theorem recipient_x25519 {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (ha : rustAead aead = some a) (h : Runs) (held : Held)
    (h256 : Sha256Blocks) (h512 : RunsSha512) (hk : HpkeAead a.cipher holds)
    (hc : CurveIfmaLadder o) (k : DhKey) (sk : List U8) (hkey : x25519Key o (leNat sk) k)
    (pk : high.hpke.PublicKey) (hid : pk.kem.id.val = 32) (b : Slice U8) (hl : b.length = 32)
    (info : Slice U8) (hi : info.length ≤ 2 ^ 56) :
    high.hpke.Recipient.new ⟨rustKdf kdf, a⟩ ⟨.Dh k constructors.x25519, pk⟩ ⟨pk.kem, b⟩ info ⦃ r =>
      RecipientSetup .x25519 kdf aead holds (recipientOf .x25519 kdf aead (bv b.val) (bv sk) (bv info.val)) r ⦄ :=
  HpkeHacl.recipient_x25519 ha h held (runsKdf .hkdfSha256 h256 h512) (runsKdf kdf h256 h512) hk hc k sk hkey
    pk hid b hl info hi

end rind.x86_64.sha2

namespace rind.x86_64.witness.hpke

theorem sha2Sender (h : Runs) (h2 : Sha256Checks) (h5 : RunsSha512) (hc : NoCurveIfma) (ha : NoAvxIfma)
    (hf : getrandom.Returns 32#usize) : hypotheses_of% sha2.sender_x25519 := by
  obtain ⟨kdf, aead, _, _, o, hr, kem, hid, _, _, _, hk, hl, d, out, hg, peer, b, hp, hb, info, hi, _⟩ :=
    sender_x25519 h h2 hc ha hf
  exact ⟨kdf, aead, _, _, o, hr, kem, hid, h, sha256Blocks h2, h5, hk, hl, d, out, hg, peer, b, hp, hb, info, hi, trivial⟩

theorem sha2Recipient (h : Runs) (hh : Held) (h2 : Sha256Checks) (h5 : RunsSha512) (hc : NoCurveIfma) (ha : NoAvxIfma) :
    hypotheses_of% sha2.recipient_x25519 := by
  obtain ⟨kdf, aead, _, _, o, hr, _, _, _, _, hk, hl, k, sk, hkey, pk, hid, b, hb, info, hi, _⟩ :=
    recipient_x25519 h hh h2 hc ha
  exact ⟨kdf, aead, _, _, o, hr, h, hh, sha256Blocks h2, h5, hk, hl, k, sk, hkey, pk, hid, b, hb, info, hi, trivial⟩

end rind.x86_64.witness.hpke
