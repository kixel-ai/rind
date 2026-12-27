module
public import Rind.PanicFree
public import Rind.X86_64.HpkeConstructors
@[expose] public section

/-!
# HPKE hostile inputs

The two parsers lift the selected KEM's contract. Decapsulation takes the
key invariant, but no ciphertext-length or sampler-termination hypothesis.
Recipient setup propagates rejection and divergence as well as success.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.hpke rind.vale
open rind.x86_64.setup rind.x86_64.kdf rind.x86_64.curves rind.x86_64.mlkem

namespace rind.x86_64.setup

theorem recipient_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e) (k : high.hpke.Kdf)
    (sk : high.hpke.PrivateKey) (wire info : Slice U8) :
    (∀ (aead : high.hpke.Aead) {kem : high.hpke.Kem} {ss : List Byte}
        {holds : List Byte → kdf.aead.Key → Prop},
      RunsHmac k.hkdf → HpkeAead aead.algorithm holds → info.length ≤ 2 ^ 56 →
      high.hpke.PrivateKey.decapsulate sk wire ⦃ r =>
        ∃ sh, r = .Ok sh ∧ SharedSecretOf kem ss sh ⦄ →
      PanicFree (high.hpke.Recipient.new ⟨k, aead⟩ sk wire info) ∧
      PanicFree (high.hpke.Exporter.recipient k sk wire info)) ∧
    (∀ (aead : high.hpke.Aead) (e : error.Error),
      high.hpke.PrivateKey.decapsulate sk wire = ok (.Err e) →
      PanicFree (high.hpke.Recipient.new ⟨k, aead⟩ sk wire info) ∧
      PanicFree (high.hpke.Exporter.recipient k sk wire info)) ∧
    (∀ (aead : high.hpke.Aead),
      high.hpke.PrivateKey.decapsulate sk wire ⦃ _ => False ⦄div →
      PanicFree (high.hpke.Recipient.new ⟨k, aead⟩ sk wire info) ∧
      PanicFree (high.hpke.Exporter.recipient k sk wire info)) := by
  obtain ⟨base, exportOnly, reject, diverge⟩ := recipient_result he k sk wire info
  refine ⟨fun a _ _ _ hr ha hi hk =>
    ⟨.of_spec (base a hr ha hi hk), .of_spec (exportOnly hr hi hk)⟩, ?_, ?_⟩
  · intro a e hk
    obtain ⟨hb, hx⟩ := reject a e hk
    rw [hb, hx]
    exact ⟨fun _ => by simp, fun _ => by simp⟩
  · intro a hk
    obtain ⟨hb, hx⟩ := diverge a hk
    exact ⟨.of_dspec hb, .of_dspec hx⟩

end rind.x86_64.setup

namespace rind.x86_64.constructors

variable {kem : high.hpke.Kem} {b : Slice U8}

/-- The input to the key schedule comes from a real decapsulation. Both
public setup calls are covered for every wire value, including failures to
parse it and divergent rejection sampling. -/
def RecipientSafe (sk : high.hpke.PrivateKey) (wire : Slice U8) : Prop :=
  PanicFree (high.hpke.PrivateKey.decapsulate sk wire) ∧
  ∀ (k : high.hpke.Kdf) (a : high.hpke.Aead) (info : Slice U8) {holds : List Byte → kdf.aead.Key → Prop},
    RunsHmac k.hkdf → HpkeAead a.algorithm holds → info.length ≤ 2 ^ 56 →
    PanicFree (high.hpke.Recipient.new ⟨k, a⟩ sk wire info) ∧
    PanicFree (high.hpke.Exporter.recipient k sk wire info)

private theorem setup_ok {sk : high.hpke.PrivateKey} {sh : high.hpke.SharedSecret} {ss : List Byte}
    (h : Runs) (hr : high.hpke.PrivateKey.decapsulate sk b = ok (.Ok sh)) (hs : SharedSecretOf kem ss sh) :
    RecipientSafe sk b := by
  refine ⟨by rw [hr]; intro e; simp, ?_⟩
  intro k a info holds hk ha hi
  exact (recipient_panic_free h.1 k sk b info).1 a (kem := kem) (ss := ss) hk ha hi
    (by rw [hr, WP.spec_ok]; exact ⟨sh, rfl, hs⟩)

private theorem setup_err {sk : high.hpke.PrivateKey} {e : error.Error} (h : Runs)
    (hr : high.hpke.PrivateKey.decapsulate sk b = ok (.Err e)) : RecipientSafe sk b := by
  refine ⟨by rw [hr]; intro e; simp, ?_⟩
  intro k a info _ _ _ _
  exact (recipient_panic_free h.1 k sk b info).2.1 a e hr

private theorem setup_div {sk : high.hpke.PrivateKey} (h : Runs)
    (hd : high.hpke.PrivateKey.decapsulate sk b ⦃ _ => False ⦄div) : RecipientSafe sk b := by
  refine ⟨.of_dspec hd, ?_⟩
  intro k a info _ _ _ _
  exact (recipient_panic_free h.1 k sk b info).2.2 a hd

section Agreement

variable {d : high.hpke.DhKem} {k : DhKey} {n : Nat} {pub : List U8 → Prop}
  {ag : List U8 → DhResult → Prop}

private theorem public_parse_total (h : Runs) (held : Held) (a : high.agreement.Algorithm) (b : Slice U8) :
    high.agreement.PublicKey.new a b ⦃ _ => True ⦄ := by
  rcases a with ⟨_ | _ | _ | _⟩
  · have hp := x25519_parse h b
    unfold high.agreement.X25519 at hp
    exact WP.spec_mono hp fun _ _ => trivial
  · have hp := p256_parse h held b
    unfold high.agreement.ECDH_P256 at hp
    exact WP.spec_mono hp fun _ _ => trivial
  · have hp := p384_parse h b
    unfold high.agreement.ECDH_P384 at hp
    exact WP.spec_mono hp fun _ _ => trivial
  · have hp := p521_parse h b
    unfold high.agreement.ECDH_P521 at hp
    exact WP.spec_mono hp fun _ _ => trivial

theorem parse_dh_panic_free (h : Runs) (held : Held) (ht : table kem.kind = dh d) :
    PanicFree (high.hpke.PublicKey.new kem b) := by
  obtain ⟨r, hr, _⟩ := returned (public_parse_total h held d.agreement b)
  apply PanicFree.of_spec (parse (kem := kem) (P := fun _ => True) ?_)
  rw [ht]
  change high.hpke.DhKem.parse d b ⦃ _ => True ⦄
  cases r <;> simp only [high.hpke.DhKem.parse, core.slice.Slice.first, hr, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, low.generic.zeroise.ZeroableRef.new,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_tc_ok]
  all_goals repeat' split
  all_goals simp

theorem load_x25519_panic_free {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}
    (h : Runs) (hc : CurveIfma o) (hk : high.hpke.DHKEM_X25519_HKDF_SHA256 = ok kem) :
    PanicFree (high.hpke.PrivateKey.from_bytes kem b) :=
  .of_spec (load_x25519 h hc hk)

theorem load_nist_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (ht : table kem.kind = dh d) (order : Nat) (holds : Nat → DhKey → Prop)
    (load : LoadsScalar d.agreement d.scalar_len.val order holds) :
    PanicFree (high.hpke.PrivateKey.from_bytes kem b) :=
  .of_spec (load_nist he ht order holds load)

private theorem parsed_bound {peer : DhPublic} (hp : Parsed d b (.Ok peer)) : b.length ≤ 2 ^ 56 := by
  by_contra hn
  simp only [Slice.length] at hn ⊢
  unfold Parsed at hp
  cases he : b.val with
  | nil => simp [he] at hn
  | cons t xs =>
    rw [he, List.length_cons] at hn
    have long : 133 < xs.length := by omega
    simp only [he, Slice.length] at hp
    cases ha : d.agreement.id <;> simp [ha, P256.sec1Outcome, P384.sec1Outcome, P521.sec1Outcome,
      P256.x962Outcome, P384.x962Outcome, P521.x962Outcome, P256Decompress.decompress,
      P384Decompress.decompress, P521.decompress, show xs.length ≠ 32 by omega,
      show xs.length ≠ 48 by omega, show xs.length ≠ 66 by omega,
      show xs.length ≠ 64 by omega, show xs.length ≠ 96 by omega, show xs.length ≠ 132 by omega,
      show xs.length ≠ 31 by omega, show xs.length ≠ 55 by omega] at hp

theorem decap_dh_panic_free (h : Runs) (held : Held) (hr : RunsHmac d.kdf)
    (key : Key d k n pub ag) (pk : high.hpke.PublicKey) :
    RecipientSafe ⟨.Dh k d, pk⟩ b := by
  by_cases hl : b.length ≤ 2 ^ 56
  · obtain ⟨r, he, p, _, hp⟩ := returned (decap_dh h held hr key pk hl)
    rcases p with peer | e
    · obtain ⟨u, own, _, _, _, a, _, ha⟩ := hp
      rcases a with s | e
      · obtain ⟨sh, rfl, hs⟩ := ha
        exact setup_ok h he hs
      · subst r; exact setup_err h he
    · subst r; exact setup_err h he
  obtain ⟨p, hp, hv, _⟩ := returned (key.parse h held b)
  rcases p with peer | e
  · exact (hl (parsed_bound hv)).elim
  · apply setup_err (e := e) h
    simp only [high.hpke.PrivateKey.decapsulate, high.hpke.PrivateKey.kem, high.hpke.PublicKey.impl.kem,
      low.generic.zeroise.ZeroableRef.get, bind_ok, hp, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

end Agreement

open Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem
open MlKemCoding MlKemLayout MlKemSample MlKemKem MlKemDecapKey MlKemApi
open scoped Spec.Notations

variable {recipient : high.hpke.Decap}

theorem mlkem_keys_panic_free (h : Runs) (hs : Simd) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (ps : ParameterSet) (hvgKey : VgKeyPairChecks ps) (hvgProbe : VgEncapsChecks ps)
    {sk : MlKemApi.DecapsulationKey ps → high.hpke.Decap}
    {pk : MlKemApi.EncapsulationKey ps → high.hpke.Encap}
    (ht : table kem.kind = pq (inst ps) sk pk) :
    PanicFree (high.hpke.PublicKey.new kem b) ∧ PanicFree (high.hpke.PrivateKey.from_bytes kem b) := by
  constructor
  · obtain ⟨ret, diverge⟩ := encapsulation_key_new_fips h hs h3 hmcdt ps hvgProbe b
    refine Classical.byContradiction fun hp => hp (.of_spec (parse_pq ht (ret ?_)))
    intro vg hl key
    by_contra hn
    exact hp (.of_dspec (parse_pq_div ht (diverge vg hl key hn)))
  · obtain ⟨ret, diverge⟩ := from_seed_fips h hs h3 hmcdt ps hvgKey hvgProbe b
    refine Classical.byContradiction fun hp => hp (.of_spec (load_pq h.1 ht (ret ?_)))
    intro seed he
    by_contra hn
    exact hp (.of_dspec (load_pq_div h.1 ht (diverge seed he hn)))

theorem mlkem_decap_panic_free (h : Runs) (hs : Simd) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (ps : ParameterSet) (hvgKey : VgKeyPairChecks ps)
    (sk : MlKemApi.DecapsulationKey ps) (handle : PrivateHandle (inst ps) sk recipient)
    (pub : high.hpke.PublicKey) (D : 𝔹 (768 * k ps + 96)) (hk : KeyHolds ps sk D) :
    RecipientSafe ⟨recipient, pub⟩ b := by
  by_cases hl : b.length = 32 * (dᵤ ps * k ps + dᵥ ps)
  · obtain ⟨ret, diverge⟩ := mlkem_decap_result (b := b) h hs h3 hmcdt ps hvgKey sk handle pub D hk hl
    by_contra hp
    have halts := ret (by
      intro hd hu
      by_contra hn
      exact hp (setup_div h (diverge hd hu hn)))
    obtain ⟨_, he, sh, ss, rfl, _, hs⟩ := returned halts
    exact hp (setup_ok h he hs)
  · obtain ⟨_, he, rfl⟩ := returned (mlkem_bad_length ps sk handle pub hl)
    exact setup_err h he

open XWingApi rind.spec.xwing
open XWing (KeyAs)

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

theorem xwing_keys_panic_free (h : Runs) (h3 : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hc : CurveIfma o)
    (hvgKey : VgKeyPairChecks .ML_KEM_768) (hvgProbe : VgEncapsChecks .ML_KEM_768)
    (hk : kem.kind = .XWing) :
    PanicFree (high.hpke.PublicKey.new kem b) ∧ PanicFree (high.hpke.PrivateKey.from_bytes kem b) := by
  have ht : table kem.kind = pq XWing.inst (.XWing <| some ·) (.XWing <| some ·) := by rw [hk]; rfl
  constructor
  · obtain ⟨ret, diverge⟩ := XWingApi.parse_encapsulation_key h h3 hmcdt hvgProbe b
    refine Classical.byContradiction fun hp => hp (.of_spec (parse_pq ht (ret ?_)))
    intro vg hl key
    by_contra hn
    exact hp (.of_dspec (parse_pq_div ht (diverge vg hl key hn)))
  · obtain ⟨ret, diverge⟩ := XWingApi.from_seed h h3 hmcdt hvgKey hvgProbe hc b
    refine Classical.byContradiction fun hp => hp (.of_spec (load_pq h.1 ht (ret ?_)))
    intro hl
    by_contra hn
    exact hp (.of_dspec (load_pq_div h.1 ht (diverge hl hn)))

theorem xwing_decap_panic_free (h : Runs) (h3 : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g) (hc : CurveIfmaLadder o)
    (hvgKey : VgKeyPairChecks .ML_KEM_768) (sk : XWing.DecapsulationKey)
    (pub : high.hpke.PublicKey) (seed : Std.Array U8 32#usize)
    (hk : KeyAs DecapAs EkAs (cpuX25519Base o) sk seed) :
    RecipientSafe ⟨.XWing (some sk), pub⟩ b := by
  by_cases hl : b.length = 1120
  · obtain ⟨_, he, sh, rfl, hs⟩ := returned (xwing_decap h h3 hmcdt hc hvgKey sk pub seed hk hl)
    exact setup_ok h he hs
  · obtain ⟨_, he, rfl⟩ := returned (xwing_bad_length sk pub hl)
    exact setup_err h he

end rind.x86_64.constructors

namespace rind.x86_64.kdf

theorem recipient_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (held : low.entry.Entry.assert_held = ok ())
    (s : high.hpke.Recipient) (key : List Byte) (aad buf : Slice U8) {enc dec limit}
    (hc : Cipher key s.sealing.key (buf.length - 16) (fun len => aad.length < 2 ^ 63 ∧ Opens aad len) enc dec limit)
    [Decidable (limit aad.length)] :
    PanicFree (high.hpke.Recipient.open_in_place s aad buf) :=
  .of_spec (recipient_open_spec he held s key aad buf hc)

end rind.x86_64.kdf
