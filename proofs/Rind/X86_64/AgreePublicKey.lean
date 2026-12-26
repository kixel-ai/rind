module
public import Rind.X86_64.AgreementPublicKey
public import Rind.X86_64.EcdsaPanicFree
public import Rind.X86_64.NistAfp
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curves rind.x86_64.setup
open rind.x86_64.curve25519 rind.x86_64.nist

/-! Compose the shared agreement parser and SPKI decoder with cached-point agreement. -/

namespace rind.x86_64

abbrev p256Parsed := Normalized P256.p256Peer .ECDH_P256 65 (fun u => some (x962Coords u))

theorem p256_public_key_new (h : Runs) (held : Held) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P256 bytes ⦃ r =>
      P256.sec1Outcome bytes.val p256Parsed r ⦄ :=
  p256_parse h held bytes

abbrev p384Parsed := Normalized p384Peer .ECDH_P384 97 (fun u => some (p384Coords u))

theorem p384_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P384 bytes ⦃ r =>
      P384.sec1Outcome bytes.val p384Parsed r ⦄ :=
  p384_parse h bytes

abbrev p521Parsed := Normalized p521Peer .ECDH_P521 133 (fun u => some (p521Coords u))

theorem p521_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P521 bytes ⦃ r =>
      P521.sec1Outcome bytes.val p521Parsed r ⦄ :=
  p521_parse h bytes

/-- `PublicKey::from_spki` returns only keys `PublicKey::new` returns, so
each holds what `new`'s theorem states of every key it returns. -/
theorem from_spki_of {good : high.agreement.PublicKey → Prop} (algorithm : high.agreement.Algorithm)
    (hnew : ∀ key : Slice U8, high.agreement.PublicKey.new algorithm key ⦃ r =>
      ∀ peer, r = .Ok peer → good peer ⦄)
    (der : Slice U8) :
    high.agreement.PublicKey.from_spki algorithm der ⦃ r => ∀ peer, r = .Ok peer → good peer ⦄ := by
  cases algorithm <;> unfold high.agreement.PublicKey.from_spki spkiThen <;>
    apply WP.spec_bind (rind.der.spki_decode_spec _ _ _) <;> rintro (key | e) -
  all_goals first | exact hnew key | simp

/-! ## A peer key from untrusted bytes, through agreement -/

/-- `PublicKey::new` accepts and refuses a peer's bytes as `P256.sec1Outcome`
states. The key it returns holds the point they encode in any X9.62 form, and
a P-256 key agrees with that point as `p256_agree` states. -/
theorem p256_new_agree (h : Runs) (hvg : RunsP256) (hheld : Held) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.key.scalar.val < n256) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P256 bytes ⦃ r =>
      P256.sec1Outcome bytes.val (fun Q peer => p256Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p256Agreement (wordsNat k.key.scalar.val) Q s ⦄) r ⦄ :=
  WP.spec_mono (p256_public_key_new h hheld bytes) fun r hr =>
    P256.sec1Outcome_mono (fun Q peer hQ => ⟨hQ, p256_agree h hvg key k hk hd peer Q hQ.1⟩) hr

/-- Every P-256 key `PublicKey::from_spki` returns holds a point, and a P-256
key agrees with it as `p256_agree` states. -/
theorem p256_from_spki_agree (h : Runs) (hvg : RunsP256) (hheld : Held) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.key.scalar.val < n256) (der : Slice U8) :
    high.agreement.PublicKey.from_spki high.agreement.ECDH_P256 der ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ Q, p256Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p256Agreement (wordsNat k.key.scalar.val) Q s ⦄ ⦄ :=
  from_spki_of _ (fun bytes => WP.spec_mono (p256_new_agree h hvg hheld key k hk hd bytes) fun _ hr _ hpeer =>
    P256.sec1Outcome_ok (hpeer ▸ hr)) der

/-- `PublicKey::new` accepts and refuses a peer's bytes as `P384.sec1Outcome`
states. The key it returns holds the point they encode in any X9.62 form, and
a P-384 key agrees with that point as `p384_agree` states. -/
theorem p384_new_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    /- armv7: (hs : wordsNat k.key.scalar.val < n384) -/
    (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P384 bytes ⦃ r =>
      P384.sec1Outcome bytes.val (fun Q peer => p384Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p384Agreement (wordsNat k.key.scalar.val) Q s ⦄) r ⦄ :=
  WP.spec_mono (p384_public_key_new h bytes) fun r hr =>
    P384.sec1Outcome_mono (fun Q peer hQ => ⟨hQ, p384_agree h key k hk peer Q hQ.1 /- armv7: hs -/⟩) hr

/-- `PublicKey::new` on a peer's bytes, then `agree`, is the AFP's ECDH on
P-384: a secret is `ECDHprim`'s for the point the bytes hold, uncompressed,
compressed or hybrid, and either step refuses exactly the bytes that have none.
`NistAfp.p384_shared_iff_loads` says which of these secrets
`octets_to_point_nocomp` alone gives. -/
theorem p384_new_agree_afp (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    /- armv7: (hs : wordsNat k.key.scalar.val < n384) -/
    (bytes : Slice U8) :
    (do
      let peer ← high.agreement.PublicKey.new high.agreement.ECDH_P384 bytes
      match peer with
      | .Ok peer => high.agreement.PrivateKey.agree key peer
      | .Err e => ok (.Err e)) ⦃ r =>
      (∀ secret, r = .Ok secret → ∃ s, secret = .P384 s ∧
        NistAfp.SharedLoads afp.P384_p afp.P384_b (wordsNat k.key.scalar.val) bytes.val (beNat s.val)) ∧
      ((∃ e, r = .Err e) ↔
        ¬ ∃ z, NistAfp.SharedLoads afp.P384_p afp.P384_b (wordsNat k.key.scalar.val) bytes.val z) ⦄ := by
  apply WP.spec_bind (p384_public_key_new h bytes)
  rintro (peer | e) hr
  · obtain ⟨P, hP, hpeer⟩ := (NistAfp.p384_sec1Outcome_ok _ _ _).mp hr
    have hon : p384OnCurve (some P) := by
      obtain ⟨_, _, hon, _⟩ := hpeer.1
      exact hon
    exact WP.spec_mono (p384_agree h key k hk peer (some P) hpeer.1 /- armv7: hs -/) fun _ hs =>
      NistAfp.p384Agreement_loads _ hP hon hs
  · have hn := (NistAfp.p384_sec1Outcome_err _ _).mp ⟨e, hr⟩
    simp only [WP.spec_ok]
    exact ⟨fun _ h => (by cases h), fun _ ⟨_, P, hP, _⟩ => hn ⟨P, hP⟩, fun _ => ⟨e, rfl⟩⟩

/-- Every P-384 key `PublicKey::from_spki` returns holds a point, and a P-384
key agrees with it as `p384_agree` states. -/
theorem p384_from_spki_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    /- armv7: (hs : wordsNat k.key.scalar.val < n384) -/
    (der : Slice U8) :
    high.agreement.PublicKey.from_spki high.agreement.ECDH_P384 der ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ Q, p384Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p384Agreement (wordsNat k.key.scalar.val) Q s ⦄ ⦄ :=
  from_spki_of _ (fun bytes => WP.spec_mono (p384_new_agree h key k hk /- armv7: hs -/ bytes) fun _ hr _ hpeer =>
    P384.sec1Outcome_ok (hpeer ▸ hr)) der

/-- `PublicKey::new` accepts and refuses a peer's bytes as `P521.sec1Outcome`
states. The key it returns holds the point they encode in any X9.62 form, and
a P-521 key agrees with that point as `p521_agree` states. -/
theorem p521_new_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P521 bytes ⦃ r =>
      P521.sec1Outcome bytes.val (fun Q peer => p521Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p521Agreement (wordsNat k.key.scalar.val) Q s ⦄) r ⦄ :=
  WP.spec_mono (p521_public_key_new h bytes) fun r hr =>
    P521.sec1Outcome_mono (fun Q peer hQ => ⟨hQ, p521_agree h key k hk peer Q hQ.1⟩) hr

/-- `PublicKey::new` on a peer's bytes, then `agree`, is the AFP's ECDH on
P-521: a secret is `ECDHprim`'s for the point the bytes hold, uncompressed,
compressed or hybrid, and either step refuses exactly the bytes that have none.
`NistAfp.p521_shared_iff_loads` says which of these secrets
`octets_to_point_nocomp` alone gives. -/
theorem p521_new_agree_afp (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (bytes : Slice U8) :
    (do
      let peer ← high.agreement.PublicKey.new high.agreement.ECDH_P521 bytes
      match peer with
      | .Ok peer => high.agreement.PrivateKey.agree key peer
      | .Err e => ok (.Err e)) ⦃ r =>
      (∀ secret, r = .Ok secret → ∃ s, secret = .P521 s ∧
        NistAfp.SharedLoads afp.P521_p afp.P521_b (wordsNat k.key.scalar.val) bytes.val (beNat s.val)) ∧
      ((∃ e, r = .Err e) ↔
        ¬ ∃ z, NistAfp.SharedLoads afp.P521_p afp.P521_b (wordsNat k.key.scalar.val) bytes.val z) ⦄ := by
  apply WP.spec_bind (p521_public_key_new h bytes)
  rintro (peer | e) hr
  · obtain ⟨P, hP, hpeer⟩ := (NistAfp.p521_sec1Outcome_ok _ _ _).mp hr
    have hon : p521OnCurve (some P) := by
      obtain ⟨_, _, hon, _⟩ := hpeer.1
      exact hon
    exact WP.spec_mono (p521_agree h key k hk peer (some P) hpeer.1) fun _ hs =>
      NistAfp.p521Agreement_loads _ hP hon hs
  · have hn := (NistAfp.p521_sec1Outcome_err _ _).mp ⟨e, hr⟩
    simp only [WP.spec_ok]
    exact ⟨fun _ h => (by cases h), fun _ ⟨_, P, hP, _⟩ => hn ⟨P, hP⟩, fun _ => ⟨e, rfl⟩⟩

/-- Every P-521 key `PublicKey::from_spki` returns holds a point, and a P-521
key agrees with it as `p521_agree` states. -/
theorem p521_from_spki_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (der : Slice U8) :
    high.agreement.PublicKey.from_spki high.agreement.ECDH_P521 der ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ Q, p521Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p521Agreement (wordsNat k.key.scalar.val) Q s ⦄ ⦄ :=
  from_spki_of _ (fun bytes => WP.spec_mono (p521_new_agree h key k hk bytes) fun _ hr _ hpeer =>
    P521.sec1Outcome_ok (hpeer ▸ hr)) der

/-- `PublicKey::new` for `X25519`: refused unless `bytes` is 32 bytes, and
otherwise a key holding their little-endian value, as `x25519_agree` takes
it, whose bytes are `bytes`. -/
theorem x25519_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.X25519 bytes ⦃ r =>
      if bytes.length = 32 then ∃ peer, r = .Ok peer ∧ x25519Parsed (leNat bytes.val) peer
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.X25519
  exact x25519_parse_spec h _ bytes

/-- An X25519 key agrees with the key `PublicKey::new` reads from the peer's
bytes as `x25519_parse_agree` states: refused unless they are 32 bytes, and
otherwise RFC 7748's X25519 of this key's scalar and their little-endian
value, refused if that is zero. -/
theorem x25519_new_agree {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (h : Runs)
    (hi : CurveIfmaLadder o) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.X25519 bytes ⦃ r =>
      if bytes.length = 32 then ∃ peer, r = .Ok peer ∧ x25519Parsed (leNat bytes.val) peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s =>
          if cpuX25519 o (wordsNat k.key.val) (leNat bytes.val) = 0 then s = .Err (.KeyRejected .SmallOrder)
          else ∃ ss, s = .Ok (.X25519 ss) ∧ leNat ss.val = cpuX25519 o (wordsNat k.key.val) (leNat bytes.val) ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.X25519
  exact x25519_parse_agree h hi key k hk _ bytes

/-- As `x25519_new_agree`, for a key `PublicKey::from_spki` returns: it holds
the little-endian value of its 32 bytes, and agrees on it. -/
theorem x25519_from_spki_agree {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (h : Runs)
    (hi : CurveIfmaLadder o) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (der : Slice U8) :
    high.agreement.PublicKey.from_spki high.agreement.X25519 der ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ u, x25519Parsed u peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s =>
          if cpuX25519 o (wordsNat k.key.val) u = 0 then s = .Err (.KeyRejected .SmallOrder)
          else ∃ ss, s = .Ok (.X25519 ss) ∧ leNat ss.val = cpuX25519 o (wordsNat k.key.val) u ⦄ ⦄ :=
  from_spki_of _ (fun bytes => WP.spec_mono (x25519_new_agree h hi key k hk bytes) fun r hr peer hpeer => by
    subst hpeer
    by_cases hl : bytes.length = 32 <;> simp only [hl, ↓reduceIte] at hr
    · obtain ⟨peer', hpe, hp, ha⟩ := hr
      cases hpe
      exact ⟨_, hp, ha⟩
    · cases hr) der

end rind.x86_64

end
