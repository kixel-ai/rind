module
public import Rind.X86_64.EcdsaPublicKey
public import Rind.X86_64.DerDecode
public import Rind.X86_64.P256Agree
public import Rind.X86_64.P384
public import Rind.X86_64.P521
public import Rind.X86_64.X25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curve25519 rind.x86_64.nist rind.x86_64.curves

/-!
# The agreement API's peer keys, from their bytes to the secret

`PublicKey::new` reaches each curve's parser through `Algorithm`'s
`parse_public`, a function pointer Aeneas cannot translate, and its NIST
parsers read the point through `sec1::uncompressed`, which takes one, so this
file models them by hand. `admin/prove` fails unless this quote is still that
Rust, so a change to it is a change to this model:

```rust
        fn $public_key(algorithm: &'static Algorithm, bytes: &[u8]) -> Result<PublicKey, Error> {
            let mut decompressed = [0; $curve::PublicKey::BYTES];
            let point =
                sec1::uncompressed(bytes, $curve::PublicKey::decompress, &mut decompressed)?;
            let parsed = $curve::PublicKey::from_x962_uncompressed(point)?;
            Ok(PublicKey::from_encoding(
                algorithm,
                point,
                Point::$variant(parsed),
            ))
        }

nist_curve!(p256, P256, curve::P256, p256_public_key);

nist_curve!(p384, P384, curve::P384, p384_public_key);

nist_curve!(p521, P521, curve::P521, p521_public_key);

    pub fn new(algorithm: &'static Algorithm, bytes: &[u8]) -> Result<Self, Error> {
        (algorithm.parse_public)(algorithm, bytes)
    }

    pub fn from_spki(algorithm: &'static Algorithm, der: &[u8]) -> Result<Self, Error> {
        let ec = [&asn1::oid::id_ecPublicKey, &asn1::oid::id_ecDH];
        let curve = |oid: asn1::ObjectId| Some(asn1::Any::ObjectId(oid));
        let key = match algorithm.id {
            AlgorithmId::X25519 => spki::decode(der, &[&asn1::oid::id_X25519], None),
            AlgorithmId::X448 => spki::decode(der, &[&asn1::oid::id_X448], None),
            AlgorithmId::EcdhP256 => spki::decode(der, &ec, curve(curve::P256::oid())),
            AlgorithmId::EcdhP384 => spki::decode(der, &ec, curve(curve::P384::oid())),
            AlgorithmId::EcdhP521 => spki::decode(der, &ec, curve(curve::P521::oid())),
        }?;
        Self::new(algorithm, key)
    }

```

`Rind.X86_64.Dispatch` gives the statics' `parse_public`, which this model
names `Algorithm.parse_public`: `p256_public_key`, `p384_public_key`, and
`p521_public_key` for the NIST curves, and `x25519_public_key` for X25519,
which `Rind.X86_64.X25519` models and quotes. The model departs from the Rust
in four ways, and adds no axiom:

- `nistPublicKey` is the macro's `$public_key`, over the curve's
  `decompress`, buffer length (`PublicKey::BYTES`: 65, 97, 133), parser,
  and `Point` variant; `sec1::uncompressed` is `Rind.X86_64.EcdsaDispatch`'s
  model, which hands back the buffer it may write.
- X448's parser is opaque: no theorem here is about it.
- `spki::decode` is `Rind.Der`'s, through `DerLink.lean`'s error
  conversion, and the object identifiers it is given are written as their
  DER bytes, since the translations hold no `id_ecDH`, `id_X25519`, or
  `id_X448`. No theorem depends on them: each holds for whatever key
  `spki::decode` returns.
- `?` is a `match`, since each error it passes on is already an `Error`.

Drops are not modelled, as everywhere in the translation.

`p256_public_key_new`, `p384_public_key_new`, and `p521_public_key_new`
state what `PublicKey::new` gives for each X9.62 form, as
`Rind.X86_64.EcdsaPublicKey`'s `sec1Outcome` states for ECDSA: a key holding
the point, on the curve, that the agreement theorems take, whose bytes are
that point uncompressed. `p256_new_agree`, `p256_from_spki_agree`, and their
P-384 and P-521 twins compose them with `p256_agree`, `p384_agree`, and
`p521_agree`, so a peer key read from untrusted bytes agrees as those state.
`x25519_public_key_new`, `x25519_new_agree`, and `x25519_from_spki_agree` do
the same for X25519, through `Rind.X86_64.X25519`'s `x25519_parse_agree`.
-/

noncomputable section

namespace rind.x86_64

/-! ## The model -/

/-- `nist_curve!`'s `$public_key`, for the curve whose `decompress`,
`PublicKey::BYTES`, parser, and `Point` variant these are. -/
def high.agreement.nistPublicKey {Pk : Type}
    (decompress : Slice Std.U8 → Slice Std.U8 →
      Result ((core.result.Result (Slice Std.U8) error.Error) × Slice Std.U8))
    (len : Usize) (parse : Slice Std.U8 → Result (core.result.Result Pk error.Error))
    (variant : Pk → high.agreement.Point) (algorithm : high.agreement.Algorithm)
    (bytes : Slice Std.U8) : Result (core.result.Result high.agreement.PublicKey error.Error) := do
  let (u, _) ← high.sec1.uncompressed bytes decompress (Array.to_slice (Array.repeat len 0#u8))
  match u with
  | .Err e => ok (.Err e)
  | .Ok point =>
    let r ← parse point
    match r with
    | .Err e => ok (.Err e)
    | .Ok parsed =>
      let pk ← high.agreement.PublicKey.from_encoding algorithm point (variant parsed)
      ok (.Ok pk)

/-- `p256_public_key`. -/
def high.agreement.p256_public_key :
    high.agreement.Algorithm → Slice Std.U8 →
      Result (core.result.Result high.agreement.PublicKey error.Error) :=
  high.agreement.nistPublicKey mid.p256.PublicKey.decompress 65#usize
    mid.p256.PublicKey.from_x962_uncompressed .P256

/-- `p384_public_key`. -/
def high.agreement.p384_public_key :
    high.agreement.Algorithm → Slice Std.U8 →
      Result (core.result.Result high.agreement.PublicKey error.Error) :=
  high.agreement.nistPublicKey mid.p384.PublicKey.decompress 97#usize
    mid.p384.PublicKey.from_x962_uncompressed .P384

/-- `p521_public_key`. -/
def high.agreement.p521_public_key :
    high.agreement.Algorithm → Slice Std.U8 →
      Result (core.result.Result high.agreement.PublicKey error.Error) :=
  high.agreement.nistPublicKey mid.p521.PublicKey.decompress 133#usize
    mid.p521.PublicKey.from_x962_uncompressed .P521

/-- Opaque boundary for X448's parser, which no theorem here is about. -/
opaque high.agreement.x448_public_key : high.agreement.Algorithm → Slice Std.U8 →
    Result (core.result.Result high.agreement.PublicKey error.Error) :=
  fun _ _ => fail .panic

/-- An `Algorithm`'s `parse_public`, given the static itself, as
`PublicKey::new` passes it. -/
def high.agreement.Algorithm.parse_public (algorithm : high.agreement.Algorithm) :
    Slice Std.U8 → Result (core.result.Result high.agreement.PublicKey error.Error) :=
  match algorithm with
  | .X25519 => high.agreement.x25519_public_key algorithm
  | .X448 => high.agreement.x448_public_key algorithm
  | .ECDH_P256 => high.agreement.p256_public_key algorithm
  | .ECDH_P384 => high.agreement.p384_public_key algorithm
  | .ECDH_P521 => high.agreement.p521_public_key algorithm

/-- `PublicKey::new`. -/
def high.agreement.PublicKey.new (algorithm : high.agreement.Algorithm) (bytes : Slice Std.U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) :=
  algorithm.parse_public bytes

/-- `id-ecDH`, 1.3.132.1.12. -/
def high.agreement.ecdhOid : rind.der.high.asn1.ObjectId :=
  rind.der.mkOid [0x2b#u8, 0x81#u8, 0x04#u8, 0x01#u8, 0x0c#u8]

/-- `id-X25519`, 1.3.101.110. -/
def high.agreement.x25519Oid : rind.der.high.asn1.ObjectId := rind.der.mkOid [0x2b#u8, 0x65#u8, 0x6e#u8]

/-- `id-X448`, 1.3.101.111. -/
def high.agreement.x448Oid : rind.der.high.asn1.ObjectId := rind.der.mkOid [0x2b#u8, 0x65#u8, 0x6f#u8]

/-- The algorithm identifiers and parameters `from_spki` asks `spki::decode`
for: `ec` and the curve for a NIST curve. -/
def high.agreement.spkiAlgorithm :
    high.agreement.Algorithm → List rind.der.high.asn1.ObjectId × Option rind.der.high.asn1.Any
  | .X25519 => ([high.agreement.x25519Oid], none)
  | .X448 => ([high.agreement.x448Oid], none)
  | .ECDH_P256 => ([rind.der.ecPublicKeyOid, high.agreement.ecdhOid], some (.ObjectId rind.der.prime256v1Oid))
  | .ECDH_P384 => ([rind.der.ecPublicKeyOid, high.agreement.ecdhOid], some (.ObjectId rind.der.secp384r1Oid))
  | .ECDH_P521 => ([rind.der.ecPublicKeyOid, high.agreement.ecdhOid], some (.ObjectId rind.der.secp521r1Oid))

theorem high.agreement.spkiAlgorithm_length (algorithm : high.agreement.Algorithm) :
    (high.agreement.spkiAlgorithm algorithm).1.length ≤ Usize.max := by
  cases algorithm <;> simp [high.agreement.spkiAlgorithm] <;> scalar_tac

/-- `PublicKey::from_spki`. -/
def high.agreement.PublicKey.from_spki (algorithm : high.agreement.Algorithm) (der : Slice Std.U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) := do
  let r ← rind.der.high.spki.decode der
    (Slice.from (high.agreement.spkiAlgorithm algorithm).1 (high.agreement.spkiAlgorithm_length algorithm))
    (high.agreement.spkiAlgorithm algorithm).2
  match r with
  | .Err e => ok (.Err (errOfDer e))
  | .Ok key => high.agreement.PublicKey.new algorithm key

/-! ## What the theorems state -/

/-- `peer` holds the P-256 point `Q`, as `p256_agree` takes it, and its bytes
are `Q` X9.62 uncompressed. -/
def p256Parsed (Q : nist.Point) (peer : high.agreement.PublicKey) : Prop :=
  P256.p256Peer peer Q ∧ high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b =>
    b.length = 65 ∧ b.val.head? = some 4#u8 ∧ Q = some (x962Coords b.val) ⦄

/-- `peer` holds the P-384 point `Q`, as `p384_agree` takes it, and its bytes
are `Q` X9.62 uncompressed. -/
def p384Parsed (Q : nist.Point) (peer : high.agreement.PublicKey) : Prop :=
  p384Peer peer Q ∧ high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b =>
    b.length = 97 ∧ b.val.head? = some 4#u8 ∧ Q = some (p384Coords b.val) ⦄

/-- `peer` holds the P-521 point `Q`, as `p521_agree` takes it, and its bytes
are `Q` X9.62 uncompressed. -/
def p521Parsed (Q : nist.Point) (peer : high.agreement.PublicKey) : Prop :=
  p521Peer peer Q ∧ high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b =>
    b.length = 133 ∧ b.val.head? = some 4#u8 ∧ Q = some (p521Coords b.val) ⦄

/-! ## The proofs -/

/-- What `nist_curve!`'s `$public_key` makes of an uncompressed point, given
its curve parser's theorem. -/
theorem nist_public_key_tail {Pk : Type} (parse : Slice U8 → Result (core.result.Result Pk error.Error))
    (variant : Pk → high.agreement.Point) (algorithm : high.agreement.Algorithm) (n : Nat) (hn : n ≤ 133)
    (onCurve : List U8 → Prop) [DecidablePred onCurve] (holds : List U8 → Pk → Prop)
    (good : List U8 → high.agreement.PublicKey → Prop)
    (hparse : ∀ u : Slice U8, parse u ⦃ r =>
      match u.val.head? with
      | none => r = .Err (.KeyRejected .WrongLength)
      | some b0 =>
        if b0 = 4#u8 then
          if u.length = n then
            if onCurve u.val then ∃ pk, r = .Ok pk ∧ holds u.val pk
            else r = .Err (.KeyRejected .NotOnCurve)
          else r = .Err (.KeyRejected .WrongLength)
        else r = .Err (.KeyRejected .Compressed) ⦄)
    (hgood : ∀ (u : List U8) (pk : Pk) (peer : high.agreement.PublicKey), u.head? = some 4#u8 →
      u.length = n → onCurve u → holds u pk → peer.point = variant pk →
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b => b.val = u ⦄ →
      good u peer)
    (u : Slice U8) :
    (do
      let r ← parse u
      match r with
      | .Err e => ok (.Err e)
      | .Ok parsed =>
        let pk ← high.agreement.PublicKey.from_encoding algorithm u (variant parsed)
        ok (.Ok pk) : Result (core.result.Result high.agreement.PublicKey error.Error)) ⦃ r =>
      match u.val.head? with
      | none => r = .Err (.KeyRejected .WrongLength)
      | some b0 =>
        if b0 = 4#u8 then
          if u.val.length = n then
            if onCurve u.val then ∃ a, r = .Ok a ∧ good u.val a
            else r = .Err (.KeyRejected .NotOnCurve)
          else r = .Err (.KeyRejected .WrongLength)
        else r = .Err (.KeyRejected .Compressed) ⦄ := by
  apply WP.spec_bind (hparse u)
  intro r hr
  have hlen : u.length = u.val.length := rfl
  rw [hlen] at hr
  rcases hb : u.val.head? with _ | b0 <;> simp only [hb] at hr ⊢
  · subst hr; simp
  · by_cases h4 : b0 = 4#u8 <;> simp only [h4, ↓reduceIte] at hr ⊢
    · by_cases hl : u.val.length = n <;> simp only [hl, ↓reduceIte] at hr ⊢
      · by_cases hon : onCurve u.val <;> simp only [hon, ↓reduceIte] at hr ⊢
        · obtain ⟨pk, rfl, hpk⟩ := hr
          simp only
          apply WP.spec_bind (from_encoding_spec algorithm u (variant pk) (by rw [hlen, hl]; exact hn))
          rintro peer ⟨hpt, has⟩
          simp only [WP.spec_ok]
          exact ⟨peer, rfl, hgood u.val pk peer (by rw [hb, h4]) hl hon hpk hpt has⟩
        · subst hr; simp
      · subst hr; simp
    · subst hr; simp

/-- `PublicKey::new` for `ECDH_P256`, for the X9.62 point `bytes` in any
form: refused as `P256.sec1Outcome` states, and otherwise a key holding the
point it names, which its bytes give uncompressed. -/
theorem p256_public_key_new (h : Runs) (hheld : Held) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P256 bytes ⦃ r =>
      P256.sec1Outcome bytes.val p256Parsed r ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.ECDH_P256 high.agreement.Algorithm.parse_public
    high.agreement.p256_public_key high.agreement.nistPublicKey
  apply P256.uncompressed_then_spec h hheld (Array.repeat 65#usize 0#u8).to_slice
    (by simp [Slice.length, Array.to_slice, Array.repeat])
  intro u
  apply WP.spec_mono (nist_public_key_tail mid.p256.PublicKey.from_x962_uncompressed .P256 _ 65 (by omega)
    (fun l => p256OnCurve (some (x962Coords l))) (fun l pk => p256Represents2 (some (x962Coords l)) (pairNat pk.point.xy.val))
    (fun l peer => p256Parsed (some (x962Coords l)) peer) (P256.public_from_x962_spec h) ?_ u)
  · intro r hr
    exact hr
  · intro l pk peer h4 hl hon hpk hpt has
    refine ⟨⟨pk, hpt, hon, hpk⟩, WP.spec_mono has fun b hbv => ?_⟩
    simp [Slice.length, hbv, hl, h4]

/-- `PublicKey::new` for `ECDH_P384`, as `p256_public_key_new` states for
P-256. -/
theorem p384_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P384 bytes ⦃ r =>
      P384.sec1Outcome bytes.val p384Parsed r ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.ECDH_P384 high.agreement.Algorithm.parse_public
    high.agreement.p384_public_key high.agreement.nistPublicKey
  apply P384.uncompressed_then_spec h (Array.repeat 97#usize 0#u8).to_slice
    (by simp [Slice.length, Array.to_slice, Array.repeat])
  intro u
  apply WP.spec_mono (nist_public_key_tail mid.p384.PublicKey.from_x962_uncompressed .P384 _ 97 (by omega)
    (fun l => p384OnCurve (some (p384Coords l))) (fun l pk => p384Represents2 (some (p384Coords l)) (pairNat6 pk.point.xy.val))
    (fun l peer => p384Parsed (some (p384Coords l)) peer) (P384.public_from_x962_spec h) ?_ u)
  · intro r hr
    exact hr
  · intro l pk peer h4 hl hon hpk hpt has
    refine ⟨⟨pk, hpt, hon, hpk⟩, WP.spec_mono has fun b hbv => ?_⟩
    simp [Slice.length, hbv, hl, h4]

/-- `PublicKey::new` for `ECDH_P521`, as `p256_public_key_new` states for
P-256. -/
theorem p521_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P521 bytes ⦃ r =>
      P521.sec1Outcome bytes.val p521Parsed r ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.ECDH_P521 high.agreement.Algorithm.parse_public
    high.agreement.p521_public_key high.agreement.nistPublicKey
  apply P521.uncompressed_then_spec h (Array.repeat 133#usize 0#u8).to_slice
    (by simp [Slice.length, Array.to_slice, Array.repeat])
  intro u
  apply WP.spec_mono (nist_public_key_tail mid.p521.PublicKey.from_x962_uncompressed .P521 _ 133 le_rfl
    (fun l => p521OnCurve (some (p521Coords l))) (fun l pk => p521Affine (some (p521Coords l)) pk.point.xy.val)
    (fun l peer => p521Parsed (some (p521Coords l)) peer) (P521.public_from_x962_spec h) ?_ u)
  · intro r hr
    exact hr
  · intro l pk peer h4 hl hon hpk hpt has
    refine ⟨⟨pk, hpt, hon, hpk⟩, WP.spec_mono has fun b hbv => ?_⟩
    simp [Slice.length, hbv, hl, h4]

/-- `PublicKey::from_spki` returns only keys `PublicKey::new` returns, so
each holds what `new`'s theorem states of every key it returns. -/
theorem from_spki_of {good : high.agreement.PublicKey → Prop} (algorithm : high.agreement.Algorithm)
    (hnew : ∀ key : Slice U8, high.agreement.PublicKey.new algorithm key ⦃ r =>
      ∀ peer, r = .Ok peer → good peer ⦄)
    (der : Slice U8) :
    high.agreement.PublicKey.from_spki algorithm der ⦃ r => ∀ peer, r = .Ok peer → good peer ⦄ := by
  unfold high.agreement.PublicKey.from_spki
  apply WP.spec_bind (rind.der.spki_decode_spec _ _ _)
  rintro (key | e) -
  · exact hnew key
  · simp

/-! ## A peer key from untrusted bytes, through agreement -/

/-- Every P-256 key `PublicKey::new` returns, from bytes in any X9.62 form,
holds a point, which its bytes give uncompressed, and a P-256 key agrees with
it as `p256_agree` states. -/
theorem p256_new_agree (h : Runs) (hvg : RunsP256) (hheld : Held) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.key.scalar.val < n256) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P256 bytes ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ Q, p256Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p256Agreement (wordsNat k.key.scalar.val) Q s ⦄ ⦄ :=
  WP.spec_mono (p256_public_key_new h hheld bytes) fun r hr peer hpeer => by
    subst hpeer
    obtain ⟨Q, hQ⟩ := P256.sec1Outcome_ok hr
    exact ⟨Q, hQ, p256_agree h hvg key k hk hd peer Q hQ.1⟩

/-- As `p256_new_agree`, for a key `PublicKey::from_spki` returns. -/
theorem p256_from_spki_agree (h : Runs) (hvg : RunsP256) (hheld : Held) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.key.scalar.val < n256) (der : Slice U8) :
    high.agreement.PublicKey.from_spki high.agreement.ECDH_P256 der ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ Q, p256Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p256Agreement (wordsNat k.key.scalar.val) Q s ⦄ ⦄ :=
  from_spki_of _ (p256_new_agree h hvg hheld key k hk hd) der

/-- Every P-384 key `PublicKey::new` returns, from bytes in any X9.62 form,
holds a point, which its bytes give uncompressed, and a P-384 key agrees with
it as `p384_agree` states. -/
theorem p384_new_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P384 bytes ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ Q, p384Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p384Agreement (wordsNat k.key.scalar.val) Q s ⦄ ⦄ :=
  WP.spec_mono (p384_public_key_new h bytes) fun r hr peer hpeer => by
    subst hpeer
    obtain ⟨Q, hQ⟩ := P384.sec1Outcome_ok hr
    exact ⟨Q, hQ, p384_agree h key k hk peer Q hQ.1⟩

/-- As `p384_new_agree`, for a key `PublicKey::from_spki` returns. -/
theorem p384_from_spki_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    (der : Slice U8) :
    high.agreement.PublicKey.from_spki high.agreement.ECDH_P384 der ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ Q, p384Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p384Agreement (wordsNat k.key.scalar.val) Q s ⦄ ⦄ :=
  from_spki_of _ (p384_new_agree h key k hk) der

/-- Every P-521 key `PublicKey::new` returns, from bytes in any X9.62 form,
holds a point, which its bytes give uncompressed, and a P-521 key agrees with
it as `p521_agree` states. -/
theorem p521_new_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P521 bytes ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ Q, p521Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p521Agreement (wordsNat k.key.scalar.val) Q s ⦄ ⦄ :=
  WP.spec_mono (p521_public_key_new h bytes) fun r hr peer hpeer => by
    subst hpeer
    obtain ⟨Q, hQ⟩ := P521.sec1Outcome_ok hr
    exact ⟨Q, hQ, p521_agree h key k hk peer Q hQ.1⟩

/-- As `p521_new_agree`, for a key `PublicKey::from_spki` returns. -/
theorem p521_from_spki_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (der : Slice U8) :
    high.agreement.PublicKey.from_spki high.agreement.ECDH_P521 der ⦃ r =>
      ∀ peer, r = .Ok peer → ∃ Q, p521Parsed Q peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s => p521Agreement (wordsNat k.key.scalar.val) Q s ⦄ ⦄ :=
  from_spki_of _ (p521_new_agree h key k hk) der

/-- `PublicKey::new` for `X25519`: refused unless `bytes` is 32 bytes, and
otherwise a key holding their little-endian value, as `x25519_agree` takes
it, whose bytes are `bytes`. -/
theorem x25519_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.X25519 bytes ⦃ r =>
      if bytes.length = 32 then ∃ peer, r = .Ok peer ∧ x25519Parsed (leNat bytes.val) peer
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.X25519 high.agreement.Algorithm.parse_public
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
  unfold high.agreement.PublicKey.new high.agreement.X25519 high.agreement.Algorithm.parse_public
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
