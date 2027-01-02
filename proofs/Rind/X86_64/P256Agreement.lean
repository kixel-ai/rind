module
public import Rind.X86_64.P256
public import Rind.X86_64.Curves.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-! The agreement API for P-256, `agreement::PrivateKey<EcdhP256>`, over the curve proof. -/

namespace rind.x86_64

/-- `impl Algorithm for EcdhP256`, which the API's generic functions call. -/
abbrev p256Algorithm :=
  high.agreement.EcdhP256.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey65ArrayU832ArrayU832

/-- `impl NistCurve for EcdhP256`, which adds SEC 1 loading. -/
abbrev p256NistCurve :=
  high.agreement.EcdhP256.Insts.RindHighAgreementNistCurvePrivateKeyPointPublicKey65ArrayU832ArrayU832

/-- `agreement::PrivateKey<EcdhP256>`. -/
abbrev P256PrivateKey := high.agreement.PrivateKey high.agreement.EcdhP256 mid.p256.PrivateKey
  (high.agreement.Point mid.p256.PublicKey 65#usize) (Std.Array U8 32#usize) (Std.Array U8 32#usize)

/-- `agreement::PublicKey<EcdhP256>`: a validated point and its encoding. -/
abbrev P256PublicKey := high.agreement.PublicKey high.agreement.EcdhP256 mid.p256.PrivateKey
  (high.agreement.Point mid.p256.PublicKey 65#usize) (Std.Array U8 32#usize) (Std.Array U8 32#usize)

/-- `key` holds `P`, a finite point on the curve, and its X9.62 uncompressed
encoding. -/
def p256Peer (P : nist.Point) (key : P256PublicKey) : Prop :=
  p256OnCurve P ∧ p256Represents2 P (pairNat key.point.point.xy.val) ∧
    key.encoded.val.head? = some 4#u8 ∧ some (x962Coords key.encoded.val) = P

/-- P-256 ECDH's outcome, for scalar `k` and the peer's point `P`: the
x-coordinate of `k` times that point, or a fault unless that is a finite
point on the curve. -/
def p256Agreement (k : Nat) (P : nist.Point) (r : core.result.Result (Std.Array U8 32#usize) error.Error) :
    Prop :=
  match p256Pow P k with
  | some (x, y) =>
    if p256OnCurve (some (x, y)) then ∃ s, r = .Ok s ∧ beNat s.val = x else r = .Err .Fault
  | none => r = .Err .Fault

/-- `key` is a P-256 key whose scalar is `d`, holding its public key: `d` times
the generator. -/
def p256Key (d : Nat) (key : P256PrivateKey) : Prop :=
  wordsNat key.«private».scalar.val = d ∧ p256Peer (p256Pow p256G d) key.«public»

/-- P-256 key generation's outcome, given what the system source's first draw
returns: refused if it failed, and otherwise a `p256Key` whose scalar is the first draw, read big-endian,
if that is in [1, n). If not, up to 63 redraws follow, whose bytes the
model of the source does not give, so this claims only that any key is a
`p256Key` of a scalar in [1, n). -/
def p256Keygen (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (key : core.result.Result P256PrivateKey error.Error) : Prop :=
  match r with
  | .Err _ => key = .Err .RngFailed
  | .Ok _ =>
    if 0 < beNat out.val ∧ beNat out.val < n256 then
      ∃ key', key = .Ok key' ∧ p256Key (beNat out.val) key'
    else key = .Err .RngFailed ∨ ∃ d key', (0 < d ∧ d < n256) ∧ key = .Ok key' ∧ p256Key d key'

/-- The encoding a key holds is X9.62's. -/
theorem p256Peer.encoded {d : Nat} {key : P256PublicKey} (hkey : p256Peer (p256Pow p256G d) key) :
    p256PublicKey d key.encoded.val :=
  ⟨by simp, hkey.2.2.1, hkey.2.2.2.symm⟩

/-! ## `impl Algorithm for EcdhP256` -/

namespace P256

/-- A validated point, as `agreement::PublicKey` keeps it. -/
theorem point_spec (h : Runs) (pk : mid.p256.PublicKey) (P : nist.Point) (hc : p256OnCurve P)
    (hrep : p256Represents2 P (pairNat pk.point.xy.val)) :
    high.agreement.p256_point pk ⦃ key => p256Peer P key ⦄ := by
  rcases P with _ | ⟨x, y⟩
  · exact absurd hrep.2.2 (by simp)
  unfold high.agreement.p256_point
  step with public_as_bytes_spec h pk x y hrep as ⟨b, h4, hb⟩
  exact ⟨hc, hrep, h4, congrArg some hb⟩

/-- The public key of a scalar in [1, n). -/
theorem agree_public_key_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.PrivateKey)
    (hk0 : 0 < wordsNat k.scalar.val) (hk : wordsNat k.scalar.val < n256) :
    p256Algorithm.public_key () k ⦃ key => p256Peer (p256Pow p256G (wordsNat k.scalar.val)) key ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := g_mult _ hk0 hk
  simp only [high.agreement.EcdhP256.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey65ArrayU832ArrayU832.public_key]
  step with public_key_spec h hvg k hk x y hq hc as ⟨pk, hpk⟩
  rw [hq]
  exact point_spec h pk _ hc hpk

/-- `PrivateKey::from_private` keeps the public key of the scalar it is given. -/
theorem from_private_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.PrivateKey) (d : Nat)
    (hk : wordsNat k.scalar.val = d) (hd : 0 < d ∧ d < n256) :
    high.agreement.PrivateKey.from_private p256Algorithm k ⦃ key => p256Key d key ⦄ := by
  subst hk
  unfold high.agreement.PrivateKey.from_private high.agreement.PrivateKey.from_pair
  step with agree_public_key_spec h hvg k hd.1 hd.2 as ⟨pk, hpk⟩
  exact ⟨rfl, hpk⟩

theorem load_scalar_spec (h : Runs) (b : Slice U8) :
    p256Algorithm.from_scalar () b ⦃ r =>
      if b.length = 32 then
        if 0 < beNat b.val ∧ beNat b.val < n256 then
          ∃ k, r = .Ok k ∧ wordsNat k.scalar.val = beNat b.val
        else r = .Err (.KeyRejected .ScalarOutOfRange)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  simp only [high.agreement.EcdhP256.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey65ArrayU832ArrayU832.from_scalar]
  step with new_secret_spec h
  by_cases hl : b.length = 32
  · have hlen : Slice.len b = mid.p256.Scalar.BYTES := by
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, Slice.length, mid.p256.Scalar.BYTES] using hl
    simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hl]
    exact from_bytes_spec b
  · have hlen : (Slice.len b != mid.p256.Scalar.BYTES) = true := by
      rw [bne_iff_ne]
      intro h'
      exact hl (by simpa [Slice.len, Slice.length, mid.p256.Scalar.BYTES] using congrArg UScalar.val h')
    simp [hlen, hl, error.Error.Insts.CoreConvertFromKeyFormatError.from]

end P256

open P256

/-! ## The agreement API, `high::agreement` -/

/-- P-256 key generation: `p256Keygen`. `drawKey_first` is what the loop does
for any source: a key of the first of up to 64 draws in [1, n), unless a draw
fails before one is. -/
theorem p256_generate
    (h : Runs) (hvg : RunsP256) (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.PrivateKey.generate p256Algorithm ⦃ key => p256Keygen r out key ⦄ := by
  have hl : out.length = 32 := by simpa [Slice.length] using getrandom.fill_length hfill
  have hout : ((Array.repeat 32#usize 0#u8).from_slice out).val = out.val := by
    simp only [Slice.length] at hl
    simp [Array.from_slice, hl]
  unfold high.agreement.PrivateKey.generate
  simp only [high.agreement.EcdhP256.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey65ArrayU832ArrayU832.generate]
  step with P256.new_random_spec h hfill as ⟨key, hkey⟩
  simp only [SystemKey, P256.ValidDraw, P256.OfDraw, hout] at hkey
  simp only [p256Keygen]
  rcases r with _ | e
  · simp only at hkey ⊢
    rcases hkey with ⟨hv, k, rfl, hk⟩ | ⟨hv, rfl | ⟨b, k, hb, rfl, hk⟩⟩
    · simp only [hv, and_self, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with P256.from_private_spec h hvg k _ hk hv as ⟨key, hkey⟩
      exact ⟨key, rfl, hkey⟩
    · simp only [hv, ↓reduceIte]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp only [hv, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with P256.from_private_spec h hvg k _ hk hb as ⟨key, hkey⟩
      exact .inr ⟨_, key, hb.1, hb.2, rfl, hkey⟩
  · subst hkey
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A P-256 key loaded from its scalar is refused unless it is 32 bytes and,
read big-endian, in [1, n), and otherwise is that scalar, as
`p256_generate`'s is a draw's. -/
theorem p256_from_scalar
    (h : Runs) (hvg : RunsP256) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar p256Algorithm b ⦃ key =>
      if b.length = 32 then
        if 0 < beNat b.val ∧ beNat b.val < n256 then
          ∃ key', key = .Ok key' ∧ p256Key (beNat b.val) key'
        else key = core.result.Result.Err (.KeyRejected .ScalarOutOfRange)
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar
  step with load_scalar_spec h b as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl hrange
  · obtain ⟨k, rfl, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with P256.from_private_spec h hvg k _ hk hrange as ⟨key, hkey⟩
    exact ⟨_, rfl, hkey⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A P-256 key's public key: X9.62's uncompressed encoding of its scalar
times the generator, which `p256_generate` and `p256_from_scalar` show every
key holds. -/
theorem p256_public_key (key : P256PrivateKey) (d : Nat) (hkey : p256Key d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key p256Algorithm key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref p256Algorithm pk) ⦃ b =>
      p256PublicKey d b.val ⦄ := by
  simpa [high.agreement.PrivateKey.public_key, high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref,
    high.agreement.Point.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice] using hkey.2.encoded

/-- A P-256 agreement with the peer's public key: `p256Agreement` of
this key's scalar, which `hd` holds below n, as `p256_generate` proves of a
generated key and `from_bytes_spec` of one loaded from big-endian bytes of
any length, as a PKCS#8 or SEC 1 load is (`p256_from_pkcs8`,
`p256_from_sec1`). `p256_public_key_new` proves `hpeer` of every key it
parses. Its fault case never happens for a scalar in [1, n) if
every finite point has order n, which `rind.spec.p256_order` proves for every
finite on-curve point, though this theorem does not yet use it to rule the
fault out. -/
theorem p256_agree (h : Runs) (key : P256PrivateKey) (hd : wordsNat key.«private».scalar.val < n256)
    (peer : P256PublicKey) (P : nist.Point) (hpeer : p256Peer P peer) :
    high.agreement.PrivateKey.agree p256Algorithm key peer ⦃ r =>
      p256Agreement (wordsNat key.«private».scalar.val) P r ⦄ := by
  unfold high.agreement.PrivateKey.agree
  simp only [high.agreement.EcdhP256.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey65ArrayU832ArrayU832.agree]
  step with diffie_hellman_spec h key.«private» peer.point P hd hpeer.1 hpeer.2.1 as ⟨r, hr⟩
  have hr : p256Agreement (wordsNat key.«private».scalar.val) P r := hr
  rcases r with s | e <;>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hr

/-- The shared secret's bytes are the ones `p256_agree` states. -/
theorem p256_shared_secret (s : Std.Array U8 32#usize) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref p256Algorithm s ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.Insts.CoreConvertAsRefSlice.as_ref]

end rind.x86_64
