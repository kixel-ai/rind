module
public import Rind.X86_64.P521Keygen
public import Rind.X86_64.Curves.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-! The agreement API for P-521, `agreement::PrivateKey<EcdhP521>`, over the curve proof. -/

set_option exponentiation.threshold 600

namespace rind.x86_64

/-- `impl Algorithm for EcdhP521`, which the API's generic functions call. -/
noncomputable abbrev p521Algorithm :=
  high.agreement.EcdhP521.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey133ArrayU866ArrayU866

/-- `impl NistCurve for EcdhP521`, which adds SEC 1 loading. -/
noncomputable abbrev p521NistCurve :=
  high.agreement.EcdhP521.Insts.RindHighAgreementNistCurvePrivateKeyPointPublicKey133ArrayU866ArrayU866

/-- `agreement::PrivateKey<EcdhP521>`. -/
abbrev P521PrivateKey := high.agreement.PrivateKey high.agreement.EcdhP521 mid.p521.PrivateKey
  (high.agreement.Point mid.p521.PublicKey 133#usize) (Std.Array U8 66#usize) (Std.Array U8 66#usize)

/-- `agreement::PublicKey<EcdhP521>`: a validated point and its encoding. -/
abbrev P521PublicKey := high.agreement.PublicKey high.agreement.EcdhP521 mid.p521.PrivateKey
  (high.agreement.Point mid.p521.PublicKey 133#usize) (Std.Array U8 66#usize) (Std.Array U8 66#usize)

/-- `key` holds `P`, a finite point on the curve, and its X9.62 uncompressed
encoding. -/
def p521Peer (P : nist.Point) (key : P521PublicKey) : Prop :=
  p521OnCurve P ∧ p521Affine P key.point.point.xy.val ∧
    key.encoded.val.head? = some 4#u8 ∧ some (p521Coords key.encoded.val) = P

/-- P-521 ECDH's outcome, for scalar `k` and the peer's point `P`: the
x-coordinate of `k` times that point, or a fault unless that is a finite
point on the curve. -/
def p521Agreement (k : Nat) (P : nist.Point) (r : core.result.Result (Std.Array U8 66#usize) error.Error) :
    Prop :=
  match p521Pow P k with
  | some (x, y) =>
    if p521OnCurve (some (x, y)) then ∃ s, r = .Ok s ∧ beNat s.val = x else r = .Err .Fault
  | none => r = .Err .Fault

/-- `key` is a P-521 key whose scalar is `d`, holding its public key: `d` times
the generator. -/
def p521Key (d : Nat) (key : P521PrivateKey) : Prop :=
  wordsNat key.«private».scalar.val = d ∧ p521Peer (p521Pow p521G d) key.«public»

/-- P-521 key generation's outcome, given what the system source's first draw
returns: refused if it failed, and otherwise a `p521Key` whose scalar is the leftmost 521 bits of the first draw
if that is in [1, n). If not, up to 63 redraws follow, whose bytes the
model of the source does not give, so this claims only that any key is a
`p521Key` of a scalar in [1, n). -/
def p521Keygen (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (key : core.result.Result P521PrivateKey error.Error) : Prop :=
  match r with
  | .Err _ => key = .Err .RngFailed
  | .Ok _ =>
    if 0 < beNat out.val / 2 ^ 7 ∧ beNat out.val / 2 ^ 7 < n521 then
      ∃ key', key = .Ok key' ∧ p521Key (beNat out.val / 2 ^ 7) key'
    else key = .Err .RngFailed ∨ ∃ d key', (0 < d ∧ d < n521) ∧ key = .Ok key' ∧ p521Key d key'

/-- The encoding a key holds is X9.62's. -/
theorem p521Peer.encoded {d : Nat} {key : P521PublicKey} (hkey : p521Peer (p521Pow p521G d) key) :
    p521PublicKey d key.encoded.val :=
  ⟨by simp, hkey.2.2.1, hkey.2.2.2.symm⟩

/-! ## `impl Algorithm for EcdhP521` -/

namespace P521

/-- A validated point, as `agreement::PublicKey` keeps it. -/
theorem point_spec (h : Runs) (pk : mid.p521.PublicKey) (P : nist.Point) (hc : p521OnCurve P)
    (hrep : p521Affine P pk.point.xy.val) :
    high.agreement.p521_point pk ⦃ key => p521Peer P key ⦄ := by
  rcases P with _ | ⟨x, y⟩
  · exact absurd hrep.2.2 (by simp)
  unfold high.agreement.p521_point
  step with public_as_bytes_spec h pk x y hrep as ⟨b, h4, hb⟩
  exact ⟨hc, hrep, h4, congrArg some hb⟩

/-- The public key of a scalar in [1, n). -/
theorem agree_public_key_spec (h : Runs) (k : mid.p521.PrivateKey)
    (hk0 : 0 < wordsNat k.scalar.val) (hk : wordsNat k.scalar.val < n521) :
    p521Algorithm.public_key () k ⦃ key => p521Peer (p521Pow p521G (wordsNat k.scalar.val)) key ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := p521_g_mult _ hk0 hk
  simp only [high.agreement.EcdhP521.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey133ArrayU866ArrayU866.public_key]
  step with public_key_spec h k x y hk hq hc as ⟨pk, hpk⟩
  rw [hq]
  exact point_spec h pk _ hc hpk

/-- `PrivateKey::from_private` keeps the public key of the scalar it is given. -/
theorem from_private_spec (h : Runs) (k : mid.p521.PrivateKey) (d : Nat)
    (hk : wordsNat k.scalar.val = d) (hd : 0 < d ∧ d < n521) :
    high.agreement.PrivateKey.from_private p521Algorithm k ⦃ key => p521Key d key ⦄ := by
  subst hk
  unfold high.agreement.PrivateKey.from_private high.agreement.PrivateKey.from_pair
  step with agree_public_key_spec h k hd.1 hd.2 as ⟨pk, hpk⟩
  exact ⟨rfl, hpk⟩

theorem load_scalar_spec (h : Runs) (b : Slice U8) :
    p521Algorithm.from_scalar () b ⦃ r =>
      if b.length = 66 then
        if 0 < beNat b.val ∧ beNat b.val < n521 then
          ∃ k, r = .Ok k ∧ wordsNat k.scalar.val = beNat b.val
        else r = .Err (.KeyRejected .ScalarOutOfRange)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  simp only [high.agreement.EcdhP521.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey133ArrayU866ArrayU866.from_scalar]
  step with new_secret_spec h
  by_cases hl : b.length = 66
  · have hlen : Slice.len b = mid.p521.Scalar.BYTES := by
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, Slice.length, mid.p521.Scalar.BYTES] using hl
    simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hl]
    exact from_bytes_spec h b
  · have hlen : (Slice.len b != mid.p521.Scalar.BYTES) = true := by
      rw [bne_iff_ne]
      intro h'
      exact hl (by simpa [Slice.len, Slice.length, mid.p521.Scalar.BYTES] using congrArg UScalar.val h')
    simp [hlen, hl, error.Error.Insts.CoreConvertFromKeyFormatError.from]

end P521

open P521

/-! ## The agreement API, `high::agreement` -/

/-- P-521 key generation: `p521Keygen`. `drawKey_first` is what the loop does
for any source: a key of the first of up to 64 draws in [1, n), unless a draw
fails before one is. -/
theorem p521_generate
    (h : Runs) (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 66#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.PrivateKey.generate p521Algorithm ⦃ key => p521Keygen r out key ⦄ := by
  have hl : out.length = 66 := by simpa [Slice.length] using getrandom.fill_length hfill
  have hout : ((Array.repeat 66#usize 0#u8).from_slice out).val = out.val := by
    simp only [Slice.length] at hl
    simp [Array.from_slice, hl]
  unfold high.agreement.PrivateKey.generate
  simp only [high.agreement.EcdhP521.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey133ArrayU866ArrayU866.generate]
  step with P521.new_random_spec h hfill as ⟨key, hkey⟩
  simp only [SystemKey, P521.ValidDraw, P521.OfDraw, hout] at hkey
  simp only [p521Keygen]
  rcases r with _ | e
  · simp only at hkey ⊢
    rcases hkey with ⟨hv, k, rfl, hk⟩ | ⟨hv, rfl | ⟨b, k, hb, rfl, hk⟩⟩
    · simp only [hv, and_self, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with P521.from_private_spec h k _ hk hv as ⟨key, hkey⟩
      exact ⟨key, rfl, hkey⟩
    · simp only [hv, ↓reduceIte]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp only [hv, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with P521.from_private_spec h k _ hk hb as ⟨key, hkey⟩
      exact .inr ⟨_, key, hb.1, hb.2, rfl, hkey⟩
  · subst hkey
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A P-521 key loaded from its scalar is refused unless it is 66 bytes and,
read big-endian, in [1, n), and otherwise is that scalar, as
`p521_generate`'s is a draw's. -/
theorem p521_from_scalar
    (h : Runs) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar p521Algorithm b ⦃ key =>
      if b.length = 66 then
        if 0 < beNat b.val ∧ beNat b.val < n521 then
          ∃ key', key = .Ok key' ∧ p521Key (beNat b.val) key'
        else key = core.result.Result.Err (.KeyRejected .ScalarOutOfRange)
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar
  step with load_scalar_spec h b as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl hrange
  · obtain ⟨k, rfl, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with P521.from_private_spec h k _ hk hrange as ⟨key, hkey⟩
    exact ⟨_, rfl, hkey⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A P-521 key's public key: X9.62's uncompressed encoding of its scalar
times the generator, which `p521_generate` and `p521_from_scalar` show every
key holds. -/
theorem p521_public_key (key : P521PrivateKey) (d : Nat) (hkey : p521Key d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key p521Algorithm key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref p521Algorithm pk) ⦃ b =>
      p521PublicKey d b.val ⦄ := by
  simpa [high.agreement.PrivateKey.public_key, high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref,
    high.agreement.Point.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice] using hkey.2.encoded

/-- A P-521 agreement with the peer's public key: `p521Agreement` of this
key's scalar. `p521_public_key_new` proves `hpeer` of every key it parses. -/
theorem p521_agree (h : Runs) (key : P521PrivateKey)
    (peer : P521PublicKey) (P : nist.Point) (hpeer : p521Peer P peer) :
    high.agreement.PrivateKey.agree p521Algorithm key peer ⦃ r =>
      p521Agreement (wordsNat key.«private».scalar.val) P r ⦄ := by
  unfold high.agreement.PrivateKey.agree
  simp only [high.agreement.EcdhP521.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey133ArrayU866ArrayU866.agree]
  step with diffie_hellman_spec h key.«private» peer.point P hpeer.1 hpeer.2.1 as ⟨r, hr⟩
  have hr : p521Agreement (wordsNat key.«private».scalar.val) P r := hr
  rcases r with s | e <;>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hr

/-- The shared secret's bytes are the ones `p521_agree` states. -/
theorem p521_shared_secret (s : Std.Array U8 66#usize) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref p521Algorithm s ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.Insts.CoreConvertAsRefSlice.as_ref]

end rind.x86_64
