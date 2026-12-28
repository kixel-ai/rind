module
public import Rind.X86_64.X25519
public import Rind.X86_64.Curves.Funs
public import Rind.Der.Keys
public import Rind.PanicFree
import all Aeneas.Std.Core.Cmp
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curve25519 rind.x86_64.curves

/-! The agreement API for X25519, over the curve proof. -/

namespace rind.x86_64

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

/-- `peer` holds the validated X25519 u-coordinate `u`. -/
def x25519Peer (peer : high.agreement.PublicKey) (u : Nat) : Prop :=
  ∃ pk : mid.x25519.PublicKey, peer.point = .X25519 pk ∧ wordsNat pk.val = u

/-! ## The agreement API's X25519 impl, `high::agreement` -/

theorem encode_public_spec (h : Runs) (hi : CurveIfma o) (k : mid.x25519.PrivateKey) (algorithm : high.agreement.Algorithm) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      x25519Peer pk (cpuX25519Base o (wordsNat k.val)) ∧
        high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
          b.length = 32 ∧ leNat b.val = cpuX25519Base o (wordsNat k.val) ⦄ ⦄ := by
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref low.generic.zeroise.ZeroableRef.new
  step as ⟨pk, hpk⟩
  step as ⟨a, ha⟩
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 32 := by simp
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨x, hx⟩
  refine ⟨⟨pk, rfl, hpk⟩, ?_⟩
  step as ⟨b, hb, hbl⟩
  have ha32 : (a.val).length = 32 := a.property
  have hz : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
  refine ⟨by rw [hbl, hlen], ?_⟩
  have := take_setSlice! (Array.repeat 133#usize 0#u8).val a.val 0 (by omega)
  rw [hb, Array.val_to_slice, hback, hx, Array.val_to_slice, hlen, List.slice]
  simp only [ha32, Nat.zero_add, List.take_zero, List.nil_append] at this
  simp only [List.drop_zero, Nat.sub_zero, this, ha, hpk]

theorem agree_spec (h : Runs) (hi : CurveIfmaLadder o) (k : mid.x25519.PrivateKey)
    (peer : high.agreement.PublicKey) (u : Nat) (hpeer : x25519Peer peer u) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      if cpuX25519 o (wordsNat k.val) u = 0 then
        r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok (.X25519 s) ∧ leNat s.val = cpuX25519 o (wordsNat k.val) u ⦄ := by
  obtain ⟨pk, hpt, hu⟩ := hpeer
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.agree
  rw [hpt]
  step as ⟨r1, hr1⟩
  rw [hu] at hr1
  split_ifs at hr1 ⊢ with hz
  · subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · obtain ⟨sec, rfl, hsec⟩ := hr1
    simp [hsec, core.result.Result.Insts.CoreOpsTry.branch]

theorem agree_other_spec (k : mid.x25519.PrivateKey) (peer : high.agreement.PublicKey)
    (hother : ∀ pk, peer.point ≠ .X25519 pk) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      r = .Err .Unsupported ⦄ := by
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.agree
  cases hpt : peer.point with
  | X25519 pk => exact (hother pk hpt).elim
  | _ => simp

theorem random_spec (h : Runs) (r : core.result.Result Unit getrandom.error.Error)
    (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.random ⦃ key =>
      match (generalizing := false) r with
      | .Ok _ => ∃ k, key = core.result.Result.Ok k ∧ wordsNat k.val = leNat out.val
      | .Err _ => key = core.result.Result.Err error.Error.RngFailed ⦄ := by
  have hout : out.length = 32 := getrandom.fill_length hfill
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.random mid.x25519.PrivateKey.new_random
    mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill low.ct.into_secret
  rcases r with _ | e <;> simp only [Array.to_slice_mut, lift] <;> step <;> rw [hfill]
  · simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
    have hfrom : ((Array.repeat 32#usize 0#u8).from_slice out).val = out.val := by
      simp [Array.from_slice, hout]
    step as ⟨k, hk⟩
    simp [hk, hfrom]
  · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem load_scalar_spec (h : Runs) (hi : CurveIfma o) (algorithm : high.agreement.Algorithm) (b : Slice U8) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Scalar b) ⦃ r =>
      if b.length = 32 then ∃ k pk, r = .Ok (k, pk) ∧ wordsNat k.val = leNat b.val ∧
        x25519Peer pk (cpuX25519Base o (wordsNat k.val)) ∧
        high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
          b.length = 32 ∧ leNat b.val = cpuX25519Base o (wordsNat k.val) ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.load
  step with from_bytes_spec h b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, rfl, hk⟩ := hr
    step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
    subst hcf
    simp only
    step with encode_public_spec h hi k algorithm as ⟨pk, hpeer, hpk⟩
    exact ⟨k, pk, rfl, hk, hpeer, hpk⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- RFC 8410, including the optional RFC 5958 public-key check. -/
private theorem load_pkcs8_spec (h : Runs) (hi : CurveIfma o) (algorithm : high.agreement.Algorithm)
    (der : Slice U8) :
    high.agreement.x25519_from_pkcs8 algorithm der ⦃ _ => True ⦄ := by
  unfold high.agreement.x25519_from_pkcs8 high.asn1.oid.id_X25519 high.pkcs8.decode_curve
  step with new_secret_spec h
  step with rind.der.id_X25519_spec as ⟨o, _⟩
  step with rind.der.decode_curve_spec der _ as ⟨r⟩
  rcases r with ⟨scalar, pub⟩ | e
  · simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
    step with from_bytes_spec h scalar as ⟨r, _⟩
    rcases r with k | e
    · simp only [bind_ok]
      step with encode_public_spec h hi k _ as ⟨pk, _, hpk⟩
      cases pub with
      | none => simp
      | some bytes =>
        step with hpk as ⟨s, _⟩
        step with public_bytes_ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) rfl rfl bytes s as ⟨b, _⟩
        cases b <;> simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp [resultOfDer, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ## The agreement API, `high::agreement`, through its dispatch -/

/-- `key` is an X25519 key whose scalar is `d`, holding its public key: the
u-coordinate of `d` times the base point, as RFC 7748's 32 little-endian
bytes and its validated point. -/
def x25519Key (o : Option low.x86_64.curve25519_ifma.Curve25519Ifma) (d : Nat) (key : high.agreement.PrivateKey) : Prop :=
  ∃ k : mid.x25519.PrivateKey, key.«private» = .X25519 k ∧
    wordsNat k.val = d ∧
    x25519Peer key.«public» (cpuX25519Base o d) ∧
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref key.«public» ⦃ b =>
      b.length = 32 ∧ leNat b.val = cpuX25519Base o d ⦄

/-- A key and its public key, as `generate_on` and `load_on` keep them, are an
`x25519Key`. -/
theorem private_key_spec (k : mid.x25519.PrivateKey) (pk : high.agreement.PublicKey)
    (hpeer : x25519Peer pk (cpuX25519Base o (wordsNat k.val)))
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      b.length = 32 ∧ leNat b.val = cpuX25519Base o (wordsNat k.val) ⦄) :
    x25519Key o (wordsNat k.val) { «private» := .X25519 k, «public» := pk } :=
  ⟨k, rfl, rfl, hpeer, hpk⟩

/-- A generated X25519 key's scalar is the 32 bytes the random source drew,
read little-endian, and a failed draw is refused. The draw itself is outside
the functional spec. -/
theorem x25519_generate (h : Runs) (hi : CurveIfma o) (r : core.result.Result Unit getrandom.error.Error)
    (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.PrivateKey.generate
      high.agreement.X25519 ⦃ key =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key', key = core.result.Result.Ok key' ∧ x25519Key o (leNat out.val) key'
      | .Err _ => key = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.agreement.PrivateKey.generate high.agreement.X25519 high.agreement.PrivateKey.generate_on
  simp only
  step with random_spec h r out hfill as ⟨key, hkey⟩
  rcases r with _ | _ <;> simp only at hkey
  · obtain ⟨k, rfl, hk⟩ := hkey
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with encode_public_spec h hi k _ as ⟨pk, hpeer, hpk⟩
    simp only [high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.wrap, bind_ok, WP.spec_ok]
    exact ⟨_, rfl, hk ▸ private_key_spec k pk hpeer hpk⟩
  · subst hkey
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- An X25519 key loaded from its scalar is refused unless it is 32 bytes, and
otherwise is those bytes, read little-endian, as `x25519_generate`'s is the
random source's. -/
theorem x25519_from_scalar (h : Runs) (hi : CurveIfma o) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar
      high.agreement.X25519 b ⦃ key =>
      if b.length = 32 then ∃ key', key = core.result.Result.Ok key' ∧ x25519Key o (leNat b.val) key'
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar high.agreement.X25519 high.agreement.PrivateKey.load
    high.agreement.PrivateKey.load_on
  simp only
  step with load_scalar_spec h hi _ b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, pk, rfl, hk, hpeer, hpk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.wrap, uncurry_apply_pair,
      WP.spec_ok]
    exact ⟨_, rfl, hk ▸ private_key_spec k pk hpeer hpk⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem x25519_from_scalar_panic_free (h : Runs) (hi : CurveIfma o) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar
      high.agreement.X25519 b) :=
  .of_spec (x25519_from_scalar h hi b)

theorem x25519_pkcs8_panic_free (h : Runs) (hi : CurveIfma o) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8
      high.agreement.X25519 der) := by
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.agreement.PrivateKey.from_pkcs8 high.agreement.X25519 high.agreement.PrivateKey.load
    high.agreement.PrivateKey.load_on
  simp only
  apply WP.spec_bind (load_pkcs8_spec h hi _ der)
  intro r _
  rcases r with ⟨k, pk⟩ | e <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.wrap]

/-- An X25519 key's public key: the u-coordinate of its scalar times the base
point, as RFC 7748's 32 little-endian bytes, which `x25519_generate` and
`x25519_from_scalar` show every key holds. -/
theorem x25519_public_key (key : high.agreement.PrivateKey) (d : Nat) (hkey : x25519Key o d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      b.length = 32 ∧ leNat b.val = cpuX25519Base o d ⦄ := by
  obtain ⟨_, _, _, _, hpk⟩ := hkey
  simpa [high.agreement.PrivateKey.public_key] using hpk

/-- An X25519 public key parsed from its 32-byte encoding: refused unless it
is 32 bytes, and otherwise carries those bytes and their u-coordinate. -/
theorem x25519_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.X25519 bytes ⦃ r =>
      if bytes.length = 32 then
        ∃ pk, r = .Ok pk ∧ pk.algorithm = high.agreement.X25519 ∧
          x25519Peer pk (leNat bytes.val) ∧
          high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = bytes ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PublicKey.new high.agreement.X25519
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.parse_public
  step with try_from_slice_spec h bytes as ⟨r, hr⟩
  by_cases hl : bytes.length = 32
  · simp only [hl, ↓reduceIte] at hr ⊢
    obtain ⟨pk, rfl, hpk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hfe : high.agreement.PublicKey.from_encoding { id := high.agreement.AlgorithmId.X25519 } bytes (.X25519 pk) ⦃ outPk =>
        outPk.algorithm = { id := high.agreement.AlgorithmId.X25519 } ∧ x25519Peer outPk (leNat bytes.val) ∧
          high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref outPk ⦃ out => out = bytes ⦄ ⦄ := by
      unfold high.agreement.PublicKey.from_encoding low.generic.zeroise.ZeroableRef.new
      simp only [bind_ok]
      apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 133#usize 0#u8)
        { «end» := bytes.len } (by scalar_tac))
      rintro ⟨s, back⟩ ⟨_, hs, hback⟩
      apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s bytes
        (by simp [Slice.length] at hs ⊢; omega))
      rintro s' hs'
      refine (WP.spec_ok _).mpr ⟨rfl, ⟨pk, rfl, hpk⟩, ?_⟩
      unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
      step as ⟨out, hout, _⟩
      have hb32 : bytes.val.length = 32 := hl
      have hz : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
      have ht := take_setSlice! (Array.repeat 133#usize 0#u8).val bytes.val 0 (by omega)
      simp only [hb32, Nat.zero_add, List.take_zero, List.nil_append] at ht
      apply Slice.ext
      rw [hout, Array.val_to_slice, hback, hs', List.slice]
      have hlen : bytes.len.val = 32 := hb32
      simp only [hlen, List.drop_zero, Nat.sub_zero, ht]
    exact WP.spec_bind hfe fun outPk ⟨ha, hp, hu⟩ => (WP.spec_ok _).mpr ⟨outPk, rfl, ha, hp, hu⟩
  · simp only [hl, ↓reduceIte] at hr ⊢
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- An X25519 agreement with a validated X25519 peer public key: refused for
the all-zero output of a small-order point, and otherwise RFC 7748's X25519 of
this key's scalar and the peer's u-coordinate. -/
theorem x25519_agree_peer (h : Runs) (hi : CurveIfmaLadder o) (key : high.agreement.PrivateKey)
    (k : mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : high.agreement.PublicKey) (u : Nat) (hpeer : x25519Peer peer u) :
    high.agreement.PrivateKey.agree key peer ⦃ r =>
      if cpuX25519 o (wordsNat k.val) u = 0 then
        r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok (.X25519 s) ∧ leNat s.val = cpuX25519 o (wordsNat k.val) u ⦄ := by
  unfold high.agreement.PrivateKey.agree
  rw [hk]
  step with agree_spec h hi k peer u hpeer as ⟨r, hr⟩
  split_ifs at hr ⊢ <;> first
    | (subst hr; simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    | (obtain ⟨s, rfl, hs⟩ := hr; simp [hs, core.result.Result.Insts.CoreOpsTry.branch])

/-- An X25519 agreement with a peer public key for another algorithm is refused
with `Error::Unsupported`. -/
theorem x25519_agree_other (key : high.agreement.PrivateKey)
    (k : mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : high.agreement.PublicKey) (hother : ∀ pk, peer.point ≠ .X25519 pk) :
    high.agreement.PrivateKey.agree key peer ⦃ r => r = .Err .Unsupported ⦄ := by
  unfold high.agreement.PrivateKey.agree
  rw [hk]
  step with agree_other_spec k peer hother as ⟨r, hr⟩
  subst hr
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Parsing an X25519 peer public key from bytes and agreeing with it:
refused unless the bytes are 32 bytes, refused for the all-zero output of a
small-order point, and otherwise RFC 7748's X25519 of this key's scalar and
the peer's u-coordinate. -/
theorem x25519_agree (h : Runs) (hi : CurveIfmaLadder o) (key : high.agreement.PrivateKey)
    (k : mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.X25519 bytes ⦃ r =>
      if bytes.length = 32 then
        ∃ peer, r = .Ok peer ∧
          high.agreement.PrivateKey.agree key peer ⦃ res =>
            if cpuX25519 o (wordsNat k.val) (leNat bytes.val) = 0 then
              res = .Err (.KeyRejected .SmallOrder)
            else ∃ s, res = .Ok (.X25519 s) ∧
              leNat s.val = cpuX25519 o (wordsNat k.val) (leNat bytes.val) ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply WP.spec_mono (x25519_public_key_new h bytes)
  intro r hr
  by_cases hl : bytes.length = 32 <;> simp only [hl, ↓reduceIte] at hr ⊢
  · obtain ⟨peer, rfl, -, hpeer, -⟩ := hr
    exact ⟨peer, rfl, x25519_agree_peer h hi key k hk peer _ hpeer⟩
  · exact hr

/-- The shared secret's bytes are the ones `x25519_agree` states. -/
theorem x25519_shared_secret (s : mid.x25519.SharedSecret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (.X25519 s) ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice]

end rind.x86_64
