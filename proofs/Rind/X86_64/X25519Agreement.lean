module
public import Rind.X86_64.X25519
public import Rind.X86_64.Dispatch
public import Rind.Der.Keys
public import Rind.PanicFree
import all Aeneas.Std.Core.Cmp
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curve25519 rind.x86_64.curves

/-! The agreement API for X25519, over the curve proof and the shared dispatch model. -/

namespace rind.x86_64

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

/-! ## The agreement API's X25519 impl, `high::agreement` -/

theorem encode_public_spec (h : Runs) (hi : CurveIfma o) (k : mid.x25519.PrivateKey) (algorithm : high.agreement.Algorithm) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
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
  step as ⟨b, hb, hbl⟩
  have ha32 : (a.val).length = 32 := a.property
  have hz : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
  refine ⟨by rw [hbl, hlen], ?_⟩
  have := take_setSlice! (Array.repeat 133#usize 0#u8).val a.val 0 (by omega)
  rw [hb, Array.val_to_slice, hback, hx, Array.val_to_slice, hlen, List.slice]
  simp only [ha32, Nat.zero_add, List.take_zero, List.nil_append] at this
  simp only [List.drop_zero, Nat.sub_zero, this, ha, hpk]

/-- `peer`'s point, if it is an X25519 key's u-coordinate. -/
def x25519Peer (peer : high.agreement.PublicKey) : Option Nat :=
  match peer.point with
  | .X25519 pk => some (wordsNat pk.val)
  | _ => none

/-- The key `encode_public` builds, which `PrivateKey::public_key` returns,
caches the u-coordinate its bytes encode, as `x25519_agree` takes it. -/
theorem encode_public_peer_spec (h : Runs) (hi : CurveIfma o) (k : mid.x25519.PrivateKey) (algorithm : high.agreement.Algorithm) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      x25519Peer pk = some (cpuX25519Base o (wordsNat k.val)) ⦄ := by
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    low.generic.zeroise.ZeroableRef.new
  step as ⟨pk, hpk⟩
  step as ⟨a, _⟩
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 32 := by simp
  step as ⟨s, back, _, _, _⟩
  step as ⟨x, _⟩
  simp [x25519Peer, hpk]

theorem agree_spec (h : Runs) (hi : CurveIfmaLadder o) (k : mid.x25519.PrivateKey)
    (peer : high.agreement.PublicKey) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      match x25519Peer peer with
      | some u =>
        if cpuX25519 o (wordsNat k.val) u = 0 then r = .Err (.KeyRejected .SmallOrder)
        else ∃ s, r = .Ok (.X25519 s) ∧ leNat s.val = cpuX25519 o (wordsNat k.val) u
      | none => r = .Err .Unsupported ⦄ := by
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.agree x25519Peer
  rcases hp : peer.point with pk | pk | pk | pk <;> simp only [hp]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨r1, hr1⟩
    split_ifs at hr1 ⊢ with hz
    · subst hr1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · obtain ⟨sec, rfl, hsec⟩ := hr1
      simp [hsec]
  all_goals simp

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
    step with encode_public_spec h hi k algorithm as ⟨pk, hpk⟩
    exact ⟨k, pk, rfl, hk, hpk⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- RFC 8410, including the optional RFC 5958 public-key check. -/
private theorem load_pkcs8_spec (h : Runs) (hi : CurveIfma o) (der : Slice U8) :
    high.agreement.x25519_from_pkcs8 .X25519 der ⦃ _ => True ⦄ := by
  unfold high.agreement.x25519_from_pkcs8 high.asn1.oid.id_X25519 high.pkcs8.decode_curve
  step with new_secret_spec h
  step with rind.der.id_X25519_spec as ⟨o, _⟩
  step with rind.der.decode_curve_spec der _ as ⟨r⟩
  rcases r with ⟨scalar, pub⟩ | e
  · simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
    step with from_bytes_spec h scalar as ⟨r, _⟩
    rcases r with k | e
    · simp only [bind_ok]
      step with encode_public_spec h hi k .X25519 as ⟨pk, hpk⟩
      cases pub with
      | none => simp
      | some bytes =>
        step with hpk as ⟨s, _⟩
        step with public_bytes_ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) rfl rfl bytes s as ⟨b, _⟩
        cases b <;> simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp [resultOfDer, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ## The agreement API, `high::agreement`, through the modelled dispatch -/

/-- `key` is an X25519 key whose scalar is `d`, holding its public key: the
u-coordinate of `d` times the base point, as RFC 7748's 32 little-endian
bytes. -/
def x25519Key (o : Option low.x86_64.curve25519_ifma.Curve25519Ifma) (d : Nat) (key : high.agreement.PrivateKey) : Prop :=
  ∃ k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey, key.«private» = .X25519 k ∧
    wordsNat k.key.val = d ∧
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref key.«public» ⦃ b =>
      b.length = 32 ∧ leNat b.val = cpuX25519Base o d ⦄

/-- A key and its public key, as `Keyed::private_key` keeps them, is an
`x25519Key`. -/
theorem private_key_spec (k : mid.x25519.PrivateKey) (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      b.length = 32 ∧ leNat b.val = cpuX25519Base o (wordsNat k.val) ⦄) :
    high.agreement.Keyed.private_key high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey k pk ⦃ key =>
      x25519Key o (wordsNat k.val) key ⦄ := by
  simp only [high.agreement.Keyed.private_key, high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.wrap,
    bind_ok, WP.spec_ok]
  exact ⟨{ key := k, ops := () }, rfl, rfl, hpk⟩

/-- A generated X25519 key's scalar is the 32 bytes the random source drew,
read little-endian, and a failed draw is refused. The draw itself is outside
the functional spec. -/
theorem x25519_generate (h : Runs) (hi : CurveIfma o) (r : core.result.Result Unit getrandom.error.Error)
    (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.PrivateKey.generate high.agreement.X25519 ⦃ key =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key', key = core.result.Result.Ok key' ∧ x25519Key o (leNat out.val) key'
      | .Err _ => key = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.agreement.PrivateKey.generate high.agreement.X25519 high.agreement.Algorithm.generate
    high.agreement.Keyed.generate
  step with random_spec h r out hfill as ⟨key, hkey⟩
  rcases r with _ | _ <;> simp only at hkey
  · obtain ⟨k, rfl, hk⟩ := hkey
    simp only
    step with encode_public_spec h hi k .X25519 as ⟨pk, hpk⟩
    step with private_key_spec k pk hpk as ⟨key', hkey'⟩
    exact ⟨key', rfl, hk ▸ hkey'⟩
  · simp [hkey]

/-- An X25519 key loaded from its scalar is refused unless it is 32 bytes, and
otherwise is those bytes, read little-endian, as `x25519_generate`'s is the
random source's. -/
theorem x25519_from_scalar (h : Runs) (hi : CurveIfma o) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar high.agreement.X25519 b ⦃ key =>
      if b.length = 32 then ∃ key', key = core.result.Result.Ok key' ∧ x25519Key o (leNat b.val) key'
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar high.agreement.X25519 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  step with load_scalar_spec h hi .X25519 b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, pk, rfl, hk, hpk⟩ := hr
    simp only
    step with private_key_spec k pk hpk as ⟨key', hkey'⟩
    exact ⟨key', rfl, hk ▸ hkey'⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem x25519_from_scalar_panic_free (h : Runs) (hi : CurveIfma o) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar high.agreement.X25519 b) :=
  .of_spec (x25519_from_scalar h hi b)

theorem x25519_pkcs8_panic_free (h : Runs) (hi : CurveIfma o) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 high.agreement.X25519 der) := by
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.agreement.PrivateKey.from_pkcs8 high.agreement.X25519 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  apply WP.spec_bind (load_pkcs8_spec h hi der)
  intro r _
  rcases r with ⟨k, pk⟩ | e <;> simp [high.agreement.Keyed.private_key,
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.wrap]

/-- An X25519 key's public key: the u-coordinate of its scalar times the base
point, as RFC 7748's 32 little-endian bytes, which `x25519_generate` and
`x25519_from_scalar` show every key holds. -/
theorem x25519_public_key (key : high.agreement.PrivateKey) (d : Nat) (hkey : x25519Key o d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      b.length = 32 ∧ leNat b.val = cpuX25519Base o d ⦄ := by
  obtain ⟨_, _, _, hpk⟩ := hkey
  simpa [high.agreement.PrivateKey.public_key] using hpk

/-- An X25519 agreement with the peer's public key: refused unless it is an
X25519 key, refused for the all-zero output of a small-order point, and
otherwise RFC 7748's X25519 of this key's scalar and the peer's u-coordinate,
which `x25519_parse_agree` shows X25519's parser reads from its 32 bytes. -/
theorem x25519_agree (h : Runs) (hi : CurveIfmaLadder o) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : high.agreement.PublicKey) :
    high.agreement.PrivateKey.agree key peer ⦃ r =>
      match x25519Peer peer with
      | some u =>
        if cpuX25519 o (wordsNat k.key.val) u = 0 then r = .Err (.KeyRejected .SmallOrder)
        else ∃ s, r = .Ok (.X25519 s) ∧ leNat s.val = cpuX25519 o (wordsNat k.key.val) u
      | none => r = .Err .Unsupported ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with agree_spec h hi k.key peer as ⟨r, hr⟩
  generalize x25519Peer peer = p at hr ⊢
  rcases p with _ | u <;> simp only at hr ⊢
  · subst hr; simp
  · split_ifs at hr ⊢ <;> first
      | (subst hr; simp)
      | (obtain ⟨s, rfl, hs⟩ := hr; simp [hs])

/-- `PublicKey::from_encoding`: a key holding `point`, whose bytes are
`encoded`. -/
theorem from_encoding_spec (algorithm : high.agreement.Algorithm) (encoded : Slice U8)
    (point : high.agreement.Point) (hl : encoded.length ≤ 133) :
    high.agreement.PublicKey.from_encoding algorithm encoded point ⦃ pk =>
      pk.point = point ∧ high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        b.val = encoded.val ⦄ ⦄ := by
  unfold high.agreement.PublicKey.from_encoding low.generic.zeroise.ZeroableRef.new
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨x', hx⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨b, hb, hbl⟩
  have hz : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
  have := take_setSlice! (Array.repeat 133#usize 0#u8).val encoded.val 0
    (by simp only [Slice.length] at hl; omega)
  rw [hb, Array.val_to_slice, hback, hx]
  simp only [Nat.zero_add, List.take_zero, List.nil_append] at this
  simp only [List.slice, Slice.len_val, List.drop_zero, Nat.sub_zero]
  exact this

/-- `peer` holds the X25519 u-coordinate `u`, as `x25519_agree` takes it, and
its bytes are `u`'s 32 little-endian bytes. -/
def x25519Parsed (u : Nat) (peer : high.agreement.PublicKey) : Prop :=
  x25519Peer peer = some u ∧ high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref peer ⦃ b =>
    b.length = 32 ∧ leNat b.val = u ⦄

/-- X25519's parser: refused unless `bytes` is 32 bytes, and otherwise a key
holding their little-endian value, whose bytes are `bytes`. -/
theorem x25519_parse_spec (h : Runs) (algorithm : high.agreement.Algorithm) (bytes : Slice U8) :
    high.agreement.x25519_public_key algorithm bytes ⦃ r =>
      if bytes.length = 32 then ∃ peer, r = .Ok peer ∧ x25519Parsed (leNat bytes.val) peer
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.x25519_public_key
  apply WP.spec_bind (try_from_slice_spec h bytes)
  intro r hr
  by_cases hl : bytes.length = 32 <;> simp only [hl, ↓reduceIte] at hr ⊢
  · obtain ⟨pt, rfl, hpt⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (from_encoding_spec algorithm bytes (.X25519 pt) (by omega))
    rintro peer ⟨hp, has⟩
    simp only [WP.spec_ok]
    refine ⟨peer, rfl, by simp [x25519Peer, hp, hpt], WP.spec_mono has fun b hb => ?_⟩
    simp only [Slice.length] at hl
    simp only [Slice.length, hb, hl, true_and]
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- An X25519 agreement with the key X25519's parser, which `PublicKey::new`
calls, reads from the peer's bytes: refused unless they are 32 bytes, refused
for the all-zero output of a small-order point, and otherwise RFC 7748's
X25519 of this key's scalar and those bytes read little-endian. -/
theorem x25519_parse_agree (h : Runs) (hi : CurveIfmaLadder o) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (algorithm : high.agreement.Algorithm) (bytes : Slice U8) :
    high.agreement.x25519_public_key algorithm bytes ⦃ r =>
      if bytes.length = 32 then ∃ peer, r = .Ok peer ∧ x25519Parsed (leNat bytes.val) peer ∧
        high.agreement.PrivateKey.agree key peer ⦃ s =>
          if cpuX25519 o (wordsNat k.key.val) (leNat bytes.val) = 0 then s = .Err (.KeyRejected .SmallOrder)
          else ∃ ss, s = .Ok (.X25519 ss) ∧ leNat ss.val = cpuX25519 o (wordsNat k.key.val) (leNat bytes.val) ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply WP.spec_mono (x25519_parse_spec h algorithm bytes)
  intro r hr
  by_cases hl : bytes.length = 32 <;> simp only [hl, ↓reduceIte] at hr ⊢
  · obtain ⟨peer, rfl, hp⟩ := hr
    have ha := x25519_agree h hi key k hk peer
    rw [hp.1] at ha
    exact ⟨peer, rfl, hp, ha⟩
  · exact hr

/-- The shared secret's bytes are the ones `x25519_agree` states. -/
theorem x25519_shared_secret (s : mid.x25519.SharedSecret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (.X25519 s) ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice]

end rind.x86_64
