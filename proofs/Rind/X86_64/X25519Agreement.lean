module
public import Rind.X86_64.X25519
public import Rind.X86_64.Curves.Funs
public import Rind.Der.Keys
public import Rind.PanicFree
import all Aeneas.Std.Core.Cmp
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curve25519 rind.x86_64.curves

/-! The agreement API for X25519, `agreement::PrivateKey<X25519>`, over the curve proof. -/

namespace rind.x86_64

-- `impl Algorithm for X25519`, which the API's generic functions call.
open rind.x86_64.curves.high.agreement.X25519.Insts renaming RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832 → x25519Algorithm

variable {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma}

/-- `key`'s scalar is `d`, and it holds its public key: the u-coordinate of
`d` times the base point, as RFC 7748's 32 little-endian bytes. -/
def x25519Key (o : Option low.x86_64.curve25519_ifma.Curve25519Ifma) (d : Nat)
    (key : high.agreement.PrivateKey high.agreement.X25519 mid.x25519.PrivateKey
    (Std.Array U8 32#usize) (Std.Array U8 32#usize) (Std.Array U8 32#usize)) : Prop :=
  wordsNat key.«private».val = d ∧ leNat key.«public».val = cpuX25519Base o d

/-! ## `impl Algorithm for X25519` -/

namespace X25519

@[step]
theorem public_key_spec (h : Runs) (hi : CurveIfma o) (k : mid.x25519.PrivateKey) :
    x25519Algorithm.public_key () k ⦃ pk => leNat pk.val = cpuX25519Base o (wordsNat k.val) ⦄ := by
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.public_key]
  step with rind.x86_64.public_key_spec h hi k as ⟨pk, hpk⟩
  step with as_bytes_spec h pk as ⟨b, hb⟩
  rw [hb, hpk]

/-- `PrivateKey::from_private` keeps the public key of the scalar it is given. -/
theorem from_private_spec (h : Runs) (hi : CurveIfma o) (k : mid.x25519.PrivateKey) :
    high.agreement.PrivateKey.from_private x25519Algorithm k ⦃ key => x25519Key o (wordsNat k.val) key ⦄ := by
  unfold high.agreement.PrivateKey.from_private high.agreement.PrivateKey.from_pair
  step with public_key_spec h hi k as ⟨pk, hpk⟩
  exact ⟨rfl, hpk⟩

theorem random_spec (h : Runs) (r : core.result.Result Unit getrandom.error.Error)
    (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    mid.x25519.PrivateKey.new_random ⦃ key =>
      match (generalizing := false) r with
      | .Ok _ => ∃ k, key = core.result.Result.Ok k ∧ wordsNat k.val = leNat out.val
      | .Err _ => key = core.result.Result.Err error.Error.RngFailed ⦄ := by
  have hout : out.length = 32 := getrandom.fill_length hfill
  unfold mid.x25519.PrivateKey.new_random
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

/-- RFC 8410, including the optional RFC 5958 public-key check. -/
theorem load_pkcs8_spec (h : Runs) (hi : CurveIfma o) (der : Slice U8) :
    x25519Algorithm.from_pkcs8 () der ⦃ _ => True ⦄ := by
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.from_pkcs8,
    high.asn1.oid.id_X25519, high.pkcs8.decode_curve]
  step with new_secret_spec h
  step with rind.der.id_X25519_spec as ⟨o, _⟩
  step with rind.der.decode_curve_spec der _ as ⟨r, _⟩
  rcases r with ⟨scalar, pub⟩ | e
  · simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
    step with from_bytes_spec h scalar as ⟨r, _⟩
    rcases r with k | e
    · simp only [bind_ok]
      step with rind.x86_64.public_key_spec h hi k as ⟨pk, _⟩
      step with as_bytes_spec h pk as ⟨own, _⟩
      cases pub with
      | none => simp
      | some bytes =>
        simp only [lift, bind_ok]
        step with public_bytes_ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) rfl rfl bytes own.to_slice as ⟨b, _⟩
        cases b <;> simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp [resultOfDer, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end X25519

/-! ## The agreement API, `high::agreement` -/

/-- A generated X25519 key's scalar is the 32 bytes the random source drew,
read little-endian, and a failed draw is refused. The draw itself is outside
the functional spec. -/
theorem x25519_generate (h : Runs) (hi : CurveIfma o) (r : core.result.Result Unit getrandom.error.Error)
    (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.PrivateKey.generate x25519Algorithm ⦃ key =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key', key = core.result.Result.Ok key' ∧ x25519Key o (leNat out.val) key'
      | .Err _ => key = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.agreement.PrivateKey.generate
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.generate]
  step with X25519.random_spec h r out hfill as ⟨key, hkey⟩
  rcases r with _ | _ <;> simp only at hkey
  · obtain ⟨k, rfl, hk⟩ := hkey
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with X25519.from_private_spec h hi k as ⟨key, hkey⟩
    exact ⟨_, rfl, hk ▸ hkey⟩
  · subst hkey
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- An X25519 key loaded from its scalar is refused unless it is 32 bytes, and
otherwise is those bytes, read little-endian, as `x25519_generate`'s is the
random source's. -/
theorem x25519_from_scalar (h : Runs) (hi : CurveIfma o) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar x25519Algorithm b ⦃ key =>
      if b.length = 32 then ∃ key', key = core.result.Result.Ok key' ∧ x25519Key o (leNat b.val) key'
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.from_scalar]
  step with from_bytes_spec h b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, rfl, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with X25519.from_private_spec h hi k as ⟨key, hkey⟩
    exact ⟨_, rfl, hk ▸ hkey⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/- The typed loaders propagate errors before assembling a key. Only the
scalar loader needs to derive a public key, as PKCS#8 returns the pair. -/
private theorem agreement_from_scalar_panic_free {C Sk Pk Sh Sc : Type}
    (a : high.agreement.Algorithm C Sk Pk Sh Sc) (b : Slice U8)
    (load : a.from_scalar () b ⦃ _ => True ⦄)
    (derive : ∀ k, high.agreement.PrivateKey.from_private a k ⦃ _ => True ⦄) :
    PanicFree (high.agreement.PrivateKey.from_scalar a b) := by
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.agreement.PrivateKey.from_scalar
  apply WP.spec_bind load
  intro r _
  rcases r with k | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_bind (derive k)
    intro key _
    simp
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem agreement_from_pkcs8_panic_free {C Sk Pk Sh Sc : Type}
    (a : high.agreement.Algorithm C Sk Pk Sh Sc) (der : Slice U8)
    (load : a.from_pkcs8 () der ⦃ _ => True ⦄) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 a der) := by
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.agreement.PrivateKey.from_pkcs8 high.agreement.PrivateKey.from_pair
  apply WP.spec_bind load
  intro r _
  rcases r with ⟨k, pk⟩ | e <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem x25519_from_scalar_panic_free (h : Runs) (hi : CurveIfma o) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar x25519Algorithm b) :=
  agreement_from_scalar_panic_free x25519Algorithm b
    (WP.spec_mono (from_bytes_spec h b) fun _ _ => trivial)
    (fun k => WP.spec_mono (X25519.from_private_spec h hi k) fun _ _ => trivial)

theorem x25519_pkcs8_panic_free (h : Runs) (hi : CurveIfma o) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 x25519Algorithm der) :=
  agreement_from_pkcs8_panic_free x25519Algorithm der (X25519.load_pkcs8_spec h hi der)

/-- An X25519 key's public key: the u-coordinate of its scalar times the base
point, as RFC 7748's 32 little-endian bytes, which `x25519_generate` and
`x25519_from_scalar` show every key holds. -/
theorem x25519_public_key (key) (d : Nat) (hkey : x25519Key o d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key x25519Algorithm key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref x25519Algorithm pk) ⦃ b =>
      b.length = 32 ∧ leNat b.val = cpuX25519Base o d ⦄ := by
  simpa [high.agreement.PrivateKey.public_key, high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref,
    Array.Insts.CoreConvertAsRefSlice.as_ref, Array.val_to_slice] using hkey.2

/-- A peer's X25519 public key is any 32 bytes, kept as they are. -/
theorem x25519_public_key_new (h : Runs) (b : Slice U8) :
    high.agreement.PublicKey.new x25519Algorithm b ⦃ r =>
      if b.length = 32 then ∃ pk, r = .Ok pk ∧ pk.val = b.val
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PublicKey.new
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.parse_public_key]
  step with try_from_slice_spec h b as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl
  · obtain ⟨pk, rfl, hpk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with as_bytes_spec h pk as ⟨a, ha⟩
    exact ⟨a, rfl, leNat_inj _ _ (by simpa [Slice.length] using hl.symm) (ha.trans hpk)⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- An X25519 agreement with the peer's public key: refused for the all-zero
output of a small-order point, and otherwise RFC 7748's X25519 of this key's
scalar and the peer's u-coordinate. -/
theorem x25519_agree (h : Runs) (hi : CurveIfmaLadder o) (key) (peer) :
    high.agreement.PrivateKey.agree x25519Algorithm key peer ⦃ r =>
      if cpuX25519 o (wordsNat key.«private».val) (leNat peer.val) = 0 then
        r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok s ∧ leNat s.val = cpuX25519 o (wordsNat key.«private».val) (leNat peer.val) ⦄ := by
  unfold high.agreement.PrivateKey.agree
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.agree]
  step with public_from_array_spec h peer as ⟨pk, hpk⟩
  step with diffie_hellman_spec h hi key.«private» pk as ⟨r, hr⟩
  rw [hpk] at hr
  split_ifs at hr ⊢
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · obtain ⟨s, rfl, hs⟩ := hr
    simp [hs, core.result.Result.Insts.CoreOpsTry.branch]

/-- An agreement with the peer's encoded public key, through
`PublicKey::new`: refused unless it is 32 bytes, and otherwise
`x25519_agree` of its u-coordinate. -/
theorem x25519_new_agree (h : Runs) (hi : CurveIfmaLadder o) (key) (b : Slice U8) :
    high.agreement.PublicKey.new x25519Algorithm b ⦃ r =>
      if b.length = 32 then ∃ peer, r = .Ok peer ∧
        high.agreement.PrivateKey.agree x25519Algorithm key peer ⦃ r =>
          if cpuX25519 o (wordsNat key.«private».val) (leNat b.val) = 0 then
            r = .Err (.KeyRejected .SmallOrder)
          else ∃ s, r = .Ok s ∧ leNat s.val = cpuX25519 o (wordsNat key.«private».val) (leNat b.val) ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply WP.spec_mono (x25519_public_key_new h b)
  intro r hr
  by_cases hl : b.length = 32 <;> simp only [hl, ↓reduceIte] at hr ⊢
  · obtain ⟨peer, rfl, hb⟩ := hr
    refine ⟨peer, rfl, ?_⟩
    rw [← hb]
    exact x25519_agree h hi key peer
  · exact hr

/-- The shared secret's bytes are the ones `x25519_agree` states. -/
theorem x25519_shared_secret (s : Std.Array U8 32#usize) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref x25519Algorithm s ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.Insts.CoreConvertAsRefSlice.as_ref]

end rind.x86_64
