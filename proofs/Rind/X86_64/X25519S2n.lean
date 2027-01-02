module
public import Rind.X86_64.X25519Agreement
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curve25519 rind.x86_64.curves

/-!
# X25519 on CPUs without AVX-512 IFMA or AVX-IFMA

`Rind.X86_64.X25519Agreement` proves the agreement API on every x86_64 CPU at
once, so its theorems rest on pyca/verified-garbage's routines too. Where both
IFMA checks return none, X25519 runs only s2n-bignum's routines. These theorems
state the same results there, and their proofs reach no other routine: each step
that depends on the dispatch is proven again over `curve25519_x25519_s2n` and
`curve25519_x25519base_s2n`, and the rest are the shared lemmas.
-/

namespace rind.x86_64

-- `impl Algorithm for X25519`, which the API's generic functions call.
open rind.x86_64.curves.high.agreement.X25519.Insts renaming RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832 → x25519Algorithm

/-- Neither IFMA check returns a token, so X25519 runs s2n-bignum's routines. -/
private abbrev NoLadderIfma : Prop := NoCurveIfma ∧ NoAvxIfma

private theorem curve25519_x25519_s2n (h : Runs) (hi : NoLadderIfma) (res scalar point : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) (wordsNat point.val) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  obtain ⟨hc, ha⟩ := hi
  unfold NoCurveIfma at hc
  unfold NoAvxIfma AvxIfma at ha
  unfold low.x86_64.adx_mux.curve25519_x25519
  rw [hc, ha, ht]
  cases t
  · simpa using curve25519_x25519_alt_spec res scalar point
  · simpa using curve25519_x25519_spec res scalar point

private theorem curve25519_x25519base_s2n (h : Runs) (hc : NoCurveIfma) (res scalar : Std.Array U64 4#usize) :
    low.x86_64.adx_mux.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) 9 ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := h
  unfold NoCurveIfma at hc
  unfold low.x86_64.adx_mux.curve25519_x25519base
  rw [hc, ht]
  cases t
  · simpa using curve25519_x25519base_alt_spec res scalar
  · simpa using curve25519_x25519base_spec res scalar

/-! ## `mid::x25519` -/

private theorem public_key_s2n (h : Runs) (hc : NoCurveIfma) (k : mid.x25519.PrivateKey) :
    mid.x25519.PrivateKey.public_key k ⦃ pk => wordsNat pk.val = rfcx25519 (wordsNat k.val) 9 ⦄ := by
  unfold mid.x25519.PrivateKey.public_key low.ct.into_public
  step
  step with curve25519_x25519base_s2n h hc as ⟨r, hr⟩
  exact hr

private theorem diffie_hellman_s2n (h : Runs) (hi : NoLadderIfma) (k : mid.x25519.PrivateKey)
    (peer : mid.x25519.PublicKey) :
    mid.x25519.PrivateKey.diffie_hellman k peer ⦃ r =>
      if rfcx25519 (wordsNat k.val) (wordsNat peer.val) = 0 then r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok s ∧ leNat s.val = rfcx25519 (wordsNat k.val) (wordsNat peer.val) ⦄ := by
  unfold mid.x25519.PrivateKey.diffie_hellman low.ct.into_public
  step
  step with curve25519_x25519_s2n h hi as ⟨res1, res1_post⟩
  step*
  · have hz : wordsNat s1.val = 0 := by rw [s1_post, Array.val_to_slice, wordsNat_ZERO]
    rw [s_post, Array.val_to_slice, res1_post, hz] at b1_post
    simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from]
    simp_all
  · have hz : wordsNat s1.val = 0 := by rw [s1_post, Array.val_to_slice, wordsNat_ZERO]
    rw [s_post, Array.val_to_slice, res1_post, hz] at b1_post
    simp_all

/-! ## The agreement API, `high::agreement` -/

private theorem from_private_s2n (h : Runs) (hc : NoCurveIfma) (k : mid.x25519.PrivateKey) :
    high.agreement.PrivateKey.from_private x25519Algorithm k ⦃ key => x25519Key none (wordsNat k.val) key ⦄ := by
  unfold high.agreement.PrivateKey.from_private high.agreement.PrivateKey.from_pair
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.public_key]
  step with public_key_s2n h hc k as ⟨pk, hpk⟩
  step with as_bytes_spec h pk as ⟨b, hb⟩
  exact ⟨rfl, hb.trans hpk⟩

/-- `x25519_generate` where the AVX-512 IFMA check returns no token: a generated
key's scalar is the 32 bytes the random source drew, read little-endian, and a
failed draw is refused. -/
theorem x25519_generate_s2n (h : Runs)
    (hc : low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok none)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.PrivateKey.generate x25519Algorithm ⦃ key =>
      (r = .Ok () → ∃ key', key = core.result.Result.Ok key' ∧ x25519Key none (leNat out.val) key') ∧
        ∀ e, r = .Err e → key = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.agreement.PrivateKey.generate
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.generate]
  step with X25519.random_spec h r out hfill as ⟨key, hkey⟩
  rcases r with _ | _ <;> simp only at hkey
  · obtain ⟨k, rfl, hk⟩ := hkey
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with from_private_s2n h hc k as ⟨key, hkey⟩
    exact ⟨⟨_, rfl, hk ▸ hkey⟩, by simp⟩
  · subst hkey
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `x25519_from_scalar` where the AVX-512 IFMA check returns no token: a key is
refused unless it is 32 bytes, and otherwise is those bytes, read
little-endian. -/
theorem x25519_from_scalar_s2n (h : Runs)
    (hc : low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok none) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar x25519Algorithm b ⦃ key =>
      if b.length = 32 then ∃ key', key = core.result.Result.Ok key' ∧ x25519Key none (leNat b.val) key'
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.from_scalar]
  step with from_bytes_spec h b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, rfl, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with from_private_s2n h hc k as ⟨key, hkey⟩
    exact ⟨_, rfl, hk ▸ hkey⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `x25519_public_key` where the AVX-512 IFMA check returns no token, of the
keys `x25519_generate_s2n` and `x25519_from_scalar_s2n` make. -/
theorem x25519_public_key_s2n (key) (d : Nat) (hkey : x25519Key none d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key x25519Algorithm key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref x25519Algorithm pk) ⦃ b =>
      b.length = 32 ∧ leNat b.val = rfcx25519 d 9 ⦄ :=
  x25519_public_key key d hkey

/-- `x25519_agree` where neither IFMA check returns a token: refused for the
all-zero output of a small-order point, and otherwise RFC 7748's X25519 of this
key's scalar and the peer's u-coordinate. `x25519_public_key_new`, which every
CPU shares, says what the peer's encoding gives. -/
theorem x25519_agree_s2n (h : Runs)
    (hc : low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok none)
    (ha : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = ok none)
    (key) (peer) :
    high.agreement.PrivateKey.agree x25519Algorithm key peer ⦃ r =>
      if rfcx25519 (wordsNat key.«private».val) (leNat peer.val) = 0 then
        r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok s ∧ leNat s.val = rfcx25519 (wordsNat key.«private».val) (leNat peer.val) ⦄ := by
  unfold high.agreement.PrivateKey.agree
  simp only [high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832.agree]
  step with public_from_array_spec h peer as ⟨pk, hpk⟩
  step with diffie_hellman_s2n h ⟨hc, ha⟩ key.«private» pk as ⟨r, hr⟩
  rw [hpk] at hr
  split_ifs at hr ⊢
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · obtain ⟨s, rfl, hs⟩ := hr
    simp [hs, core.result.Result.Insts.CoreOpsTry.branch]

end rind.x86_64
