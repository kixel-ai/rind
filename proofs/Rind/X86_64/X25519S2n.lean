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

/-! ## The agreement API's X25519 impl, `high::agreement` -/

private theorem encode_public_s2n (h : Runs) (hc : NoCurveIfma) (k : mid.x25519.PrivateKey)
    (algorithm : high.agreement.Algorithm) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      x25519Peer pk (cpuX25519Base none (wordsNat k.val)) ∧
        high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
          b.length = 32 ∧ leNat b.val = cpuX25519Base none (wordsNat k.val) ⦄ ⦄ := by
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref low.generic.zeroise.ZeroableRef.new
  step with public_key_s2n h hc k as ⟨pk, hpk⟩
  step as ⟨a, ha⟩
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 32 := by simp
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨x, hx⟩
  refine ⟨⟨pk, rfl, hpk⟩, ?_⟩
  step as ⟨b, hb, hbl⟩
  have ha32 : (a.val).length = 32 := a.property
  refine ⟨by rw [hbl, hlen], ?_⟩
  have := take_setSlice! (Array.repeat 133#usize 0#u8).val a.val 0 (by
    have : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
    omega)
  rw [hb, Array.val_to_slice, hback, hx, Array.val_to_slice, hlen, List.slice]
  simp only [ha32, Nat.zero_add, List.take_zero, List.nil_append] at this
  simp only [List.drop_zero, Nat.sub_zero, this, ha, hpk, cpuX25519Base]

private theorem load_scalar_s2n (h : Runs) (hc : NoCurveIfma) (algorithm : high.agreement.Algorithm) (b : Slice U8) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Scalar b) ⦃ r =>
      if b.length = 32 then ∃ k pk, r = .Ok (k, pk) ∧ wordsNat k.val = leNat b.val ∧
        x25519Peer pk (cpuX25519Base none (wordsNat k.val)) ∧
        high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ e =>
          e.length = 32 ∧ leNat e.val = cpuX25519Base none (wordsNat k.val) ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.load
  step with from_bytes_spec h b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, rfl, hk⟩ := hr
    step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
    subst hcf
    simp only
    step with encode_public_s2n h hc k algorithm as ⟨pk, hpeer, hpk⟩
    exact ⟨k, pk, rfl, hk, hpeer, hpk⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem agree_s2n (h : Runs) (hi : NoLadderIfma) (k : mid.x25519.PrivateKey)
    (peer : high.agreement.PublicKey) (u : Nat) (hpeer : x25519Peer peer u) :
    high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      if rfcx25519 (wordsNat k.val) u = 0 then r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok (.X25519 s) ∧ leNat s.val = rfcx25519 (wordsNat k.val) u ⦄ := by
  obtain ⟨pk, hpt, hu⟩ := hpeer
  unfold high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.agree
  rw [hpt]
  step with diffie_hellman_s2n h hi k pk as ⟨r1, hr1⟩
  rw [hu] at hr1
  split_ifs at hr1 ⊢ with hz
  · subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · obtain ⟨sec, rfl, hsec⟩ := hr1
    simp [hsec, core.result.Result.Insts.CoreOpsTry.branch]

/-! ## The agreement API, `high::agreement`, through its dispatch -/

/-- `x25519_generate` where the AVX-512 IFMA check returns no token: a generated
key's scalar is the 32 bytes the random source drew, read little-endian, and a
failed draw is refused. -/
theorem x25519_generate_s2n (h : Runs)
    (hc : low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok none)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.PrivateKey.generate high.agreement.X25519 ⦃ key =>
      (r = .Ok () → ∃ key', key = core.result.Result.Ok key' ∧ x25519Key none (leNat out.val) key') ∧
        ∀ e, r = .Err e → key = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.agreement.PrivateKey.generate high.agreement.X25519 high.agreement.PrivateKey.generate_on
  simp only
  step with random_spec h r out hfill as ⟨key, hkey⟩
  rcases r with _ | _ <;> simp only at hkey
  · obtain ⟨k, rfl, hk⟩ := hkey
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with encode_public_s2n h hc k _ as ⟨pk, hpeer, hpk⟩
    simp only [high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.wrap, bind_ok, WP.spec_ok]
    exact ⟨⟨_, rfl, hk ▸ private_key_spec k pk hpeer hpk⟩, by simp⟩
  · subst hkey
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `x25519_from_scalar` where the AVX-512 IFMA check returns no token: a key is
refused unless it is 32 bytes, and otherwise is those bytes, read
little-endian. -/
theorem x25519_from_scalar_s2n (h : Runs)
    (hc : low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok none) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar high.agreement.X25519 b ⦃ key =>
      if b.length = 32 then ∃ key', key = core.result.Result.Ok key' ∧ x25519Key none (leNat b.val) key'
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar high.agreement.X25519 high.agreement.PrivateKey.load
    high.agreement.PrivateKey.load_on
  simp only
  step with load_scalar_s2n h hc _ b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, pk, rfl, hk, hpeer, hpk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.wrap, uncurry_apply_pair,
      WP.spec_ok]
    exact ⟨_, rfl, hk ▸ private_key_spec k pk hpeer hpk⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `x25519_public_key` where the AVX-512 IFMA check returns no token, of the
keys `x25519_generate_s2n` and `x25519_from_scalar_s2n` make. -/
theorem x25519_public_key_s2n (key : high.agreement.PrivateKey) (d : Nat) (hkey : x25519Key none d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      b.length = 32 ∧ leNat b.val = rfcx25519 d 9 ⦄ :=
  x25519_public_key key d hkey

/-- `x25519_agree_peer` where neither IFMA check returns a token: a validated X25519
peer public key is refused for the all-zero output of a small-order point, and
otherwise gives RFC 7748's X25519 of this key's scalar and the peer's
u-coordinate. -/
theorem x25519_agree_peer_s2n (h : Runs)
    (hc : low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok none)
    (ha : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = ok none)
    (key : high.agreement.PrivateKey)
    (k : mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : high.agreement.PublicKey) (u : Nat) (hpeer : x25519Peer peer u) :
    high.agreement.PrivateKey.agree key peer ⦃ r =>
      if rfcx25519 (wordsNat k.val) u = 0 then
        r = .Err (.KeyRejected .SmallOrder)
      else ∃ s, r = .Ok (.X25519 s) ∧ leNat s.val = rfcx25519 (wordsNat k.val) u ⦄ := by
  unfold high.agreement.PrivateKey.agree
  rw [hk]
  step with agree_s2n h ⟨hc, ha⟩ k peer u hpeer as ⟨r, hr⟩
  split_ifs at hr ⊢ <;> first
    | (subst hr; simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
    | (obtain ⟨s, rfl, hs⟩ := hr; simp [hs, core.result.Result.Insts.CoreOpsTry.branch])

/-- `x25519_agree` where neither IFMA check returns a token. -/
theorem x25519_agree_s2n (h : Runs)
    (hc : low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok none)
    (ha : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = ok none)
    (key : high.agreement.PrivateKey)
    (k : mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.X25519 bytes ⦃ r =>
      if bytes.length = 32 then
        ∃ peer, r = .Ok peer ∧
          high.agreement.PrivateKey.agree key peer ⦃ res =>
            if rfcx25519 (wordsNat k.val) (leNat bytes.val) = 0 then
              res = .Err (.KeyRejected .SmallOrder)
            else ∃ s, res = .Ok (.X25519 s) ∧
              leNat s.val = rfcx25519 (wordsNat k.val) (leNat bytes.val) ⦄
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  apply WP.spec_mono (x25519_public_key_new h bytes)
  intro r hr
  by_cases hl : bytes.length = 32 <;> simp only [hl, ↓reduceIte] at hr ⊢
  · obtain ⟨peer, rfl, -, hpeer, -⟩ := hr
    exact ⟨peer, rfl, x25519_agree_peer_s2n h hc ha key k hk peer _ hpeer⟩
  · exact hr

end rind.x86_64
