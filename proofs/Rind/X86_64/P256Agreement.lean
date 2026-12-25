module
public import Rind.X86_64.P256
public import Rind.X86_64.Dispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-! The agreement API for P-256, over the curve proof and the shared dispatch model. -/

namespace rind.x86_64

/-- P-256 ECDH's outcome, for scalar `k` and the peer's encoded key: refused
unless it is an X9.62 uncompressed point on the curve, with coordinates below
`p256`, and otherwise the x-coordinate of `k` times that point, or a fault
unless that is a finite point on the curve. -/
def p256Agreement (k : Nat) (peer : List U8) (r : core.result.Result high.agreement.Secret error.Error) :
    Prop :=
  match peer.head? with
  | none => r = .Err (.KeyRejected .WrongLength)
  | some b0 =>
    if b0 = 4#u8 then
      if peer.length = 65 then
        if p256OnCurve (some (x962Coords peer)) then
          match p256Pow (some (x962Coords peer)) k with
          | some (x, y) =>
            if p256OnCurve (some (x, y)) then ∃ s, r = .Ok (.P256 s) ∧ beNat s.val = x
            else r = .Err .Fault
          | none => r = .Err .Fault
        else r = .Err (.KeyRejected .NotOnCurve)
      else r = .Err (.KeyRejected .WrongLength)
    else r = .Err (.KeyRejected .Compressed)

/-- `key` is a P-256 key whose scalar is `d`, holding its public key: X9.62's
uncompressed encoding of `d` times the generator. -/
def p256Key (d : Nat) (key : high.agreement.PrivateKey) : Prop :=
  ∃ k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey, key.«private» = .P256 k ∧
    wordsNat k.key.scalar.val = d ∧
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref key.«public» ⦃ b =>
      p256PublicKey d b.val ⦄

/-- P-256 key generation's outcome, for the system source's successive
draws: a `p256Key` whose scalar is the first of `n` draws, from the `i`th,
whose bytes, read big-endian, are in [1, n), unless a draw fails first;
refused if none is. -/
def p256Keygen (draws : Nat → P256.Draw) (i : Nat) :
    Nat → core.result.Result high.agreement.PrivateKey error.Error → Prop
  | 0, key => key = .Err .RngFailed
  | n + 1, key =>
    match draws i with
    | (.Err _, _) => key = .Err .RngFailed
    | (.Ok _, out) =>
      if 0 < beNat out.val.val ∧ beNat out.val.val < n256 then
        ∃ key', key = .Ok key' ∧ p256Key (beNat out.val.val) key'
      else p256Keygen draws (i + 1) n key

namespace P256

theorem encode_public_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.PrivateKey) (algorithm : high.agreement.Algorithm)
    (hk : wordsNat k.scalar.val < n256) (x y : Nat) (hq : p256Pow p256G (wordsNat k.scalar.val) = some (x, y))
    (hc : p256OnCurve (some (x, y))) :
    high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        b.length = 65 ∧ b.val.head? = some 4#u8 ∧ x962Coords b.val = (x, y) ⦄ ⦄ := by
  unfold high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref low.generic.zeroise.ZeroableRef.new
  step with public_key_uncompressed_spec h hvg k hk x y hq hc as ⟨a, ha4, hac⟩
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 65 := by simp
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨x', hx⟩
  step as ⟨b, hb, hbl⟩
  have ha65 : (a.val).length = 65 := a.property
  have hz : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
  have hbv : b.val = a.val := by
    have := take_setSlice! (Array.repeat 133#usize 0#u8).val a.val 0 (by omega)
    rw [hb, Array.val_to_slice, hback, hx, Array.val_to_slice, hlen, List.slice]
    simp only [ha65, Nat.zero_add, List.take_zero, List.nil_append] at this
    simp only [List.drop_zero, Nat.sub_zero, this]
  refine ⟨by rw [hbl, hlen], ?_, ?_⟩
  · rw [hbv]; exact ha4
  · rw [hbv]; exact hac

/-- An encoded public key, as `encode_public_spec` states it, is `p256PublicKey`'s. -/
theorem public_key_of_coords (d x y : Nat) (hq : p256Pow p256G d = some (x, y))
    (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      b.length = 65 ∧ b.val.head? = some 4#u8 ∧ x962Coords b.val = (x, y) ⦄) :
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      p256PublicKey d b.val ⦄ :=
  WP.spec_mono hpk fun b ⟨hl, h4, hxy⟩ => ⟨hl, h4, by rw [hq, hxy]⟩

/-- The public key `encode_public` computes for a scalar in [1, n). -/
theorem encode_public_key_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.PrivateKey) (algorithm : high.agreement.Algorithm)
    (hk0 : 0 < wordsNat k.scalar.val) (hk : wordsNat k.scalar.val < n256) :
    high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        p256PublicKey (wordsNat k.scalar.val) b.val ⦄ ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := g_mult _ hk0 hk
  exact WP.spec_mono (encode_public_spec h hvg k algorithm hk x y hq hc)
    fun pk hpk => public_key_of_coords _ x y hq pk hpk

/-- `p256Agree`'s fields, which the theorems below rewrite to, so `step` finds
their specs. -/
theorem p256Agree_random : high.agreement.p256Agree.random = mid.p256.PrivateKey.generate := rfl

theorem p256Agree_load :
    high.agreement.p256Agree.load = high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.load := rfl

theorem p256Agree_encode_public :
    high.agreement.p256Agree.encode_public =
      high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_public := rfl

/-- A key and its public key, as `Keyed::private_key` keeps them, is a `p256Key`. -/
theorem private_key_spec (k : mid.p256.PrivateKey) (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      p256PublicKey (wordsNat k.scalar.val) b.val ⦄) :
    high.agreement.Keyed.private_key high.agreement.p256Agree k pk ⦃ key =>
      p256Key (wordsNat k.scalar.val) key ⦄ := by
  simp only [high.agreement.Keyed.private_key, high.agreement.p256Agree,
    high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.wrap, bind_ok, WP.spec_ok]
  exact ⟨{ key := k, ops := () }, rfl, rfl, hpk⟩

/-- A scalar `generate_loop` returns is in [1, n), and is `p256Keygen`'s with
any public key a `p256Key` holds for it. -/
theorem drawKeygen_ok (draws : Nat → P256.Draw)
    (n i : Nat) (k : mid.p256.PrivateKey) (hr : drawKeygen draws i n (.Ok k)) :
    0 < wordsNat k.scalar.val ∧ wordsNat k.scalar.val < n256 ∧
      ∀ key, p256Key (wordsNat k.scalar.val) key → p256Keygen draws i n (.Ok key) := by
  induction n generalizing i with
  | zero => simp [drawKeygen] at hr
  | succ n ih =>
    simp only [drawKeygen] at hr
    simp only [p256Keygen]
    rcases hd : draws i with ⟨res, out⟩
    simp only [hd] at hr ⊢
    rcases res with _ | _
    · simp only at hr ⊢
      split_ifs at hr ⊢ with hrange
      · obtain ⟨k', hk', hk⟩ := hr
        cases hk'
        rw [hk]
        exact ⟨hrange.1, hrange.2, fun key hkey => ⟨key, rfl, hkey⟩⟩
      · exact ih (i + 1) hr
    · simp at hr

/-- A failure `generate_loop` returns is `p256Keygen`'s. -/
theorem drawKeygen_err (draws : Nat → P256.Draw)
    (n i : Nat) (e : error.Error) (hr : drawKeygen draws i n (.Err e)) :
    p256Keygen draws i n (.Err e) := by
  induction n generalizing i with
  | zero => simpa [drawKeygen, p256Keygen] using hr
  | succ n ih =>
    simp only [drawKeygen] at hr
    simp only [p256Keygen]
    rcases hd : draws i with ⟨res, out⟩
    simp only [hd] at hr ⊢
    rcases res with _ | _
    · simp only at hr ⊢
      split_ifs at hr ⊢
      · obtain ⟨k, hk, -⟩ := hr
        cases hk
      · exact ih (i + 1) hr
    · simpa using hr

theorem load_scalar_spec (h : Runs) (hvg : RunsP256) (algorithm : high.agreement.Algorithm) (b : Slice U8) :
    high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Scalar b) ⦃ r =>
      if b.length = 32 then
        if 0 < beNat b.val ∧ beNat b.val < n256 then
          ∃ k pk, r = .Ok (k, pk) ∧ wordsNat k.scalar.val = beNat b.val ∧
            high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b' =>
              p256PublicKey (beNat b.val) b'.val ⦄
        else r = .Err (.KeyRejected .ScalarOutOfRange)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.load
  step as ⟨_⟩
  by_cases hl : b.length = 32
  · have hlen : Slice.len b = mid.p256.Scalar.BYTES := by
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, Slice.length, mid.p256.Scalar.BYTES] using hl
    simp only [hlen, ↓reduceIte, hl]
    step with from_bytes_spec b as ⟨r, hr⟩
    split_ifs at hr ⊢ with hrange
    · obtain ⟨k, rfl, hk⟩ := hr
      step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      simp only
      step with encode_public_key_spec h hvg k algorithm (hk ▸ hrange.1) (hk ▸ hrange.2) as ⟨pk, hpk⟩
      exact ⟨k, pk, rfl, hk, hk ▸ hpk⟩
    · subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have hlen : ¬ Slice.len b = mid.p256.Scalar.BYTES := by
      intro h'
      exact hl (by simpa [Slice.len, Slice.length, mid.p256.Scalar.BYTES] using congrArg UScalar.val h')
    simp [hlen, hl, error.Error.Insts.CoreConvertFromKeyFormatError.from]

end P256

open P256

/-! ## The agreement API, `high::agreement`, through the modelled dispatch -/

/-- A generated P-256 key's scalar is the first of up to 64 draws from the
system source whose bytes, read big-endian, are in [1, n), and key generation
is refused if a draw fails before one is, or none is. The draws themselves are
outside the functional spec. -/
theorem p256_generate /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP256) (draws : Nat → P256.Draw)
    (hdraw : ∀ i, mid.p256.PrivateKey.draw i (Array.repeat 32#usize 0#u8).to_slice = ok (draws i)) :
    high.agreement.PrivateKey.generate /- armv7: x25519 -/ high.agreement.ECDH_P256 ⦃ key => p256Keygen draws 0 64 key ⦄ := by
  unfold high.agreement.PrivateKey.generate high.agreement.ECDH_P256 high.agreement.Algorithm.generate
    high.agreement.Keyed.generate
  simp only [p256Agree_random]
  unfold mid.p256.PrivateKey.generate
  step as ⟨_⟩
  step with generate_loop_spec draws hdraw 64 0 as ⟨r, hr⟩
  rcases r with k | e
  · obtain ⟨hk0, hk, hkey⟩ := drawKeygen_ok draws 64 0 k hr
    simp only [p256Agree_encode_public]
    step with encode_public_key_spec h hvg k _ hk0 hk as ⟨pk, hpk⟩
    step with private_key_spec k pk hpk as ⟨key, hkey'⟩
    exact hkey key hkey'
  · simp only [WP.spec_ok]
    exact drawKeygen_err draws 64 0 e hr

/-- A P-256 key loaded from its scalar is refused unless it is 32 bytes and,
read big-endian, in [1, n), and otherwise is that scalar, as
`p256_generate`'s is a draw's. -/
theorem p256_from_scalar /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP256) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar /- armv7: x25519 -/ high.agreement.ECDH_P256 b ⦃ key =>
      if b.length = 32 then
        if 0 < beNat b.val ∧ beNat b.val < n256 then
          ∃ key', key = .Ok key' ∧ p256Key (beNat b.val) key'
        else key = core.result.Result.Err (.KeyRejected .ScalarOutOfRange)
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar high.agreement.ECDH_P256 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  simp only [p256Agree_load]
  step with load_scalar_spec h hvg _ b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, pk, rfl, hk, hpk⟩ := hr
    simp only
    step with private_key_spec k pk (hk ▸ hpk) as ⟨key', hkey'⟩
    exact ⟨key', rfl, hk ▸ hkey'⟩
  · subst hr
    simp
  · subst hr
    simp

/-- A P-256 key's public key: X9.62's uncompressed encoding of its scalar
times the generator, which `p256_generate` and `p256_from_scalar` show every
key holds. -/
theorem p256_public_key (key : high.agreement.PrivateKey) (d : Nat) (hkey : p256Key d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      p256PublicKey d b.val ⦄ := by
  obtain ⟨_, _, _, hpk⟩ := hkey
  simpa [high.agreement.PrivateKey.public_key] using hpk

namespace P256

theorem agree_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.PrivateKey) (hk : wordsNat k.scalar.val < n256)
    (peer : Slice U8) :
    high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      p256Agreement (wordsNat k.scalar.val) peer.val r ⦄ := by
  unfold high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.agree p256Agreement
  step with public_from_x962_spec h peer as ⟨r, hr⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rcases hb : peer.val.head? with _ | b0
  · simp only [hb] at hr
    subst hr
    simp
  · simp only [hb] at hr ⊢
    by_cases h4 : b0 = 4#u8 <;> simp only [h4, ↓reduceIte] at hr ⊢
    · by_cases hl : peer.length = 65 <;> simp only [hl, ↓reduceIte] at hr ⊢
      · by_cases hon : p256OnCurve (some (x962Coords peer.val)) <;> simp only [hon, ↓reduceIte] at hr ⊢
        · obtain ⟨pk, rfl, hpk⟩ := hr
          simp only
          step with diffie_hellman_spec h hvg k pk _ hk hon hpk as ⟨r1, hr1⟩
          rcases hq : p256Pow (some (x962Coords peer.val)) (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;>
            simp only [hq] at hr1 ⊢
          · subst hr1; simp
          · by_cases hc : p256OnCurve (some (x, y)) <;> simp only [hc, ↓reduceIte] at hr1 ⊢
            · obtain ⟨s, rfl, hs⟩ := hr1
              simp [hs]
            · subst hr1; simp
        · subst hr; simp
      · subst hr; simp
    · subst hr; simp

end P256

open P256

/-! ## The agreement API, `high::agreement`, through the modelled dispatch -/

/-- A P-256 agreement with the peer's encoded public key: `p256Agreement` of
this key's scalar, which `hd` holds below n, as `drawKeygen_ok` proves of a
generated key and `from_bytes_spec` of one loaded from big-endian bytes of
any length, as a PKCS#8 or SEC 1 load is (`p256_from_pkcs8`,
`p256_from_sec1`). Its fault case never happens for a scalar in [1, n) if
every finite point has order n, which `rind.spec.p256_order` proves for every
finite on-curve point, though this theorem does not yet use it to rule the
fault out. -/
theorem p256_agree /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP256) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.key.scalar.val < n256) (peer : Slice U8) :
    high.agreement.PrivateKey.agree /- armv7: x25519 -/ key peer ⦃ r =>
      p256Agreement (wordsNat k.key.scalar.val) peer.val r ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with agree_spec h hvg k.key hd peer as ⟨r, hr⟩
  rcases r with s | e <;> simpa using hr

/-- The shared secret's bytes are the ones `p256_agree` states. -/
theorem p256_shared_secret (s : mid.p256.SharedSecret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (.P256 s) ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice]

end rind.x86_64
