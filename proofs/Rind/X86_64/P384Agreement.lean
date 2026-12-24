module
public import Rind.X86_64.P384Keygen
public import Rind.X86_64.Dispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-! The agreement API for P-384, over the curve proof and the shared dispatch model. -/

set_option exponentiation.threshold 400

namespace rind.x86_64

/-- P-384 ECDH's outcome, for scalar `k` and the peer's point `P`, which
`PublicKey::new` checked on the curve: the x-coordinate of `k` times `P`, or
a fault unless that is a finite point on the curve. -/
def p384Agreement (k : Nat) (P : nist.Point) (r : core.result.Result high.agreement.Secret error.Error) :
    Prop :=
  match p384Pow P k with
  | some (x, y) =>
    if p384OnCurve (some (x, y)) then ∃ s, r = .Ok (.P384 s) ∧ beNat s.val = x
    else r = .Err .Fault
  | none => r = .Err .Fault

/-- `peer` holds P-384's point `P`, on the curve, as every key
`PublicKey::new` and `PrivateKey::public_key` build holds its point. -/
def p384Peer (peer : high.agreement.PublicKey) (P : nist.Point) : Prop :=
  ∃ pk, peer.point = .P384 pk ∧ p384OnCurve P ∧ p384Represents2 P (pairNat6 pk.point.xy.val)

/-- `key` is a P-384 key whose scalar is `d`, holding its public key: X9.62's
uncompressed encoding of `d` times the generator. -/
def p384Key (d : Nat) (key : high.agreement.PrivateKey) : Prop :=
  ∃ k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey, key.«private» = .P384 k ∧
    wordsNat k.key.scalar.val = d ∧
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref key.«public» ⦃ b =>
      p384PublicKey d b.val ⦄

/-- P-384 key generation's outcome, for the system source's successive
draws: a `p384Key` whose scalar is the first of `n` draws, from the `i`th,
whose bytes, read big-endian, are in [1, n), unless a draw fails first;
refused if none is. -/
def p384Keygen (draws : Nat → P384.Draw) (i : Nat) :
    Nat → core.result.Result high.agreement.PrivateKey error.Error → Prop
  | 0, key => key = .Err .RngFailed
  | n + 1, key =>
    match draws i with
    | (.Err _, _) => key = .Err .RngFailed
    | (.Ok _, out) =>
      if 0 < beNat out.val.val ∧ beNat out.val.val < n384 then
        ∃ key', key = .Ok key' ∧ p384Key (beNat out.val.val) key'
      else p384Keygen draws (i + 1) n key

namespace P384

theorem encode_public_spec (h : Runs) (hvg : RunsP384) (k : mid.p384.PrivateKey) (algorithm : high.agreement.Algorithm)
    (x y : Nat) (hk : wordsNat k.scalar.val < n384) (hq : p384Pow p384G (wordsNat k.scalar.val) = some (x, y))
    (hc : p384OnCurve (some (x, y))) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        b.length = 97 ∧ b.val.head? = some 4#u8 ∧ p384Coords b.val = (x, y) ⦄ ⦄ := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref low.generic.zeroise.ZeroableRef.new
    mid.p384.PublicKey.as_bytes_uncompressed
  step with public_key_spec h hvg k x y hk hq hc as ⟨pk, hrep⟩
  obtain ⟨hpx, hpy, hpk⟩ := hrep
  step with new_public_spec h as ⟨_, _⟩
  step with as_bytes_uncompressed_spec h pk.point hpx hpy as ⟨a, ha4, hac⟩
  have hac : p384Coords a.val = (x, y) := hac.trans (Option.some.inj hpk)
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 97 := by simp
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨x', hx⟩
  step as ⟨b, hb, hbl⟩
  have ha97 : (a.val).length = 97 := a.property
  have hz : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
  have hbv : b.val = a.val := by
    have := take_setSlice! (Array.repeat 133#usize 0#u8).val a.val 0 (by omega)
    rw [hb, Array.val_to_slice, hback, hx, Array.val_to_slice, hlen, List.slice]
    simp only [ha97, Nat.zero_add, List.take_zero, List.nil_append] at this
    simp only [List.drop_zero, Nat.sub_zero, this]
  refine ⟨by rw [hbl, hlen], ?_, ?_⟩
  · rw [hbv]; exact ha4
  · rw [hbv]; exact hac

/-- An encoded public key, as `encode_public_spec` states it, is `p384PublicKey`'s. -/
theorem public_key_of_coords (d x y : Nat) (hq : p384Pow p384G d = some (x, y))
    (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      b.length = 97 ∧ b.val.head? = some 4#u8 ∧ p384Coords b.val = (x, y) ⦄) :
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      p384PublicKey d b.val ⦄ :=
  WP.spec_mono hpk fun b ⟨hl, h4, hxy⟩ => ⟨hl, h4, by rw [hq, hxy]⟩

/-- The public key `encode_public` computes for a scalar in [1, n). -/
theorem encode_public_key_spec (h : Runs) (hvg : RunsP384) (k : mid.p384.PrivateKey) (algorithm : high.agreement.Algorithm)
    (hk0 : 0 < wordsNat k.scalar.val) (hk : wordsNat k.scalar.val < n384) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        p384PublicKey (wordsNat k.scalar.val) b.val ⦄ ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := p384_g_mult _ hk0 hk
  exact WP.spec_mono (encode_public_spec h hvg k algorithm x y hk hq hc)
    fun pk hpk => public_key_of_coords _ x y hq pk hpk

/-- `p384Agree`'s fields, which the theorems below rewrite to, so `step` finds
their specs. -/
theorem p384Agree_random : high.agreement.p384Agree.random = mid.p384.PrivateKey.generate := rfl

/-- The translated `Agree::random` calls `new_random`, which
`Rind.X86_64.P384Dispatch` models as `generate`, so `p384Agree` replaces only that
call: a change to the macro's `random` fails here. -/
theorem p384Agree_translated_random :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.random = mid.p384.PrivateKey.new_random := rfl

theorem p384Agree_load :
    high.agreement.p384Agree.load = high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.load := rfl

theorem p384Agree_encode_public :
    high.agreement.p384Agree.encode_public =
      high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public := rfl

/-- A key and its public key, as `Keyed::private_key` keeps them, is a `p384Key`. -/
theorem private_key_spec (k : mid.p384.PrivateKey) (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      p384PublicKey (wordsNat k.scalar.val) b.val ⦄) :
    high.agreement.Keyed.private_key high.agreement.p384Agree k pk ⦃ key =>
      p384Key (wordsNat k.scalar.val) key ⦄ := by
  simp only [high.agreement.Keyed.private_key, high.agreement.p384Agree,
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.wrap, bind_ok, WP.spec_ok]
  exact ⟨{ key := k, ops := () }, rfl, rfl, hpk⟩

/-- A scalar `generate_loop` returns is in [1, n), and is `p384Keygen`'s with
any public key a `p384Key` holds for it. -/
theorem drawKeygen_ok (draws : Nat → P384.Draw)
    (n i : Nat) (k : mid.p384.PrivateKey) (hr : drawKeygen draws i n (.Ok k)) :
    0 < wordsNat k.scalar.val ∧ wordsNat k.scalar.val < n384 ∧
      ∀ key, p384Key (wordsNat k.scalar.val) key → p384Keygen draws i n (.Ok key) := by
  induction n generalizing i with
  | zero => simp [drawKeygen] at hr
  | succ n ih =>
    simp only [drawKeygen] at hr
    simp only [p384Keygen]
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

/-- A failure `generate_loop` returns is `p384Keygen`'s. -/
theorem drawKeygen_err (draws : Nat → P384.Draw)
    (n i : Nat) (e : error.Error) (hr : drawKeygen draws i n (.Err e)) :
    p384Keygen draws i n (.Err e) := by
  induction n generalizing i with
  | zero => simpa [drawKeygen, p384Keygen] using hr
  | succ n ih =>
    simp only [drawKeygen] at hr
    simp only [p384Keygen]
    rcases hd : draws i with ⟨res, out⟩
    simp only [hd] at hr ⊢
    rcases res with _ | _
    · simp only at hr ⊢
      split_ifs at hr ⊢
      · obtain ⟨k, hk, -⟩ := hr
        cases hk
      · exact ih (i + 1) hr
    · simpa using hr

theorem load_scalar_spec (h : Runs) (hvg : RunsP384) (algorithm : high.agreement.Algorithm) (b : Slice U8) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Scalar b) ⦃ r =>
      if b.length = 48 then
        if 0 < beNat b.val ∧ beNat b.val < n384 then
          ∃ k pk, r = .Ok (k, pk) ∧ wordsNat k.scalar.val = beNat b.val ∧
            high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b' =>
              p384PublicKey (beNat b.val) b'.val ⦄
        else r = .Err (.KeyRejected .ScalarOutOfRange)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.load
  step as ⟨_⟩
  by_cases hl : b.length = 48
  · have hlen : Slice.len b = mid.p384.Scalar.BYTES := by
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, Slice.length, mid.p384.Scalar.BYTES] using hl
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
  · have hlen : ¬ Slice.len b = mid.p384.Scalar.BYTES := by
      intro h'
      exact hl (by simpa [Slice.len, Slice.length, mid.p384.Scalar.BYTES] using congrArg UScalar.val h')
    simp [hlen, hl, error.Error.Insts.CoreConvertFromKeyFormatError.from]

end P384

open P384

/-! ## The agreement API, `high::agreement`, through the modelled dispatch -/

/-- A generated P-384 key's scalar is the first of up to 64 draws from the
system source whose bytes, read big-endian, are in [1, n), and key generation
is refused if a draw fails before one is, or none is. The draws themselves are
outside the functional spec. -/
theorem p384_generate (h : Runs) (hvg : RunsP384) (draws : Nat → P384.Draw)
    (hdraw : ∀ i, mid.p384.PrivateKey.draw i (Array.repeat 48#usize 0#u8).to_slice = ok (draws i)) :
    high.agreement.PrivateKey.generate high.agreement.ECDH_P384 ⦃ key => p384Keygen draws 0 64 key ⦄ := by
  unfold high.agreement.PrivateKey.generate high.agreement.ECDH_P384 high.agreement.Algorithm.generate
    high.agreement.Keyed.generate
  simp only [p384Agree_random]
  unfold mid.p384.PrivateKey.generate
  step as ⟨_⟩
  step with generate_loop_spec draws hdraw 64 0 as ⟨r, hr⟩
  rcases r with k | e
  · obtain ⟨hk0, hk, hkey⟩ := drawKeygen_ok draws 64 0 k hr
    simp only [p384Agree_encode_public]
    step with encode_public_key_spec h hvg k _ hk0 hk as ⟨pk, hpk⟩
    step with private_key_spec k pk hpk as ⟨key, hkey'⟩
    exact hkey key hkey'
  · simp only [WP.spec_ok]
    exact drawKeygen_err draws 64 0 e hr

/-- A P-384 key loaded from its scalar is refused unless it is 48 bytes and,
read big-endian, in [1, n), and otherwise is that scalar, as
`p384_generate`'s is a draw's. -/
theorem p384_from_scalar (h : Runs) (hvg : RunsP384) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar high.agreement.ECDH_P384 b ⦃ key =>
      if b.length = 48 then
        if 0 < beNat b.val ∧ beNat b.val < n384 then
          ∃ key', key = .Ok key' ∧ p384Key (beNat b.val) key'
        else key = core.result.Result.Err (.KeyRejected .ScalarOutOfRange)
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar high.agreement.ECDH_P384 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  simp only [p384Agree_load]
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

/-- A P-384 key's public key: X9.62's uncompressed encoding of its scalar
times the generator, which `p384_generate` and `p384_from_scalar` show every
key holds. -/
theorem p384_public_key (key : high.agreement.PrivateKey) (d : Nat) (hkey : p384Key d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      p384PublicKey d b.val ⦄ := by
  obtain ⟨_, _, _, hpk⟩ := hkey
  simpa [high.agreement.PrivateKey.public_key] using hpk

namespace P384

/-- The key `encode_public` builds, which `PrivateKey::public_key` returns,
caches the point its bytes encode: the scalar times the generator, on the
curve, as `p384_agree` takes it. -/
theorem encode_public_peer_spec (h : Runs) (hvg : RunsP384) (k : mid.p384.PrivateKey) (algorithm : high.agreement.Algorithm)
    (hk0 : 0 < wordsNat k.scalar.val) (hk : wordsNat k.scalar.val < n384) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      p384Peer pk (p384Pow p384G (wordsNat k.scalar.val)) ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := p384_g_mult _ hk0 hk
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    low.generic.zeroise.ZeroableRef.new mid.p384.PublicKey.as_bytes_uncompressed
  step with public_key_spec h hvg k x y hk hq hc as ⟨pk, hrep⟩
  have ⟨hpx, hpy, _⟩ := hrep
  step with new_public_spec h as ⟨_, _⟩
  step with as_bytes_uncompressed_spec h pk.point hpx hpy as ⟨a, _⟩
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 97 := by simp
  step as ⟨s, back, _, _, _⟩
  step as ⟨x', _⟩
  exact ⟨pk, rfl, by rw [hq]; exact hc, by rw [hq]; exact hrep⟩

theorem agree_spec (h : Runs) (k : mid.p384.PrivateKey) (peer : high.agreement.PublicKey)
    (P : nist.Point) (hpeer : p384Peer peer P) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      p384Agreement (wordsNat k.scalar.val) P r ⦄ := by
  obtain ⟨pk, hpk, hon, hrep⟩ := hpeer
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.agree p384Agreement
  simp only [hpk, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  step with diffie_hellman_spec h k pk P hon hrep as ⟨r1, hr1⟩
  rcases hq : p384Pow P (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;> simp only [hq] at hr1 ⊢
  · subst hr1; simp
  · by_cases hc : p384OnCurve (some (x, y)) <;> simp only [hc, ↓reduceIte] at hr1 ⊢
    · obtain ⟨s, rfl, hs⟩ := hr1
      simp [hs]
    · subst hr1; simp

/-- Another curve's key is refused. -/
theorem agree_other_spec (k : mid.p384.PrivateKey) (peer : high.agreement.PublicKey)
    (hpeer : ∀ pk, peer.point ≠ .P384 pk) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      r = .Err .Unsupported ⦄ := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.agree
  rcases hp : peer.point with pk | pk | pk | pk <;> simp_all

end P384

open P384 in
/-- P-384 ECDH with a key whose scalar is `k`'s and a peer holding the point
`P`: `p384Agreement`. -/
theorem p384_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    (peer : high.agreement.PublicKey) (P : nist.Point) (hpeer : p384Peer peer P) :
    high.agreement.PrivateKey.agree key peer ⦃ r =>
      p384Agreement (wordsNat k.key.scalar.val) P r ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with agree_spec h k.key peer P hpeer as ⟨r, hr⟩
  rcases r with s | e <;> simpa using hr

open P384 in
/-- A P-384 key refuses another curve's public key. -/
theorem p384_agree_other (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    (peer : high.agreement.PublicKey) (hpeer : ∀ pk, peer.point ≠ .P384 pk) :
    high.agreement.PrivateKey.agree key peer ⦃ r => r = .Err .Unsupported ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with agree_other_spec k.key peer hpeer as ⟨r, hr⟩
  simp [hr]

/-- The shared secret's bytes are the ones `p384_agree` states. -/
theorem p384_shared_secret (s : mid.p384.SharedSecret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (.P384 s) ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice]

end rind.x86_64
