module
public import Rind.X86_64.P521Keygen
public import Rind.X86_64.Dispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-! The agreement API for P-521, over the curve proof and the shared dispatch model. -/

set_option exponentiation.threshold 600

namespace rind.x86_64

/-- P-521 ECDH's outcome, for scalar `k` and the peer's point `P`, which
`PublicKey::new` checked on the curve: the x-coordinate of `k` times `P`, or
a fault unless that is a finite point on the curve. -/
def p521Agreement (k : Nat) (P : nist.Point) (r : core.result.Result high.agreement.Secret error.Error) :
    Prop :=
  match p521Pow P k with
  | some (x, y) =>
    if p521OnCurve (some (x, y)) then ∃ s, r = .Ok (.P521 s) ∧ beNat s.val = x
    else r = .Err .Fault
  | none => r = .Err .Fault

/-- `peer` holds P-521's point `P`, on the curve, as every key
`PublicKey::new` and `PrivateKey::public_key` build holds its point. -/
def p521Peer (peer : high.agreement.PublicKey) (P : nist.Point) : Prop :=
  ∃ pk, peer.point = .P521 pk ∧ p521OnCurve P ∧ p521Affine P pk.point.xy.val

/-- `key` is a P-521 key whose scalar is `d`, holding its public key: X9.62's
uncompressed encoding of `d` times the generator. -/
def p521Key (d : Nat) (key : high.agreement.PrivateKey) : Prop :=
  ∃ k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey, key.«private» = .P521 k ∧
    wordsNat k.key.scalar.val = d ∧
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref key.«public» ⦃ b =>
      p521PublicKey d b.val ⦄

/-- P-521 key generation's outcome, for the system source's successive
draws: a `p521Key` whose scalar is the leftmost 521 bits of the first of `n`
draws, from the `i`th, whose 66 bytes, so read, are in [1, n), unless a draw
fails first; refused if none is. -/
def p521Keygen (draws : Nat → P521.Draw) (i : Nat) :
    Nat → core.result.Result high.agreement.PrivateKey error.Error → Prop
  | 0, key => key = .Err .RngFailed
  | n + 1, key =>
    match draws i with
    | (.Err _, _) => key = .Err .RngFailed
    | (.Ok _, out) =>
      if 0 < beNat out.val.val / 2 ^ 7 ∧ beNat out.val.val / 2 ^ 7 < n521 then
        ∃ key', key = .Ok key' ∧ p521Key (beNat out.val.val / 2 ^ 7) key'
      else p521Keygen draws (i + 1) n key

namespace P521

theorem encode_public_spec (h : Runs) (k : mid.p521.PrivateKey) (algorithm : high.agreement.Algorithm)
    (x y : Nat) (hk : wordsNat k.scalar.val < n521) (hq : p521Pow p521G (wordsNat k.scalar.val) = some (x, y))
    (hc : p521OnCurve (some (x, y))) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        b.length = 133 ∧ b.val.head? = some 4#u8 ∧ p521Coords b.val = (x, y) ⦄ ⦄ := by
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref low.generic.zeroise.ZeroableRef.new
    mid.p521.PublicKey.as_bytes_uncompressed
  step with public_key_spec h k x y hk hq hc as ⟨pk, hpk⟩
  simp only [p521Affine] at hpk
  obtain ⟨hpx, hpy, hxy⟩ := hpk
  step with new_public_spec h as ⟨_, _⟩
  step with as_bytes_uncompressed_spec pk.point hpx hpy as ⟨a, ha4, hac⟩
  have hac : p521Coords a.val = (x, y) := hac.trans (Option.some.inj hxy)
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 133 := by simp
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨x', hx⟩
  step as ⟨b, hb, hbl⟩
  have ha133 : (a.val).length = 133 := a.property
  have hz : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
  have hbv : b.val = a.val := by
    have := take_setSlice! (Array.repeat 133#usize 0#u8).val a.val 0 (by omega)
    rw [hb, Array.val_to_slice, hback, hx, Array.val_to_slice, hlen, List.slice]
    simp only [ha133, Nat.zero_add, List.take_zero, List.nil_append] at this
    simp only [List.drop_zero, Nat.sub_zero, this]
  refine ⟨by rw [hbl, hlen], ?_, ?_⟩
  · rw [hbv]; exact ha4
  · rw [hbv]; exact hac

/-- An encoded public key, as `encode_public_spec` states it, is `p521PublicKey`'s. -/
theorem public_key_of_coords (d x y : Nat) (hq : p521Pow p521G d = some (x, y))
    (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      b.length = 133 ∧ b.val.head? = some 4#u8 ∧ p521Coords b.val = (x, y) ⦄) :
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      p521PublicKey d b.val ⦄ :=
  WP.spec_mono hpk fun b ⟨hl, h4, hxy⟩ => ⟨hl, h4, by rw [hq, hxy]⟩

/-- The public key `encode_public` computes for a scalar in [1, n). -/
theorem encode_public_key_spec (h : Runs) (k : mid.p521.PrivateKey) (algorithm : high.agreement.Algorithm)
    (hk0 : 0 < wordsNat k.scalar.val) (hk : wordsNat k.scalar.val < n521) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        p521PublicKey (wordsNat k.scalar.val) b.val ⦄ ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := p521_g_mult _ hk0 hk
  exact WP.spec_mono (encode_public_spec h k algorithm x y hk hq hc)
    fun pk hpk => public_key_of_coords _ x y hq pk hpk

/-- `p521Agree`'s fields, which the theorems below rewrite to, so `step` finds
their specs. -/
theorem p521Agree_random : high.agreement.p521Agree.random = mid.p521.PrivateKey.generate := rfl

/-- The translated `Agree::random` calls `new_random`, which
`Rind.X86_64.P521Dispatch` models as `generate`, so `p521Agree` replaces only that
call: a change to the macro's `random` fails here. -/
theorem p521Agree_translated_random :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.random = mid.p521.PrivateKey.new_random := rfl

theorem p521Agree_load :
    high.agreement.p521Agree.load = high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.load := rfl

theorem p521Agree_encode_public :
    high.agreement.p521Agree.encode_public =
      high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_public := rfl

/-- A key and its public key, as `Keyed::private_key` keeps them, is a `p521Key`. -/
theorem private_key_spec (k : mid.p521.PrivateKey) (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      p521PublicKey (wordsNat k.scalar.val) b.val ⦄) :
    high.agreement.Keyed.private_key high.agreement.p521Agree k pk ⦃ key =>
      p521Key (wordsNat k.scalar.val) key ⦄ := by
  simp only [high.agreement.Keyed.private_key, high.agreement.p521Agree,
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.wrap, bind_ok, WP.spec_ok]
  exact ⟨{ key := k, ops := () }, rfl, rfl, hpk⟩

/-- A scalar `generate_loop` returns is in [1, n), and is `p521Keygen`'s with
any public key a `p521Key` holds for it. -/
theorem drawKeygen_ok (draws : Nat → P521.Draw)
    (n i : Nat) (k : mid.p521.PrivateKey) (hr : drawKeygen draws i n (.Ok k)) :
    0 < wordsNat k.scalar.val ∧ wordsNat k.scalar.val < n521 ∧
      ∀ key, p521Key (wordsNat k.scalar.val) key → p521Keygen draws i n (.Ok key) := by
  induction n generalizing i with
  | zero => simp [drawKeygen] at hr
  | succ n ih =>
    simp only [drawKeygen] at hr
    simp only [p521Keygen]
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

/-- A failure `generate_loop` returns is `p521Keygen`'s. -/
theorem drawKeygen_err (draws : Nat → P521.Draw)
    (n i : Nat) (e : error.Error) (hr : drawKeygen draws i n (.Err e)) :
    p521Keygen draws i n (.Err e) := by
  induction n generalizing i with
  | zero => simpa [drawKeygen, p521Keygen] using hr
  | succ n ih =>
    simp only [drawKeygen] at hr
    simp only [p521Keygen]
    rcases hd : draws i with ⟨res, out⟩
    simp only [hd] at hr ⊢
    rcases res with _ | _
    · simp only at hr ⊢
      split_ifs at hr ⊢
      · obtain ⟨k, hk, -⟩ := hr
        cases hk
      · exact ih (i + 1) hr
    · simpa using hr

theorem load_scalar_spec (h : Runs) (algorithm : high.agreement.Algorithm) (b : Slice U8) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Scalar b) ⦃ r =>
      if b.length = 66 then
        if 0 < beNat b.val ∧ beNat b.val < n521 then
          ∃ k pk, r = .Ok (k, pk) ∧ wordsNat k.scalar.val = beNat b.val ∧
            high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b' =>
              p521PublicKey (beNat b.val) b'.val ⦄
        else r = .Err (.KeyRejected .ScalarOutOfRange)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.load
  step with new_secret_spec h
  split
  · rename_i hlen
    have hl : b.length = 66 := by
      have := congrArg UScalar.val hlen
      simpa [Slice.len, Slice.length, mid.p521.Scalar.BYTES] using this
    simp only [hl, ↓reduceIte]
    step with from_bytes_spec h b as ⟨r, hr⟩
    split_ifs at hr ⊢ with hrange
    · obtain ⟨k, rfl, hk⟩ := hr
      step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      simp only
      step with encode_public_key_spec h k algorithm (hk ▸ hrange.1) (hk ▸ hrange.2) as ⟨pk, hpk⟩
      exact ⟨k, pk, rfl, hk, hk ▸ hpk⟩
    · subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rename_i hlen
    have hl : ¬ b.length = 66 := fun h' => hlen (by
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, Slice.length, mid.p521.Scalar.BYTES] using h')
    simp only [hl, ↓reduceIte]
    simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]

end P521

open P521

/-! ## The agreement API, `high::agreement`, through the modelled dispatch -/

/-- A generated P-521 key's scalar is the leftmost 521 bits of the first of up
to 64 draws from the system source that, so read, are in [1, n), and key
generation is refused if a draw fails before one is, or none is. The draws
themselves are outside the functional spec. -/
theorem p521_generate (h : Runs) (draws : Nat → P521.Draw)
    (hdraw : ∀ i, mid.p521.PrivateKey.draw i (Array.repeat 66#usize 0#u8).to_slice = ok (draws i)) :
    high.agreement.PrivateKey.generate high.agreement.ECDH_P521 ⦃ key => p521Keygen draws 0 64 key ⦄ := by
  unfold high.agreement.PrivateKey.generate high.agreement.ECDH_P521 high.agreement.Algorithm.generate
    high.agreement.Keyed.generate
  simp only [P521.p521Agree_random]
  unfold mid.p521.PrivateKey.generate
  step with new_secret_spec h
  step with P521.generate_loop_spec h draws hdraw 64 0 as ⟨r, hr⟩
  rcases r with k | e
  · obtain ⟨hk0, hk, hkey⟩ := P521.drawKeygen_ok draws 64 0 k hr
    simp only [P521.p521Agree_encode_public]
    step with P521.encode_public_key_spec h k _ hk0 hk as ⟨pk, hpk⟩
    step with P521.private_key_spec k pk hpk as ⟨key, hkey'⟩
    exact hkey key hkey'
  · simp only [WP.spec_ok]
    exact P521.drawKeygen_err draws 64 0 e hr

/-- A P-521 key loaded from its scalar is refused unless it is 66 bytes and,
read big-endian, in [1, n), and otherwise is that scalar. -/
theorem p521_from_scalar (h : Runs) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar high.agreement.ECDH_P521 b ⦃ key =>
      if b.length = 66 then
        if 0 < beNat b.val ∧ beNat b.val < n521 then
          ∃ key', key = .Ok key' ∧ p521Key (beNat b.val) key'
        else key = core.result.Result.Err (.KeyRejected .ScalarOutOfRange)
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar high.agreement.ECDH_P521 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  simp only [P521.p521Agree_load]
  step with P521.load_scalar_spec h _ b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, pk, rfl, hk, hpk⟩ := hr
    simp only
    step with P521.private_key_spec k pk (hk ▸ hpk) as ⟨key', hkey'⟩
    exact ⟨key', rfl, hk ▸ hkey'⟩
  · subst hr
    simp
  · subst hr
    simp

/-- A P-521 key's public key: X9.62's uncompressed encoding of its scalar
times the generator, which `p521_generate` and `p521_from_scalar` show every
key holds. -/
theorem p521_public_key (key : high.agreement.PrivateKey) (d : Nat) (hkey : p521Key d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      p521PublicKey d b.val ⦄ := by
  obtain ⟨_, _, _, hpk⟩ := hkey
  simpa [high.agreement.PrivateKey.public_key] using hpk

namespace P521

/-- The key `encode_public` builds, which `PrivateKey::public_key` returns,
caches the point its bytes encode: the scalar times the generator, on the
curve, as `p521_agree` takes it. -/
theorem encode_public_peer_spec (h : Runs) (k : mid.p521.PrivateKey) (algorithm : high.agreement.Algorithm)
    (hk0 : 0 < wordsNat k.scalar.val) (hk : wordsNat k.scalar.val < n521) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      p521Peer pk (p521Pow p521G (wordsNat k.scalar.val)) ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := p521_g_mult _ hk0 hk
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    low.generic.zeroise.ZeroableRef.new mid.p521.PublicKey.as_bytes_uncompressed
  step with public_key_spec h k x y hk hq hc as ⟨pk, hrep⟩
  have ⟨hpx, hpy, _⟩ := hrep
  step with new_public_spec h as ⟨_, _⟩
  step with as_bytes_uncompressed_spec pk.point hpx hpy as ⟨a, _⟩
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 133 := by simp
  step as ⟨s, back, _, _, _⟩
  step as ⟨x', _⟩
  exact ⟨pk, rfl, by rw [hq]; exact hc, by rw [hq]; exact hrep⟩

theorem agree_spec (h : Runs) (k : mid.p521.PrivateKey) (peer : high.agreement.PublicKey)
    (P : nist.Point) (hpeer : p521Peer peer P) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      p521Agreement (wordsNat k.scalar.val) P r ⦄ := by
  obtain ⟨pk, hpk, hon, hrep⟩ := hpeer
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.agree p521Agreement
  simp only [hpk, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  step with diffie_hellman_spec h k pk P hon hrep as ⟨r1, hr1⟩
  rcases hq : p521Pow P (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;> simp only [hq] at hr1 ⊢
  · subst hr1; simp
  · by_cases hc : p521OnCurve (some (x, y)) <;> simp only [hc, ↓reduceIte] at hr1 ⊢
    · obtain ⟨s, rfl, hs⟩ := hr1
      simp [hs]
    · subst hr1; simp

/-- Another curve's key is refused. -/
theorem agree_other_spec (k : mid.p521.PrivateKey) (peer : high.agreement.PublicKey)
    (hpeer : ∀ pk, peer.point ≠ .P521 pk) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      r = .Err .Unsupported ⦄ := by
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.agree
  rcases hp : peer.point with pk | pk | pk | pk <;> simp_all

end P521

open P521 in
/-- P-521 ECDH with a key whose scalar is `k`'s and a peer holding the point
`P`: `p521Agreement`. -/
theorem p521_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (peer : high.agreement.PublicKey) (P : nist.Point) (hpeer : p521Peer peer P) :
    high.agreement.PrivateKey.agree key peer ⦃ r =>
      p521Agreement (wordsNat k.key.scalar.val) P r ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with P521.agree_spec h k.key peer P hpeer as ⟨r, hr⟩
  rcases r with s | e <;> simpa using hr

open P521 in
/-- A P-521 key refuses another curve's public key. -/
theorem p521_agree_other (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (peer : high.agreement.PublicKey) (hpeer : ∀ pk, peer.point ≠ .P521 pk) :
    high.agreement.PrivateKey.agree key peer ⦃ r => r = .Err .Unsupported ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with P521.agree_other_spec k.key peer hpeer as ⟨r, hr⟩
  simp [hr]

/-- The shared secret's bytes are the ones `p521_agree` states. -/
theorem p521_shared_secret (s : mid.p521.SharedSecret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (.P521 s) ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice]

end rind.x86_64
