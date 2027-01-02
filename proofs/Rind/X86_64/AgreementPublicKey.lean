module
public import Rind.X86_64.EcdsaPublicKey
public import Rind.X86_64.P256Agreement
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.P521Agreement
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-!
# Agreement public keys on the NIST curves, and agreement with a parsed one

`agreement::PublicKey::new` parses any SEC 1 encoding (uncompressed,
compressed, or hybrid), validates the point, and keeps it with its X9.62
uncompressed encoding. `p256_new_agree`, `p384_new_agree`, and `p521_new_agree`
tie it to `PrivateKey::agree` through each curve's `sec1Outcome`, so the agreed
secret is `k` times the point the peer's bytes name.
-/

namespace rind.x86_64

private theorem bind_eq_self {T : Type} (m : Result T) (f : T → Result T)
    (hf : ∀ r, f r = ok r) : (do let r ← m; f r) = m := by
  simp [hf]

/-- `PublicKey::new` is its algorithm's `parse_public_key`. -/
theorem agreement_public_key_new {A S V Z B : Type} (a : high.agreement.Algorithm A S V Z B) (bytes : Slice U8) :
    high.agreement.PublicKey.new a bytes = a.parse_public_key () bytes := by
  unfold high.agreement.PublicKey.new
  refine bind_eq_self _ _ ?_
  rintro (_ | _) <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A curve's `parse_public_key` once the point is uncompressed. -/
def parsePoint {P K : Type} (keep : P → Result K)
    (parse : Slice U8 → Result (core.result.Result P error.Error)) (point : Slice U8) :
    Result (core.result.Result K error.Error) := do
  let result ← parse point
  match result with
  | .Err e => ok (.Err e)
  | .Ok val =>
    let key ← keep val
    ok (.Ok key)

/-- `?` on each side of a bind over the same result, by cases of the result. -/
local macro "try_by_cases" : tactic => `(tactic| (
  congr 1; funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]))

/-- An arm that writes the uncompressed point first. -/
local macro "rewritten_arm" : tactic => `(tactic| (
  simp only [uncurry_apply_pair]
  congr 1; funext ⟨r, _⟩
  cases r
  · simp [core.result.Result.Insts.CoreOpsTry.branch, parsePoint]
    try_by_cases
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]))

/-- `parse_public_key`, whose arms repeat the curve's check, reads the point by
its first byte as `sec1::uncompressed` does. -/
local macro "parse_public_by_prefix" : tactic => `(tactic| (
  split
  · rw [ite_eq_left (by decide)]
    simp only [bind_ok, uncurry_apply_pair, parsePoint]
    try_by_cases
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rewritten_arm
  · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rewritten_arm
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    rewritten_arm
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    rewritten_arm
  · rename_i h4 h2 h3 h6 h7
    have ne : ∀ {t u v : U8}, t ≠ u → u = v → t ≠ v := fun h e => e ▸ h
    simp [ne h4 (UScalar.eq_of_val_eq rfl : _ = 4#u8), ne h2 (UScalar.eq_of_val_eq rfl : _ = 2#u8),
      ne h3 (UScalar.eq_of_val_eq rfl : _ = 3#u8), ne h6 (UScalar.eq_of_val_eq rfl : _ = 6#u8),
      ne h7 (UScalar.eq_of_val_eq rfl : _ = 7#u8), core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]))

theorem P256.parse_public_eq (bytes : Slice U8) :
    p256Algorithm.parse_public_key () bytes = (do
      let (u, _) ← high.sec1.uncompressed bytes mid.p256.PublicKey.decompress (Array.repeat 65#usize 0#u8).to_slice
      match u with
      | .Err e => ok (.Err e)
      | .Ok point => parsePoint high.agreement.p256_point mid.p256.PublicKey.from_x962_uncompressed point) := by
  simp only [high.agreement.EcdhP256.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey65ArrayU832ArrayU832.parse_public_key]
  unfold high.sec1.uncompressed
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp [core.slice.Slice.first, hb, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only [core.slice.Slice.first, hb, bind_ok, lift, Array.to_slice_mut]
    show (match t with
      | 4#uscalar => _ | 2#uscalar => _ | 3#uscalar => _ | 6#uscalar => _ | 7#uscalar => _ | _ => _) = _
    parse_public_by_prefix

theorem P384.parse_public_eq (bytes : Slice U8) :
    p384Algorithm.parse_public_key () bytes = (do
      let (u, _) ← high.sec1.uncompressed bytes mid.p384.PublicKey.decompress (Array.repeat 97#usize 0#u8).to_slice
      match u with
      | .Err e => ok (.Err e)
      | .Ok point => parsePoint high.agreement.p384_point mid.p384.PublicKey.from_x962_uncompressed point) := by
  simp only [high.agreement.EcdhP384.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey97ArrayU848ArrayU848.parse_public_key]
  unfold high.sec1.uncompressed
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp [core.slice.Slice.first, hb, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only [core.slice.Slice.first, hb, bind_ok, lift, Array.to_slice_mut]
    show (match t with
      | 4#uscalar => _ | 2#uscalar => _ | 3#uscalar => _ | 6#uscalar => _ | 7#uscalar => _ | _ => _) = _
    parse_public_by_prefix

theorem P521.parse_public_eq (bytes : Slice U8) :
    p521Algorithm.parse_public_key () bytes = (do
      let (u, _) ← high.sec1.uncompressed bytes mid.p521.PublicKey.decompress (Array.repeat 133#usize 0#u8).to_slice
      match u with
      | .Err e => ok (.Err e)
      | .Ok point => parsePoint high.agreement.p521_point mid.p521.PublicKey.from_x962_uncompressed point) := by
  simp only [high.agreement.EcdhP521.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey133ArrayU866ArrayU866.parse_public_key]
  unfold high.sec1.uncompressed
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp [core.slice.Slice.first, hb, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only [core.slice.Slice.first, hb, bind_ok, lift, Array.to_slice_mut]
    show (match t with
      | 4#uscalar => _ | 2#uscalar => _ | 3#uscalar => _ | 6#uscalar => _ | 7#uscalar => _ | _ => _) = _
    parse_public_by_prefix

theorem P256.sec1Outcome_mono {α : Type} {bytes : List U8} {p q : nist.Point → α → Prop}
    (h : ∀ P a, p P a → q P a) {r} (hr : P256.sec1Outcome bytes p r) : P256.sec1Outcome bytes q r := by
  unfold P256.sec1Outcome at hr ⊢
  repeat' split at hr
  all_goals try (unfold P256.x962Outcome at hr ⊢; repeat' split at hr)
  all_goals simp_all
  all_goals obtain ⟨a, rfl, ha⟩ := hr; exact ⟨a, rfl, h _ a ha⟩

theorem P384.sec1Outcome_mono {α : Type} {bytes : List U8} {p q : nist.Point → α → Prop}
    (h : ∀ P a, p P a → q P a) {r} (hr : P384.sec1Outcome bytes p r) : P384.sec1Outcome bytes q r := by
  unfold P384.sec1Outcome at hr ⊢
  repeat' split at hr
  all_goals try (unfold P384.x962Outcome at hr ⊢; repeat' split at hr)
  all_goals simp_all
  all_goals obtain ⟨a, rfl, ha⟩ := hr; exact ⟨a, rfl, h _ a ha⟩

theorem P521.sec1Outcome_mono {α : Type} {bytes : List U8} {p q : nist.Point → α → Prop}
    (h : ∀ P a, p P a → q P a) {r} (hr : P521.sec1Outcome bytes p r) : P521.sec1Outcome bytes q r := by
  unfold P521.sec1Outcome at hr ⊢
  repeat' split at hr
  all_goals try (unfold P521.x962Outcome at hr ⊢; repeat' split at hr)
  all_goals simp_all
  all_goals obtain ⟨a, rfl, ha⟩ := hr; exact ⟨a, rfl, h _ a ha⟩

/-! ## `PublicKey::new`, and agreement with the key it gives -/

/-- A P-256 public key from its SEC 1 encoding: refused unless `bytes` names a
point on the curve as `P256.sec1Outcome` states, and otherwise holds that point. -/
theorem p256_public_key_new (h : Runs) (held : Held) (bytes : Slice U8) :
    high.agreement.PublicKey.new p256Algorithm bytes ⦃ r => P256.sec1Outcome bytes.val p256Peer r ⦄ := by
  rw [agreement_public_key_new, P256.parse_public_eq]
  refine P256.parse_sec1 h held 65#usize (by decide) (good := p256Peer)
    (parsePoint high.agreement.p256_point mid.p256.PublicKey.from_x962_uncompressed) ?_ bytes
  intro u
  unfold parsePoint
  apply WP.spec_bind (P256.public_from_x962_spec h u)
  intro r hr
  unfold P256.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨pt, rfl, hrep⟩ := hr
        step with P256.point_spec h pt _ (by assumption) hrep as ⟨key, hkey⟩
        exact ⟨key, rfl, hkey⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

/-- A P-384 public key from its SEC 1 encoding: refused unless `bytes` names a
point on the curve as `P384.sec1Outcome` states, and otherwise holds that point. -/
theorem p384_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new p384Algorithm bytes ⦃ r => P384.sec1Outcome bytes.val p384Peer r ⦄ := by
  rw [agreement_public_key_new, P384.parse_public_eq]
  refine P384.parse_sec1 h 97#usize (by decide) (good := p384Peer)
    (parsePoint high.agreement.p384_point mid.p384.PublicKey.from_x962_uncompressed) ?_ bytes
  intro u
  unfold parsePoint
  apply WP.spec_bind (P384.public_from_x962_spec h u)
  intro r hr
  unfold P384.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨pt, rfl, hrep⟩ := hr
        step with P384.point_spec h pt _ (by assumption) hrep as ⟨key, hkey⟩
        exact ⟨key, rfl, hkey⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

/-- A P-521 public key from its SEC 1 encoding: refused unless `bytes` names a
point on the curve as `P521.sec1Outcome` states, and otherwise holds that point. -/
theorem p521_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new p521Algorithm bytes ⦃ r => P521.sec1Outcome bytes.val p521Peer r ⦄ := by
  rw [agreement_public_key_new, P521.parse_public_eq]
  refine P521.parse_sec1 h 133#usize (by decide) (good := p521Peer)
    (parsePoint high.agreement.p521_point mid.p521.PublicKey.from_x962_uncompressed) ?_ bytes
  intro u
  unfold parsePoint
  apply WP.spec_bind (P521.public_from_x962_spec h u)
  intro r hr
  unfold P521.x962Outcome
  simp only [Slice.length] at hr
  split at hr <;> simp only [*]
  · subst r; simp
  split at hr <;> simp only [*, ↓reduceIte]
  · split at hr <;> simp only [*, ↓reduceIte]
    · split at hr <;> simp only [*, ↓reduceIte]
      · obtain ⟨pt, rfl, hrep⟩ := hr
        step with P521.point_spec h pt _ (by assumption) hrep as ⟨key, hkey⟩
        exact ⟨key, rfl, hkey⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

/-- A P-256 agreement with the peer's SEC 1 encoding, through `PublicKey::new`:
refused unless `bytes` names a point `P` on the curve as `P256.sec1Outcome`
states, and otherwise `p256Agreement` of this key's scalar and `P`. -/
theorem p256_new_agree (h : Runs) (held : Held) (key : P256PrivateKey) (hd : wordsNat key.«private».scalar.val < n256)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new p256Algorithm bytes ⦃ r =>
      P256.sec1Outcome bytes.val (fun P peer =>
        high.agreement.PrivateKey.agree p256Algorithm key peer ⦃ res =>
          p256Agreement (wordsNat key.«private».scalar.val) P res ⦄) r ⦄ :=
  WP.spec_mono (p256_public_key_new h held bytes) fun _ hr =>
    P256.sec1Outcome_mono (fun P peer hpeer => p256_agree h key hd peer P hpeer) hr

/-- A P-384 agreement with the peer's SEC 1 encoding, through `PublicKey::new`:
refused unless `bytes` names a point `P` on the curve as `P384.sec1Outcome`
states, and otherwise `p384Agreement` of this key's scalar and `P`. -/
theorem p384_new_agree (h : Runs) (key : P384PrivateKey)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new p384Algorithm bytes ⦃ r =>
      P384.sec1Outcome bytes.val (fun P peer =>
        high.agreement.PrivateKey.agree p384Algorithm key peer ⦃ res =>
          p384Agreement (wordsNat key.«private».scalar.val) P res ⦄) r ⦄ :=
  WP.spec_mono (p384_public_key_new h bytes) fun _ hr =>
    P384.sec1Outcome_mono (fun P peer hpeer => p384_agree h key peer P hpeer) hr

/-- A P-521 agreement with the peer's SEC 1 encoding, through `PublicKey::new`:
refused unless `bytes` names a point `P` on the curve as `P521.sec1Outcome`
states, and otherwise `p521Agreement` of this key's scalar and `P`. -/
theorem p521_new_agree (h : Runs) (key : P521PrivateKey)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new p521Algorithm bytes ⦃ r =>
      P521.sec1Outcome bytes.val (fun P peer =>
        high.agreement.PrivateKey.agree p521Algorithm key peer ⦃ res =>
          p521Agreement (wordsNat key.«private».scalar.val) P res ⦄) r ⦄ :=
  WP.spec_mono (p521_public_key_new h bytes) fun _ hr =>
    P521.sec1Outcome_mono (fun P peer hpeer => p521_agree h key peer P hpeer) hr

end rind.x86_64
