module
public import Rind.X86_64.EcdsaPublicKey
public import Rind.X86_64.P256Agreement
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.P521Agreement
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-!
# Agreement public keys and parser-to-agreement proofs for NIST curves

`agreement::PublicKey::new` parses any SEC 1 encoding (uncompressed,
compressed, or hybrid), validates the curve point, and caches both the
normalized uncompressed bytes and the validated point. `p256_new_agree`,
`p384_new_agree`, and `p521_new_agree` tie `PublicKey::new` directly to
`PrivateKey::agree` through each curve's `sec1Outcome`, so the agreed secret
is `k` times the point the peer's bytes name. `admin/prove` writes the aarch64
and armv7 copies from this file.
-/

namespace rind.x86_64

/-! ## `PublicKey::from_encoding` and `parse_public` -/

theorem agreement_from_encoding (a : high.agreement.Algorithm) (b : Slice U8) (pt : high.agreement.Point)
    (hb : b.length ≤ 133) :
    high.agreement.PublicKey.from_encoding a b pt ⦃ pk =>
      pk.algorithm = a ∧ pk.point = pt ∧
        high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = b ⦄ ⦄ := by
  unfold high.agreement.PublicKey.from_encoding low.generic.zeroise.ZeroableRef.new
  simp only [bind_ok]
  apply WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 133#usize 0#u8)
    { «end» := b.len } (by scalar_tac))
  rintro ⟨s, back⟩ ⟨_, hs, hback⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s b
    (by simp [Slice.length] at hs ⊢; omega))
  rintro _ rfl
  refine (WP.spec_ok _).mpr ⟨rfl, rfl, ?_⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout, _⟩
  apply Slice.ext
  rw [hout, Array.val_to_slice, hback, List.slice]
  rw [setSlice!_eq _ _ _ (by simpa [Slice.length] using hb)]
  simp

/-- A parsed NIST agreement public key carries both its normalized
uncompressed encoding and its validated curve point. -/
def Normalized (a : high.agreement.Algorithm) (n : Nat)
    (coords : List U8 → nist.Point) (peer : high.agreement.PublicKey → nist.Point → Prop)
    (q : nist.Point) (pk : high.agreement.PublicKey) : Prop :=
  pk.algorithm = a ∧ peer pk q ∧
    ∃ u, high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ out => out = u ⦄ ∧
      u.length = n ∧ u.val.head? = some 4#u8 ∧ coords u.val = q

/-- A curve's `parse_public` once the point is uncompressed. -/
def parsePoint {P : Type} (a : high.agreement.Algorithm) (wrap : P → high.agreement.Point)
    (parse : Slice U8 → Result (core.result.Result P error.Error)) (point : Slice U8) :
    Result (core.result.Result high.agreement.PublicKey error.Error) := do
  let result ← parse point
  match result with
  | .Err e => ok (.Err e)
  | .Ok val =>
    let pk ← high.agreement.PublicKey.from_encoding a point (wrap val)
    ok (.Ok pk)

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

/-- `parse_public`, whose arms repeat the curve's check, reads the point by its
first byte as `sec1::uncompressed` does. -/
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

theorem P256.parse_public_eq (a : high.agreement.Algorithm) (bytes : Slice U8) :
    high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.parse_public a bytes = (do
      let (u, _) ← high.sec1.uncompressed bytes mid.p256.PublicKey.decompress (Array.repeat 65#usize 0#u8).to_slice
      match u with
      | .Err e => ok (.Err e)
      | .Ok point => parsePoint a .P256 mid.p256.PublicKey.from_x962_uncompressed point) := by
  unfold high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.parse_public high.sec1.uncompressed
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp [core.slice.Slice.first, hb, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only [core.slice.Slice.first, hb, bind_ok, lift, Array.to_slice_mut]
    show (match t with
      | 4#uscalar => _ | 2#uscalar => _ | 3#uscalar => _ | 6#uscalar => _ | 7#uscalar => _ | _ => _) = _
    parse_public_by_prefix

theorem P384.parse_public_eq (a : high.agreement.Algorithm) (bytes : Slice U8) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.parse_public a bytes = (do
      let (u, _) ← high.sec1.uncompressed bytes mid.p384.PublicKey.decompress (Array.repeat 97#usize 0#u8).to_slice
      match u with
      | .Err e => ok (.Err e)
      | .Ok point => parsePoint a .P384 mid.p384.PublicKey.from_x962_uncompressed point) := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.parse_public high.sec1.uncompressed
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp [core.slice.Slice.first, hb, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only [core.slice.Slice.first, hb, bind_ok, lift, Array.to_slice_mut]
    show (match t with
      | 4#uscalar => _ | 2#uscalar => _ | 3#uscalar => _ | 6#uscalar => _ | 7#uscalar => _ | _ => _) = _
    parse_public_by_prefix

theorem P521.parse_public_eq (a : high.agreement.Algorithm) (bytes : Slice U8) :
    high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.parse_public a bytes = (do
      let (u, _) ← high.sec1.uncompressed bytes mid.p521.PublicKey.decompress (Array.repeat 133#usize 0#u8).to_slice
      match u with
      | .Err e => ok (.Err e)
      | .Ok point => parsePoint a .P521 mid.p521.PublicKey.from_x962_uncompressed point) := by
  unfold high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.parse_public high.sec1.uncompressed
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

/-! ## `PublicKey::new` and parser-to-agreement -/

theorem p256_public_key_new (h : Runs) (held : Held) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P256 bytes ⦃ r =>
      P256.sec1Outcome bytes.val
        (Normalized high.agreement.ECDH_P256 65 (fun u => some (x962Coords u)) p256Peer) r ⦄ := by
  rw [P256.parse_public_dispatch]
  rw [P256.parse_public_eq]
  refine P256.parse_sec1 h held 65#usize (by decide)
    (good := Normalized high.agreement.ECDH_P256 65 (fun u => some (x962Coords u)) p256Peer)
    (parsePoint high.agreement.ECDH_P256 .P256 mid.p256.PublicKey.from_x962_uncompressed) ?_ bytes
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
        apply WP.spec_bind (agreement_from_encoding _ u (.P256 pt) (by simp only [Slice.length]; omega))
        rintro pk ⟨ha, hpt, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ha, ⟨pt, hpt, by assumption, hrep⟩, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

theorem p384_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P384 bytes ⦃ r =>
      P384.sec1Outcome bytes.val
        (Normalized high.agreement.ECDH_P384 97 (fun u => some (p384Coords u)) p384Peer) r ⦄ := by
  rw [P384.parse_public_dispatch]
  rw [P384.parse_public_eq]
  refine P384.parse_sec1 h 97#usize (by decide)
    (good := Normalized high.agreement.ECDH_P384 97 (fun u => some (p384Coords u)) p384Peer)
    (parsePoint high.agreement.ECDH_P384 .P384 mid.p384.PublicKey.from_x962_uncompressed) ?_ bytes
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
        apply WP.spec_bind (agreement_from_encoding _ u (.P384 pt) (by simp only [Slice.length]; omega))
        rintro pk ⟨ha, hpt, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ha, ⟨pt, hpt, by assumption, hrep⟩, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

theorem p521_public_key_new (h : Runs) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P521 bytes ⦃ r =>
      P521.sec1Outcome bytes.val
        (Normalized high.agreement.ECDH_P521 133 (fun u => some (p521Coords u)) p521Peer) r ⦄ := by
  rw [P521.parse_public_dispatch]
  rw [P521.parse_public_eq]
  refine P521.parse_sec1 h 133#usize (by decide)
    (good := Normalized high.agreement.ECDH_P521 133 (fun u => some (p521Coords u)) p521Peer)
    (parsePoint high.agreement.ECDH_P521 .P521 mid.p521.PublicKey.from_x962_uncompressed) ?_ bytes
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
        apply WP.spec_bind (agreement_from_encoding _ u (.P521 pt) (by simp only [Slice.length]; omega))
        rintro pk ⟨ha, hpt, hu⟩
        exact (WP.spec_ok _).mpr ⟨pk, rfl, ha, ⟨pt, hpt, by assumption, hrep⟩, u, hu, by assumption, by simp_all, rfl⟩
      · subst r; simp
    · subst r; simp
  · subst r; simp

/-- Parsing a P-256 peer public key from any SEC 1 encoding (uncompressed,
compressed, or hybrid) and agreeing with it: refused unless `bytes` names a
point `P` on the curve as `P256.sec1Outcome` states, and otherwise agreeing
gives `p256Agreement` of this key's scalar and `P`. -/
theorem p256_new_agree
    (h : Runs) (hvg : RunsP256) (hheld : Held) (key : high.agreement.PrivateKey)
    (k : mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.scalar.val < n256) (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P256 bytes ⦃ r =>
      P256.sec1Outcome bytes.val (fun P peer =>
        high.agreement.PrivateKey.agree key peer ⦃ res =>
          p256Agreement (wordsNat k.scalar.val) P res ⦄) r ⦄ := by
  apply WP.spec_mono (p256_public_key_new h hheld bytes)
  intro r hr
  exact P256.sec1Outcome_mono (fun P peer hnorm => p256_agree h hvg key k hk hd peer P hnorm.2.1) hr

/-- Parsing a P-384 peer public key from any SEC 1 encoding and agreeing with
it: refused unless `bytes` names a point `P` on the curve as `P384.sec1Outcome`
states, and otherwise agreeing gives `p384Agreement` of this key's scalar and
`P`. -/
theorem p384_new_agree
    (h : Runs) (key : high.agreement.PrivateKey)
    (k : mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    (bytes : Slice U8) /- armv7: (hs : wordsNat k.scalar.val < n384) -/ :
    high.agreement.PublicKey.new high.agreement.ECDH_P384 bytes ⦃ r =>
      P384.sec1Outcome bytes.val (fun P peer =>
        high.agreement.PrivateKey.agree key peer ⦃ res =>
          p384Agreement (wordsNat k.scalar.val) P res ⦄) r ⦄ := by
  apply WP.spec_mono (p384_public_key_new h bytes)
  intro r hr
  exact P384.sec1Outcome_mono (fun P peer hnorm => p384_agree h key k hk peer P hnorm.2.1 /- armv7: hs -/) hr

/-- Parsing a P-521 peer public key from any SEC 1 encoding and agreeing with
it: refused unless `bytes` names a point `P` on the curve as `P521.sec1Outcome`
states, and otherwise agreeing gives `p521Agreement` of this key's scalar and
`P`. -/
theorem p521_new_agree
    (h : Runs) (key : high.agreement.PrivateKey)
    (k : mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (bytes : Slice U8) :
    high.agreement.PublicKey.new high.agreement.ECDH_P521 bytes ⦃ r =>
      P521.sec1Outcome bytes.val (fun P peer =>
        high.agreement.PrivateKey.agree key peer ⦃ res =>
          p521Agreement (wordsNat k.scalar.val) P res ⦄) r ⦄ := by
  apply WP.spec_mono (p521_public_key_new h bytes)
  intro r hr
  exact P521.sec1Outcome_mono (fun P peer hnorm => p521_agree h key k hk peer P hnorm.2.1) hr

end rind.x86_64
