module
public import Rind.X86_64.P256Field
public import Rind.X86_64.VgP256
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-!
# P-256 ECDH through rind's agreement API

`p256_agree` states what the agreement API returns for `ECDH_P256` in terms
of `p256Pow`, through the dispatch model in `Rind.X86_64.Dispatch`. The
shared parsing and field proofs are in `P256Field`. The 64-bit backends
multiply plain coordinates with s2n-bignum or use verified-garbage.
ARMv7 uses the Jacobian multiplier proved in `Rind.Armv7.P256Multiply`.
-/

namespace rind.x86_64

/-! ## What the theorems state -/

-- BEGIN vg
/-- pyca/verified-garbage's P-256 checks return, reading no input: `check`,
for ECDH and verification, and `check_public_key`, for the public key's
derivation. Where one passes, P-256 runs VG's routine, whose contract
`Rind.X86_64.VgP256` states, and otherwise rind's own; the theorems cover
both. -/
def RunsP256 : Prop :=
  (∃ t, low.x86_64.p256_vg.P256.check = ok t) ∧ ∃ t, low.x86_64.p256_vg.P256.check_public_key = ok t

-- END vg
namespace P256

-- BEGIN assembly
@[step]
theorem multiply_spec (_h : Runs) (pt : mid.p256.AffineMontPoint) (k : mid.p256.Scalar) (P : P256Point)
    (hP : p256OnCurve P) (hrep : p256Represents2 P (pairNat pt.xy.val)) :
    mid.p256.AffineMontPoint.multiply pt k ⦃ q =>
      ∃ rx ry, p256AffineZ (rx, ry) (p256Pow P (wordsNat k.val)) ∧
        pairNat q.xy.val = (2 ^ 256 * rx % p256, 2 ^ 256 * ry % p256) ⦄ := by
  obtain ⟨hX, hY, rfl⟩ := hrep
  have hl : (pt.xy.val).length = 8 := pt.xy.property
  unfold mid.p256.AffineMontPoint.multiply
  step as ⟨fx, hfx⟩
  step as ⟨dx, hdx⟩
  · simpa [feNat, hfx, pairNat] using hX
  step as ⟨fy, hfy⟩
  step as ⟨dy, hdy⟩
  · simpa [feNat, hfy, pairNat_drop _ hl] using hY
  step as ⟨q0, hq0⟩
  step*
  · simp [mid.p256.AffineMontPoint.X]
  · simp [mid.p256.AffineMontPoint.X]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p256.AffineMontPoint.X]) r_post
  · simp [mid.p256.AffineMontPoint.Y]
  · simp [mid.p256.AffineMontPoint.Y]
  · rcases r1 with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s1_post1, mid.p256.AffineMontPoint.Y]) r1_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    subst r1_post
    obtain ⟨ha1, -⟩ := r1_post
    have h8 : (xy1.val).length = 8 := xy1.property
    have hxa : feNat a = (pairNat xy1.val).1 := by
      simp [feNat, ha, s_post, mid.p256.AffineMontPoint.X, List.slice, pairNat]
    have hya : feNat a1 = (pairNat xy1.val).2 := by
      rw [pairNat_drop _ h8]
      simp [feNat, ha1, s1_post, mid.p256.AffineMontPoint.Y, List.slice, List.take_of_length_le, h8]
    refine ⟨(pairNat xy1.val).1, (pairNat xy1.val).2, xy1_post _ hP ?_, ?_⟩
    · rw [hq0, pairNat_append _ _ dx.property dy.property, p256Affine]
      simp only [feNat] at hdx hdy
      rw [hdx, hdy, hfx, hfy, Nat.mod_mod, Nat.mod_mod, pairNat_drop _ hl]
      rfl
    · rw [q_post, pairNat_append _ _ fe4.property fe5.property, ← hxa, ← hya]
      exact Prod.ext fe4_post fe5_post

/-- `PrivateKey::vg_diffie_hellman`: pyca/verified-garbage's ECDH of a scalar
below n with a point on the curve. -/
theorem vg_diffie_hellman_spec (h : Runs) (vg : low.x86_64.p256_vg.P256) (k : mid.p256.PrivateKey)
    (peer : mid.p256.PublicKey) (P : P256Point) (hk : wordsNat k.scalar.val < n256)
    (hP : p256OnCurve P) (hrep : p256Represents2 P (pairNat peer.point.xy.val)) :
    mid.p256.PrivateKey.vg_diffie_hellman k vg peer ⦃ r =>
      match p256Pow P (wordsNat k.scalar.val) with
      | some (x, _) => ∃ s, r = .Ok s ∧ beNat s.val = x
      | none => r = .Err .Fault ⦄ := by
  unfold mid.p256.PrivateKey.vg_diffie_hellman mid.p256.Scalar.as_bytes
  obtain ⟨hx, hy, hPe⟩ := hrep
  step with u64x4_to_be_spec k.scalar as ⟨a, ha⟩
  step with as_bytes_uncompressed_spec h peer.point hx hy as ⟨b, hb4, hbc⟩
  have hcb : some (vgNist.coords vgP256.C b.val) = P := by
    rw [← hPe]; exact congrArg some hbc
  step with vg_p256_ecdh_spec vg a b as ⟨o, ho⟩
  simp only [vgBytes, vgNist.ofBytes_bv, ha] at ho
  rw [vgP256.exchange_eq _ hk b.val b.property hb4 (hcb ▸ hP), hcb] at ho
  rcases hq : p256Pow P (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;> rw [hq] at ho <;> simp only at ho
  · subst ho; simp
  · obtain ⟨out, rfl, hout⟩ := ho
    simp only [WP.spec_ok]
    refine ⟨out, rfl, ?_⟩
    have hon : p256OnCurve (p256Pow P (wordsNat k.scalar.val)) := vgNist.pow_onCurve vgP256.curve_matches P hP _
    rw [hq] at hon
    show beNat out.val = x
    rw [← vgNist.ofBytes_bv, hout,
      vgNist.ofBytes_toBytes_lt _ _ (lt_trans hon.1 (by simp [p256]))]

-- END assembly
@[step]
theorem diffie_hellman_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.PrivateKey) (peer : mid.p256.PublicKey) (P : P256Point)
    (_hk : wordsNat k.scalar.val < n256) (hP : p256OnCurve P) (hrep : p256Represents2 P (pairNat peer.point.xy.val)) :
    mid.p256.PrivateKey.diffie_hellman k peer ⦃ r =>
      match p256Pow P (wordsNat k.scalar.val) with
      | some (x, y) =>
        if p256OnCurve (some (x, y)) then ∃ s, r = .Ok s ∧ beNat s.val = x else r = .Err .Fault
      | none => r = .Err .Fault ⦄ := by
  unfold mid.p256.PrivateKey.diffie_hellman low.ct.into_public
  step
-- BEGIN vg
  obtain ⟨⟨t, ht⟩, -⟩ := hvg
  simp only [ht, bind_ok]
  rcases t with _ | vg
  swap
  · apply WP.spec_mono (vg_diffie_hellman_spec h vg k peer P _hk hP hrep)
    intro r hr
    rcases hq : p256Pow P (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;> simp only [hq] at hr ⊢
    · exact hr
    · have hon : p256OnCurve (p256Pow P (wordsNat k.scalar.val)) := vgNist.pow_onCurve vgP256.curve_matches P hP _
      rw [hq] at hon
      simp only [hon, ↓reduceIte]
      exact hr
  simp only
-- END vg
  -- armv7: simp only [low.generic.p256_vg.P256.check, bind_ok]
  step with multiply_spec h _ _ P hP hrep as ⟨q, rx, ry, hz, hq⟩
  have hl : (q.xy.val).length = 8 := q.xy.property
  step as ⟨b, hb⟩
  rw [hq] at hb
  simp only [rinv_tomont_mod] at hb
  unfold p256AffineZ at hz
  split_ifs at hz with h0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [hz]
    simp only [Nat.zero_mod, not_onCurve_zero, iff_false] at hb
    simp [hb]
  · rw [hz]
    simp only
    by_cases hc : p256OnCurve (some (rx % p256, ry % p256))
    · have hbt : b = true := hb.mpr hc
      simp only [hbt, hc, ↓reduceIte]
      step as ⟨fx, hfx⟩
      have hx := congrArg Prod.fst hq
      simp only [pairNat] at hx
      step as ⟨dx, hdx⟩
      step as ⟨sb, hsb⟩
      refine ⟨sb, rfl, ?_⟩
      simp only [feNat] at hdx
      rw [hsb, hdx, hfx, hx, rinv_tomont_mod]
    · have hbf : b = false := by simpa [hc] using hb
      simp [hbf, hc]

theorem public_from_x962_spec (h : Runs) (bytes : Slice U8) :
    mid.p256.PublicKey.from_x962_uncompressed bytes ⦃ r =>
      match bytes.val.head? with
      | none => r = .Err (.KeyRejected .WrongLength)
      | some b0 =>
        if b0 = 4#u8 then
          if bytes.length = 65 then
            if p256OnCurve (some (x962Coords bytes.val)) then
              ∃ pk, r = .Ok pk ∧ p256Represents2 (some (x962Coords bytes.val)) (pairNat pk.point.xy.val)
            else r = .Err (.KeyRejected .NotOnCurve)
          else r = .Err (.KeyRejected .WrongLength)
        else r = .Err (.KeyRejected .Compressed) ⦄ := by
  unfold mid.p256.PublicKey.from_x962_uncompressed
  step
  step with from_x962_spec h bytes as ⟨r, hr⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rcases hb : bytes.val.head? with _ | b0
  · simp only [hb] at hr
    subst hr
    simp
  · simp only [hb] at hr ⊢
    by_cases h4 : b0 = 4#u8 <;> simp only [h4, ↓reduceIte] at hr ⊢
    · by_cases hl : bytes.length = 65 <;> simp only [hl, ↓reduceIte] at hr ⊢
      · by_cases hon : p256OnCurve (some (x962Coords bytes.val)) <;> simp only [hon, ↓reduceIte] at hr ⊢
        · obtain ⟨pt, rfl, hpt⟩ := hr
          simp [hpt]
        · subst hr; simp
      · subst hr; simp
    · subst hr; simp

/-- `peer` holds P-256's point `P`, on the curve, as every key
`PublicKey::new` (`public_from_x962_spec`) and `PrivateKey::public_key`
build holds its point. -/
def p256Peer (peer : high.agreement.PublicKey) (P : P256Point) : Prop :=
  ∃ pk, peer.point = .P256 pk ∧ p256OnCurve P ∧ p256Represents2 P (pairNat pk.point.xy.val)

theorem agree_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.PrivateKey) (hk : wordsNat k.scalar.val < n256)
    (peer : high.agreement.PublicKey) (P : P256Point) (hpeer : p256Peer peer P) :
    high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      p256Agreement (wordsNat k.scalar.val) P r ⦄ := by
  obtain ⟨pk, hpk, hon, hrep⟩ := hpeer
  unfold high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.agree p256Agreement
  simp only [hpk, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  step with diffie_hellman_spec h hvg k pk P hk hon hrep as ⟨r1, hr1⟩
  rcases hq : p256Pow P (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;> simp only [hq] at hr1 ⊢
  · subst hr1; simp
  · by_cases hc : p256OnCurve (some (x, y)) <;> simp only [hc, ↓reduceIte] at hr1 ⊢
    · obtain ⟨s, rfl, hs⟩ := hr1
      simp [hs]
    · subst hr1; simp

/-- Another curve's key is refused. -/
theorem agree_other_spec (k : mid.p256.PrivateKey) (peer : high.agreement.PublicKey)
    (hpeer : ∀ pk, peer.point ≠ .P256 pk) :
    high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      r = .Err .Unsupported ⦄ := by
  unfold high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.agree
  rcases hp : peer.point with pk | pk | pk | pk | pk <;> simp_all

end P256

open P256

/-! ## The agreement API, `high::agreement`, through the modelled dispatch -/

/-- A P-256 agreement with the peer's public key, holding the point `P`:
`p256Agreement` of this key's scalar, which `hd` holds below n, as
`drawKeygen_ok` proves of a generated key and `from_bytes_spec` of one loaded
from big-endian bytes of any length, as a PKCS#8 or SEC 1 load is
(`p256_from_pkcs8`, `p256_from_sec1`). Its fault case never happens for a
scalar in [1, n) if every finite point has order n, which
`rind.spec.p256_order` proves for every finite on-curve point, though this
theorem does not yet use it to rule the fault out. -/
theorem p256_agree (h : Runs) (hvg : RunsP256) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.key.scalar.val < n256) (peer : high.agreement.PublicKey) (P : P256Point)
    (hpeer : p256Peer peer P) :
    high.agreement.PrivateKey.agree key peer ⦃ r =>
      p256Agreement (wordsNat k.key.scalar.val) P r ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with agree_spec h hvg k.key hd peer P hpeer as ⟨r, hr⟩
  rcases r with s | e <;> simpa using hr

/-- A P-256 key refuses another curve's public key. -/
theorem p256_agree_other (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (peer : high.agreement.PublicKey) (hpeer : ∀ pk, peer.point ≠ .P256 pk) :
    high.agreement.PrivateKey.agree key peer ⦃ r => r = .Err .Unsupported ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with agree_other_spec k.key peer hpeer as ⟨r, hr⟩
  simp [hr]

/-- The shared secret's bytes are the ones `p256_agree` states. -/
theorem p256_shared_secret (s : mid.p256.SharedSecret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (.P256 s) ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice]

end rind.x86_64
