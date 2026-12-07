module
public import Rind.X86_64.P384Signature
public import Rind.X86_64.OprfP256
public import Rind.X86_64.OprfP384
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ECDSA public keys from every SEC 1 point form

`ecdsa::PublicKey::new` reads its point through `sec1::uncompressed`, as
`Rind.X86_64.EcdsaDispatch` models it: an uncompressed point as it is, a
hybrid one as `sec1::hybrid` rewrites it, and a compressed one as the curve's
`PublicKey::decompress` writes it, which is SEC 1's decompression,
`OprfP256.decompress` and `OprfP384.decompress`. The
`p256_ecdsa_public_key_new` and `p384_ecdsa_public_key_new` theorems state the
key it gives for each form, from `Rind.X86_64.P256Signature`'s and
`Rind.X86_64.P384Signature`'s theorems of what it parses once the point is
uncompressed. `admin/prove` writes the aarch64 proof from this file by
renaming the target.
-/

namespace rind.x86_64

/-! ## `sec1::hybrid` -/

/-- Whether `b` is an X9.62 hybrid point whose prefix, 6 or 7, agrees with
the parity of its last byte. -/
def hybridAgrees : List U8 → Prop
  | [] => False
  | t :: rest => (t = 6#u8 ∨ t = 7#u8) ∧ ∃ y, rest.getLast? = some y ∧ y &&& 1#u8 = t &&& 1#u8

theorem is_hybrid_spec (b : Slice U8) :
    high.sec1.is_hybrid b ⦃ r => r = true ↔ hybridAgrees b.val ⦄ := by
  unfold high.sec1.is_hybrid
  step with P256.split_first_spec b as ⟨o, ho⟩
  rcases hb : b.val with _ | ⟨t, rest⟩
  · rw [hb] at ho
    subst ho
    simp [hybridAgrees]
  · rw [hb] at ho
    obtain ⟨cs, rfl, hcs⟩ := ho
    simp only
    have hlast : ∀ u : U8, (u = 6#u8 ∨ u = 7#u8) →
        (do
          let o1 ← core.slice.Slice.last cs
          core.option.Option.is_some_and
            high.sec1.is_hybrid.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool o1 u)
          ⦃ r => r = true ↔ hybridAgrees (u :: rest) ⦄ := by
      intro u hu
      cases hl : rest.getLast? with
      | none =>
        simp [core.slice.Slice.last, hcs, hl, core.option.Option.is_some_and, hybridAgrees]
      | some y =>
        simp [core.slice.Slice.last, hcs, hl, core.option.Option.is_some_and,
          high.sec1.is_hybrid.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once,
          Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand, lift, hybridAgrees, hu]
    conv => lhs; whnf
    split
    · exact hlast _ (Or.inl (UScalar.eq_of_val_eq rfl))
    · exact hlast _ (Or.inr (UScalar.eq_of_val_eq rfl))
    · rename_i hn6 hn7
      have h6 : t ≠ 6#u8 := fun h => hn6 (h.trans (UScalar.eq_of_val_eq rfl))
      have h7 : t ≠ 7#u8 := fun h => hn7 (h.trans (UScalar.eq_of_val_eq rfl))
      simp [hybridAgrees, h6, h7]

theorem get_mut_rangeTo' (s : Slice U8) (r : core.ops.range.RangeTo Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s r =
      core.slice.index.SliceIndexRangeToUsizeSlice.get_mut r s := rfl

open Classical in
/-- `sec1::hybrid`: the uncompressed point, a hybrid one's coordinates after
the prefix 4, if its prefix agrees with its y and `output` holds it. -/
theorem hybrid_spec (b out : Slice U8) :
    high.sec1.hybrid b out ⦃ p =>
      if hybridAgrees b.val then
        if b.length ≤ out.length then ∃ u : Slice U8, p.1 = .Ok u ∧ u.val = 4#u8 :: b.val.tail
        else p.1 = .Err (.KeyRejected .WrongLength)
      else p.1 = .Err (.KeyRejected .PointEncoding) ⦄ := by
  unfold high.sec1.hybrid
  step with is_hybrid_spec b as ⟨c, hc⟩
  split
  · rename_i hct
    have hag := hc.mp hct
    simp only [hag, ↓reduceIte]
    rw [get_mut_rangeTo']
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.get_mut
    by_cases hl : b.length ≤ out.length
    · rw [ite_eq_left (by simpa [Slice.len, Slice.length] using hl)]
      simp only [hl, ↓reduceIte, bind_ok]
      apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ b ?hlen)
      case hlen =>
        simp only [Slice.length, Slice.from_val, Slice.len, List.slice] at hl ⊢
        simp; omega
      intro v hv
      subst v
      obtain ⟨t, rest, hb⟩ : ∃ t rest, b.val = t :: rest := by
        have := hc.mp hct
        revert this
        cases b.val with
        | nil => simp [hybridAgrees]
        | cons t rest => intro _; exact ⟨t, rest, rfl⟩
      have hlen : 0 < b.length := by simp [Slice.length, hb]
      step as ⟨w, hw⟩
      refine ⟨w, rfl, ?_⟩
      rw [hw]
      simp [hb]
    · rw [ite_eq_right (by simpa [Slice.len, Slice.length] using hl)]
      simp [hl, error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · rename_i hcf
    have hag : ¬hybridAgrees b.val := fun h => hcf (hc.mpr h)
    simp [hag, error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-! ## P-256 -/

namespace P256

open OprfP256 in
/-- SEC 1's decompression names a point of the curve, not zero. -/
theorem decompress_some {b : List U8} {X : OprfP256.C} (h : OprfP256.decompress b = some X) :
    ∃ c, nist.fromM X = some c := by
  rcases b with _ | ⟨t, xs⟩
  · simp [OprfP256.decompress] at h
  by_cases hc : xs.length = 32 ∧ (t.val = 2 ∨ t.val = 3) ∧ beNat xs < p256
  swap
  · dsimp only [OprfP256.decompress] at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
    cases h
  obtain ⟨hxl, htag, hlt⟩ := hc
  rw [decompress_cons t xs hxl htag hlt _ _ rfl rfl] at h
  generalize (beNat xs : ZMod p256) = x at h
  generalize (x ^ 3 - 3 * x + b256) ^ ((p256 + 1) / 4) = y at h
  generalize hys : (if y.val % 2 = t.val % 2 then y else -y) = ys at h
  split_ifs at h with h2
  have hsq' : ys ^ 2 = x ^ 3 - 3 * x + b256 := by
    rw [← hys]
    split_ifs <;> simp only [neg_sq, h2]
  cases h
  exact ⟨_, fromM_toM (onCurve_of_eq x ys hsq')⟩

/-- `p256::PublicKey::decompress`, into an output of at least 65 bytes: the
uncompressed point SEC 1's decompression gives, or an error if none. -/
theorem decompress_spec (h : Runs) (hheld : Held) (b out : Slice U8) (hout : 65 ≤ out.length) :
    mid.p256.PublicKey.decompress b out ⦃ p =>
      match OprfP256.decompress b.val with
      | some X => ∃ u : Slice U8, p.1 = .Ok u ∧ u.val.head? = some 4#u8 ∧ u.length = 65 ∧
          nist.fromM X = some (x962Coords u.val)
      | none => ∃ e, p.1 = .Err e ⦄ := by
  obtain ⟨en, hen⟩ := h.2.1
  unfold mid.p256.PublicKey.decompress mid.p256.Affine.from_compressed
  rw [hen, hheld]
  simp only [bind_ok]
  step with OprfP256.from_x962_compressed_spec h b as ⟨r, hr⟩
  unfold OprfP256.Decoded at hr
  split at hr
  · rename_i X hX
    obtain ⟨pt, rfl, hpt⟩ := hr
    obtain ⟨c, hc⟩ := decompress_some hX
    simp only [core.result.Result.map, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      P.Insts.CoreOpsFunctionFnOnceTupleAffineMontPointAffine.call_once, mid.p256.Affine.constructor,
      mid.p256.PublicKey.BYTES, mid.p256.FieldElement.BYTES]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [get_mut_rangeTo']
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.get_mut
    rw [ite_eq_left (by simp only [hi2, hi1]; simpa using hout)]
    simp only [bind_ok, mid.p256.Affine.to_uncompressed]
    obtain ⟨hx, hy, hxy⟩ := hpt
    step with as_bytes_uncompressed_spec h pt hx hy as ⟨a, ha4, hac⟩
    simp only [lift, bind_ok]
    apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ a.to_slice ?hlen)
    case hlen =>
      simp only [Slice.length, Slice.from_val, List.slice, hi1, hi2]
      simp; omega
    intro v hv
    subst v
    rw [hX]
    simp only [WP.spec_ok]
    refine ⟨_, rfl, by simpa using ha4, by simp [Slice.length], ?_⟩
    rw [hc]
    simp only [Array.to_slice, Slice.from_val] at hac ⊢
    rw [hac, hxy, hc]
    rfl
  · rename_i hX
    obtain ⟨err, rfl⟩ := hr
    simp [hX, core.result.Result.map, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

open Classical in
/-- What `PublicKey::new` gives for the X9.62 point `bytes` on P-256: an
uncompressed point as `x962Outcome` states, with `good` of its coordinates;
a compressed one refused unless SEC 1's decompression gives a point, and
otherwise `good` of that point; a hybrid one refused unless its prefix
agrees with its y, and otherwise as the uncompressed point with its
coordinates; anything else refused. -/
def sec1Outcome {α : Type} (bytes : List U8) (good : nist.Point → α → Prop)
    (r : core.result.Result α error.Error) : Prop :=
  match bytes with
  | [] => r = .Err (.KeyRejected .WrongLength)
  | t :: rest =>
    if t = 4#u8 then x962Outcome bytes (good (some (x962Coords bytes))) r
    else if t = 2#u8 ∨ t = 3#u8 then
      match OprfP256.decompress bytes with
      | some X => ∃ a, r = .Ok a ∧ good (nist.fromM X) a
      | none => ∃ e, r = .Err e
    else if t = 6#u8 ∨ t = 7#u8 then
      if hybridAgrees bytes then
        x962Outcome (4#u8 :: rest) (good (some (x962Coords (4#u8 :: rest)))) r
      else r = .Err (.KeyRejected .PointEncoding)
    else r = .Err (.KeyRejected .PointEncoding)

/-- `PublicKey::new` for a P-256 algorithm, from what its parser makes of an
uncompressed point. -/
theorem public_key_new_of (h : Runs) (hheld : Held) (alg : high.signature.ecdsa.VerificationAlgorithm)
    (hd : alg.decompress = mid.p256.PublicKey.decompress)
    {good : nist.Point → high.signature.ecdsa.PublicKey → Prop}
    (hu : ∀ u : Slice U8, high.signature.ecdsa.PublicKey.from_uncompressed alg u ⦃ r =>
      x962Outcome u.val (good (some (x962Coords u.val))) r ⦄)
    (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new alg bytes ⦃ r => sec1Outcome bytes.val good r ⦄ := by
  unfold high.signature.ecdsa.PublicKey.new high.sec1.uncompressed
  rw [hd]
  unfold sec1Outcome
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp
  · simp only
    by_cases h4 : t = 4#u8
    · simp only [h4, ↓reduceIte, bind_ok]
      have := hu bytes
      rw [hb] at this
      simpa [h4] using this
    simp only [h4, ↓reduceIte]
    by_cases h23 : t = 2#u8 ∨ t = 3#u8
    · simp only [h23, ↓reduceIte]
      apply WP.spec_bind (decompress_spec h hheld bytes (Array.repeat 133#usize 0#u8).to_slice
        (by simp [Slice.length, Array.to_slice, Array.repeat]))
      rintro ⟨p1, p2⟩ hp
      rw [hb] at hp
      simp only at hp ⊢
      split at hp
      · rename_i X hX
        obtain ⟨u, hu1, hu4, hul, hXu⟩ := hp
        subst hu1
        apply WP.spec_mono (hu u)
        intro r hr
        unfold x962Outcome at hr
        have hon : p256OnCurve (some (x962Coords u.val)) := hXu ▸ nist.onCurve_fromM X
        simp only [hu4, ↓reduceIte, hul, hon] at hr
        obtain ⟨a, ha, hg⟩ := hr
        exact ⟨a, ha, hXu ▸ hg⟩
      · obtain ⟨e, he⟩ := hp
        subst he
        simp
    simp only [h23, ↓reduceIte]
    by_cases h67 : t = 6#u8 ∨ t = 7#u8
    · simp only [h67, ↓reduceIte]
      apply WP.spec_bind (hybrid_spec bytes (Array.repeat 133#usize 0#u8).to_slice)
      rintro ⟨p1, p2⟩ hp
      rw [hb] at hp
      simp only at hp ⊢
      by_cases hag : hybridAgrees (t :: rest)
      · simp only [hag, ↓reduceIte] at hp ⊢
        by_cases hlen : bytes.length ≤ (Array.to_slice (Array.repeat 133#usize 0#u8)).length
        · simp only [hlen, ↓reduceIte] at hp
          obtain ⟨u, rfl, huv⟩ := hp
          apply WP.spec_mono (hu u)
          intro r hr
          simpa [huv] using hr
        · simp only [hlen, ↓reduceIte] at hp
          subst hp
          simp only [Slice.length, hb] at hlen
          simp [Array.repeat, Array.to_slice] at hlen
          simp [x962Outcome]
          omega
      · simp only [hag, ↓reduceIte] at hp ⊢
        subst hp
        simp
    simp only [h67, ↓reduceIte]
    simp

end P256

/-- A P-256 public key parsed from its X9.62 encoding, uncompressed,
compressed, or hybrid, as `P256.sec1Outcome` states: otherwise refused, its
verification is ECDSA's of a message's SHA-256 under the point it names. -/
theorem p256_ecdsa_public_key_new (h : Runs) (hvg : RunsP256) (hheld : Held) (hc : Cached)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P256_SHA256_FIXED bytes ⦃ r =>
      P256.sec1Outcome bytes.val (fun Q pk => ∀ (msg sig : Slice U8), msg.length ≤ maxInput →
        high.signature.ecdsa.PublicKey.verify pk msg sig ⦃ v =>
          ecdsaVerdict Q (sha256E msg.val) sig.val v ⦄) r ⦄ :=
  P256.public_key_new_of h hheld _ rfl (p256_ecdsa_from_uncompressed h hvg hheld hc hsha) bytes

/-- A P-256 public key for DER signatures parsed from its X9.62 encoding,
uncompressed, compressed, or hybrid, as `P256.sec1Outcome` states: otherwise
refused, its verification is ECDSA's of a message's SHA-256 under the point
it names, of the r and s a DER signature encodes. -/
theorem p256_ecdsa_public_key_new_asn1 (h : Runs) (hvg : RunsP256) (hheld : Held) (hc : Cached)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P256_SHA256_ASN1 bytes ⦃ r =>
      P256.sec1Outcome bytes.val (fun Q pk => ∀ (msg sig : Slice U8), msg.length ≤ maxInput →
        high.signature.ecdsa.PublicKey.verify pk msg sig ⦃ v =>
          ecdsaDerVerdict Q (sha256E msg.val) sig.val v ⦄) r ⦄ :=
  P256.public_key_new_of h hheld _ rfl (p256_ecdsa_from_uncompressed_asn1 h hvg hheld hc hsha) bytes

namespace P384

open OprfP384 in
/-- SEC 1's decompression names a point of the curve, not zero. -/
theorem decompress_some {b : List U8} {X : OprfP384.C} (h : OprfP384.decompress b = some X) :
    ∃ c, nist.fromM X = some c := by
  rcases b with _ | ⟨t, xs⟩
  · simp [OprfP384.decompress] at h
  by_cases hc : xs.length = 48 ∧ (t.val = 2 ∨ t.val = 3) ∧ beNat xs < p384
  swap
  · dsimp only [OprfP384.decompress] at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
    cases h
  obtain ⟨hxl, htag, hlt⟩ := hc
  rw [decompress_cons t xs hxl htag hlt _ _ rfl rfl] at h
  generalize (beNat xs : ZMod p384) = x at h
  generalize (x ^ 3 - 3 * x + b384) ^ ((p384 + 1) / 4) = y at h
  generalize hys : (if y.val % 2 = t.val % 2 then y else -y) = ys at h
  split_ifs at h with h2
  have hsq' : ys ^ 2 = x ^ 3 - 3 * x + b384 := by
    rw [← hys]
    split_ifs <;> simp only [neg_sq, h2]
  cases h
  exact ⟨_, fromM_toM (onCurve_of_eq x ys hsq')⟩

/-- `p384::PublicKey::decompress`, into an output of at least 97 bytes: the
uncompressed point SEC 1's decompression gives, or an error if none. -/
theorem decompress_spec (h : Runs) (b out : Slice U8) (hout : 97 ≤ out.length) :
    mid.p384.PublicKey.decompress b out ⦃ p =>
      match OprfP384.decompress b.val with
      | some X => ∃ u : Slice U8, p.1 = .Ok u ∧ u.val.head? = some 4#u8 ∧ u.length = 97 ∧
          nist.fromM X = some (p384Coords u.val)
      | none => ∃ e, p.1 = .Err e ⦄ := by
  obtain ⟨en, hen⟩ := h.2.1
  unfold mid.p384.PublicKey.decompress
  rw [hen]
  simp only [bind_ok]
  step with OprfP384.from_x962_compressed_spec h b as ⟨r, hr⟩
  unfold OprfP384.Decoded at hr
  split at hr
  · rename_i X hX
    obtain ⟨pt, rfl, hpt⟩ := hr
    obtain ⟨c, hc⟩ := decompress_some hX
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      mid.p384.PublicKey.BYTES, mid.p384.FieldElement.BYTES]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [get_mut_rangeTo']
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.get_mut
    rw [ite_eq_left (by simp only [hi2, hi1]; simpa using hout)]
    simp only [bind_ok]
    obtain ⟨hx, hy, hxy⟩ := hpt
    step with as_bytes_uncompressed_spec h pt hx hy as ⟨a, ha4, hac⟩
    simp only [lift, bind_ok]
    apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ a.to_slice ?hlen)
    case hlen =>
      simp only [Slice.length, Slice.from_val, List.slice, hi1, hi2]
      simp; omega
    intro v hv
    subst v
    rw [hX]
    simp only [WP.spec_ok]
    refine ⟨_, rfl, by simpa using ha4, by simp [Slice.length], ?_⟩
    rw [hc]
    simp only [Array.to_slice, Slice.from_val] at hac ⊢
    rw [hac, hxy, hc]
    rfl
  · rename_i hX
    obtain ⟨err, rfl⟩ := hr
    simp [hX, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

open Classical in
/-- What `PublicKey::new` gives for the X9.62 point `bytes` on P-384: an
uncompressed point as `x962Outcome` states, with `good` of its coordinates;
a compressed one refused unless SEC 1's decompression gives a point, and
otherwise `good` of that point; a hybrid one refused unless its prefix
agrees with its y, and otherwise as the uncompressed point with its
coordinates; anything else refused. -/
def sec1Outcome {α : Type} (bytes : List U8) (good : nist.Point → α → Prop)
    (r : core.result.Result α error.Error) : Prop :=
  match bytes with
  | [] => r = .Err (.KeyRejected .WrongLength)
  | t :: rest =>
    if t = 4#u8 then x962Outcome bytes (good (some (p384Coords bytes))) r
    else if t = 2#u8 ∨ t = 3#u8 then
      match OprfP384.decompress bytes with
      | some X => ∃ a, r = .Ok a ∧ good (nist.fromM X) a
      | none => ∃ e, r = .Err e
    else if t = 6#u8 ∨ t = 7#u8 then
      if hybridAgrees bytes then
        x962Outcome (4#u8 :: rest) (good (some (p384Coords (4#u8 :: rest)))) r
      else r = .Err (.KeyRejected .PointEncoding)
    else r = .Err (.KeyRejected .PointEncoding)

/-- `PublicKey::new` for a P-384 algorithm, from what its parser makes of an
uncompressed point. -/
theorem public_key_new_of (h : Runs) (alg : high.signature.ecdsa.VerificationAlgorithm)
    (hd : alg.decompress = mid.p384.PublicKey.decompress)
    {good : nist.Point → high.signature.ecdsa.PublicKey → Prop}
    (hu : ∀ u : Slice U8, high.signature.ecdsa.PublicKey.from_uncompressed alg u ⦃ r =>
      x962Outcome u.val (good (some (p384Coords u.val))) r ⦄)
    (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new alg bytes ⦃ r => sec1Outcome bytes.val good r ⦄ := by
  unfold high.signature.ecdsa.PublicKey.new high.sec1.uncompressed
  rw [hd]
  unfold sec1Outcome
  rcases hb : bytes.val with _ | ⟨t, rest⟩
  · simp
  · simp only
    by_cases h4 : t = 4#u8
    · simp only [h4, ↓reduceIte, bind_ok]
      have := hu bytes
      rw [hb] at this
      simpa [h4] using this
    simp only [h4, ↓reduceIte]
    by_cases h23 : t = 2#u8 ∨ t = 3#u8
    · simp only [h23, ↓reduceIte]
      apply WP.spec_bind (decompress_spec h bytes (Array.repeat 133#usize 0#u8).to_slice
        (by simp [Slice.length, Array.to_slice, Array.repeat]))
      rintro ⟨p1, p2⟩ hp
      rw [hb] at hp
      simp only at hp ⊢
      split at hp
      · rename_i X hX
        obtain ⟨u, hu1, hu4, hul, hXu⟩ := hp
        subst hu1
        apply WP.spec_mono (hu u)
        intro r hr
        unfold x962Outcome at hr
        have hon : p384OnCurve (some (p384Coords u.val)) := hXu ▸ nist.onCurve_fromM X
        simp only [hu4, ↓reduceIte, hul, hon] at hr
        obtain ⟨a, ha, hg⟩ := hr
        exact ⟨a, ha, hXu ▸ hg⟩
      · obtain ⟨e, he⟩ := hp
        subst he
        simp
    simp only [h23, ↓reduceIte]
    by_cases h67 : t = 6#u8 ∨ t = 7#u8
    · simp only [h67, ↓reduceIte]
      apply WP.spec_bind (hybrid_spec bytes (Array.repeat 133#usize 0#u8).to_slice)
      rintro ⟨p1, p2⟩ hp
      rw [hb] at hp
      simp only at hp ⊢
      by_cases hag : hybridAgrees (t :: rest)
      · simp only [hag, ↓reduceIte] at hp ⊢
        by_cases hlen : bytes.length ≤ (Array.to_slice (Array.repeat 133#usize 0#u8)).length
        · simp only [hlen, ↓reduceIte] at hp
          obtain ⟨u, rfl, huv⟩ := hp
          apply WP.spec_mono (hu u)
          intro r hr
          simpa [huv] using hr
        · simp only [hlen, ↓reduceIte] at hp
          subst hp
          simp only [Slice.length, hb] at hlen
          simp [Array.repeat, Array.to_slice] at hlen
          simp [x962Outcome]
          omega
      · simp only [hag, ↓reduceIte] at hp ⊢
        subst hp
        simp
    simp only [h67, ↓reduceIte]
    simp

end P384

/-- A P-384 public key parsed from its X9.62 encoding, uncompressed,
compressed, or hybrid, as `P384.sec1Outcome` states: otherwise refused, its
verification is ECDSA's of a message's SHA-384 under the point it names. -/
theorem p384_ecdsa_public_key_new (h : Runs) (hvg : RunsP384) (hheld : Held) (hc : P384.Cached)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P384_SHA384_FIXED bytes ⦃ r =>
      P384.sec1Outcome bytes.val (fun Q pk => ∀ (msg sig : Slice U8), msg.length ≤ maxInput →
        high.signature.ecdsa.PublicKey.verify pk msg sig ⦃ v =>
          ecdsaVerdict384 Q (sha384E msg.val) sig.val v ⦄) r ⦄ :=
  P384.public_key_new_of h _ rfl (p384_ecdsa_from_uncompressed h hvg hheld hc hsha) bytes

/-- A P-384 public key for DER signatures parsed from its X9.62 encoding,
uncompressed, compressed, or hybrid, as `P384.sec1Outcome` states: otherwise
refused, its verification is ECDSA's of a message's SHA-384 under the point
it names, of the r and s a DER signature encodes. -/
theorem p384_ecdsa_public_key_new_asn1 (h : Runs) (hvg : RunsP384) (hheld : Held) (hc : P384.Cached)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P384_SHA384_ASN1 bytes ⦃ r =>
      P384.sec1Outcome bytes.val (fun Q pk => ∀ (msg sig : Slice U8), msg.length ≤ maxInput →
        high.signature.ecdsa.PublicKey.verify pk msg sig ⦃ v =>
          ecdsaDerVerdict384 Q (sha384E msg.val) sig.val v ⦄) r ⦄ :=
  P384.public_key_new_of h _ rfl (p384_ecdsa_from_uncompressed_asn1 h hvg hheld hc hsha) bytes

end rind.x86_64
