module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.P384Signature
public import Rind.X86_64.DerDecode
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# P-256 and P-384 keys loaded from SEC 1 and PKCS#8

The signature API's `from_pkcs8` and `from_sec1`,
for P-256 and P-384, as `ecLoadDer` states: refused unless their DER decodes,
as `Rind.Der.Keys`'s `decodeSec1Pkcs8` and `decodeSec1` state, which accept
only DER's encoding of the key, and otherwise loaded from the private key it
holds, read big-endian at any length by `from_bytes_spec`, checked against
the public key it may hold. This translation's `sec1::decode` and
`decode_pkcs8` are `Rind.Der`'s, through `DerLink.lean`'s conversions.
`admin/prove` writes the aarch64 proof from this file by renaming the target.
-/

namespace rind.x86_64

/-! ## What the theorems state -/

open Classical in
/-- What loading a private key from a container gives, on a curve of order
`n` whose X9.62 uncompressed public key for a scalar is `pub` and whose
compression is `compress`, for the big-endian scalar `sk` and the public key
`pk`, if any, the container holds: refused unless the scalar is in [1, n) and
`pk`, if present, is its public key, uncompressed, compressed, or hybrid;
otherwise a key `K` states for that scalar. -/
def ecLoad {α : Type} (n : Nat) (pub : Nat → List U8 → Prop) (compress : List U8 → List U8)
    (K : α → Nat → Prop) (sk : List U8) (pk : Option (List U8))
    (r : core.result.Result α error.Error) : Prop :=
  if 0 < beNat sk ∧ beNat sk < n then
    ∃ b, pub (beNat sk) b ∧
      if ∀ p, pk = some p → p = b ∨ p = compress b ∨ p = x962Hybrid b then ∃ k, r = .Ok k ∧ K k (beNat sk)
      else r = .Err (.KeyRejected .MismatchedSec1PublicKey)
  else r = .Err (.KeyRejected .ScalarOutOfRange)

/-- What a loader that decodes `der` with `decode` gives: refused if it does
not decode, and otherwise `ecLoad` of the key it holds. -/
def ecLoadDer {α : Type} (n : Nat) (pub : Nat → List U8 → Prop) (compress : List U8 → List U8)
    (K : α → Nat → Prop) (decode : List U8 → Option (List U8 × Option (List U8)))
    (der : List U8) (r : core.result.Result α error.Error) : Prop :=
  match decode der with
  | some (sk, pk) => ecLoad n pub compress K sk pk r
  | none => ∃ e, r = .Err e

section
variable {n : Nat} {pub : Nat → List U8 → Prop} {compress : List U8 → List U8}

theorem ecLoad_ok_map {α β : Type} {K : α → Nat → Prop} {K' : β → Nat → Prop} {sk : List U8}
    {pk : Option (List U8)} {a : α} {b : β} (hab : ∀ d, K a d → K' b d)
    (h : ecLoad n pub compress K sk pk (.Ok a)) : ecLoad n pub compress K' sk pk (.Ok b) := by
  unfold ecLoad at h ⊢
  split_ifs at h ⊢ with hr
  · obtain ⟨B, hB, h⟩ := h
    refine ⟨B, hB, ?_⟩
    split_ifs at h ⊢ with hm
    obtain ⟨k, hk, hK⟩ := h
    cases hk
    exact ⟨b, rfl, hab _ hK⟩

theorem ecLoad_err_map {α β : Type} {K : α → Nat → Prop} {K' : β → Nat → Prop} {sk : List U8}
    {pk : Option (List U8)} {e : error.Error} (h : ecLoad n pub compress K sk pk (.Err e)) :
    ecLoad n pub compress K' sk pk (.Err e) := by
  unfold ecLoad at h ⊢
  split_ifs at h ⊢ with hr
  · obtain ⟨B, hB, h⟩ := h
    refine ⟨B, hB, ?_⟩
    split_ifs at h ⊢ with hm
    · obtain ⟨k, hk, -⟩ := h
      cases hk
    · simpa using h
  · simpa using h

theorem ecLoad_ok {α : Type} {K : α → Nat → Prop} {sk : List U8} {pk : Option (List U8)} {a : α}
    (h : ecLoad n pub compress K sk pk (.Ok a)) : K a (beNat sk) := by
  unfold ecLoad at h
  split_ifs at h
  · obtain ⟨B, -, h⟩ := h
    split_ifs at h
    obtain ⟨k, hk, hK⟩ := h
    cases hk
    exact hK

theorem ecLoadDer_ok_map {α β : Type} {K : α → Nat → Prop} {K' : β → Nat → Prop}
    {decode : List U8 → Option (List U8 × Option (List U8))} {der : List U8} {a : α} {b : β}
    (hab : ∀ d, K a d → K' b d) (h : ecLoadDer n pub compress K decode der (.Ok a)) :
    ecLoadDer n pub compress K' decode der (.Ok b) := by
  unfold ecLoadDer at h ⊢
  cases hdec : decode der with
  | none =>
    rw [hdec] at h
    obtain ⟨e, he⟩ := h
    cases he
  | some p =>
    obtain ⟨sk, pk⟩ := p
    rw [hdec] at h
    exact ecLoad_ok_map hab h

theorem ecLoadDer_err_map {α β : Type} {K : α → Nat → Prop} {K' : β → Nat → Prop}
    {decode : List U8 → Option (List U8 × Option (List U8))} {der : List U8} {e : error.Error}
    (h : ecLoadDer n pub compress K decode der (.Err e)) :
    ecLoadDer n pub compress K' decode der (.Err e) := by
  unfold ecLoadDer at h ⊢
  cases hdec : decode der with
  | none => exact ⟨e, rfl⟩
  | some p =>
    obtain ⟨sk, pk⟩ := p
    rw [hdec] at h
    exact ecLoad_err_map h

theorem ecLoadDer_ok {α : Type} {K : α → Nat → Prop}
    {decode : List U8 → Option (List U8 × Option (List U8))} {der : List U8} {a : α}
    (h : ecLoadDer n pub compress K decode der (.Ok a)) : ∃ d, K a d := by
  unfold ecLoadDer at h
  cases hdec : decode der with
  | none =>
    rw [hdec] at h
    obtain ⟨e, he⟩ := h
    cases he
  | some p =>
    obtain ⟨sk, pk⟩ := p
    rw [hdec] at h
    exact ⟨_, ecLoad_ok h⟩

end

namespace P256

/-- `sec1::is_public_key` of a key's own uncompressed public key. -/
theorem is_own_public_key_spec (s enc : Slice U8) (d : Nat) (hs : p256PublicKey d s.val) :
    high.sec1.is_public_key s enc ⦃ b => b ↔ enc.val = s.val ∨ enc.val = x962Compress s.val ∨
      enc.val = x962Hybrid s.val ⦄ := by
  obtain ⟨hl, h4, -⟩ := hs
  obtain ⟨xy, hxy⟩ : ∃ xy, s.val = 4#u8 :: xy := by
    revert h4; cases s.val with
    | nil => simp
    | cons a t => intro h4; simp at h4; exact ⟨t, by rw [h4]⟩
  have hxyl : xy.length = 64 := by
    have := congrArg List.length hxy; rw [hl] at this; simp at this; omega
  rw [hxy]
  exact sec1_is_public_key_spec s enc xy hxy hxyl

/-! ### The signature API -/

/-- What `SigningKey::from_decoded` makes of a decoded SEC 1 key. -/
theorem from_decoded_spec (h : Runs) (hvg : RunsP256) (d : high.sec1.Decoded) :
    high.ecdsa.SigningKey.from_decoded P256C d ⦃ r =>
      ecLoad n256 p256PublicKey x962Compress SigningKeyOf d.private_key.val
        (d.public_key.map (·.val)) r ⦄ := by
  unfold high.ecdsa.SigningKey.from_decoded
  simp only [mid.p256.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.from_bytes,
    mid.p256.StaticPrivateKey.from_bytes]
  step with new_secret_spec h
  step with from_bytes_spec d.private_key as ⟨r, hr⟩
  unfold ecLoad
  split_ifs at hr ⊢ with hin
  · obtain ⟨k, rfl, hk⟩ := hr
    simp only [core.result.Result.map, P.Insts.CoreOpsFunctionFnOnceTuplePrivateKeyStaticPrivateKey.call_once,
      mid.p256.StaticPrivateKey.constructor, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hk' : scNat k.scalar = beNat d.private_key.val := hk
    step with signing_new_spec k (hk' ▸ hin.1) (hk' ▸ hin.2) as ⟨key, hkey⟩
    rw [hk'] at hkey
    rcases hpub : d.public_key with _ | enc
    · obtain ⟨ep, -, hpk⟩ := WP.spec_exists (public_key_bytes_spec h hvg key _ hkey)
      simp only [WP.spec_ok, Option.map_none]
      refine ⟨_, hpk, ?_⟩
      rw [ite_eq_left (by simp)]
      exact ⟨_, rfl, hkey⟩
    · simp only [Option.map_some]
      step with is_public_key_spec h hvg key _ hkey enc as ⟨b, B, hB, hb⟩
      split
      · rename_i hbt
        simp only [WP.spec_ok]
        refine ⟨B, hB, ?_⟩
        rw [ite_eq_left (by simpa using hb.mp hbt)]
        exact ⟨_, rfl, hkey⟩
      · rename_i hbf
        simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
        refine ⟨B, hB, ?_⟩
        rw [ite_eq_right (by simpa using fun h => hbf (hb.mpr h))]
        trivial
  · subst hr
    simp [core.result.Result.map, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem from_pkcs8_der_spec (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    high.ecdsa.SigningKey.from_pkcs8_der P256C der ⦃ r =>
      ecLoadDer n256 p256PublicKey x962Compress SigningKeyOf
        (rind.der.decodeSec1Pkcs8 rind.der.prime256v1Oid) der.val r ⦄ := by
  unfold high.ecdsa.SigningKey.from_pkcs8_der
  step with new_secret_spec h
  step with p256_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_pkcs8_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact from_decoded_spec h hvg d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem from_sec1_der_spec (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    high.ecdsa.SigningKey.from_sec1_der P256C der ⦃ r =>
      ecLoadDer n256 p256PublicKey x962Compress SigningKeyOf
        (rind.der.decodeSec1 rind.der.prime256v1Oid) der.val r ⦄ := by
  unfold high.ecdsa.SigningKey.from_sec1_der
  step with new_secret_spec h
  step with p256_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact from_decoded_spec h hvg d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Every P-256 signing descriptor's PKCS#8 loader is failure-free. -/
theorem load_from_pkcs8_spec (h : Runs) (hvg : RunsP256) (hheld : Held)
    (wrapSigning : P256SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P256VerifyingKey → high.signature.ecdsa.Key)
    (der : Slice U8) :
    high.signature.ecdsa.KeyPair.load P256C wrapSigning wrapVerifying (.Pkcs8 der) ⦃ r => True ⦄ := by
  unfold high.signature.ecdsa.KeyPair.load
  simp only
  step with from_pkcs8_der_spec h hvg der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P256.load_tail_spec h hvg hheld signing d hd wrapSigning wrapVerifying)
    rintro r ⟨vk, ep, rfl, -, -, -⟩
    simp
  · simp only [WP.spec_ok]

/-- Every P-256 signing descriptor's SEC 1 loader is failure-free. -/
theorem load_from_sec1_spec (h : Runs) (hvg : RunsP256) (hheld : Held)
    (wrapSigning : P256SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P256VerifyingKey → high.signature.ecdsa.Key)
    (der : Slice U8) :
    high.signature.ecdsa.KeyPair.load P256C wrapSigning wrapVerifying (.Sec1 der) ⦃ r => True ⦄ := by
  unfold high.signature.ecdsa.KeyPair.load
  simp only
  step with from_sec1_der_spec h hvg der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P256.load_tail_spec h hvg hheld signing d hd wrapSigning wrapVerifying)
    rintro r ⟨vk, ep, rfl, -, -, -⟩
    simp
  · simp only [WP.spec_ok]

/-- Every P256 signing descriptor's scalar-and-public-key loader is failure-free. -/
theorem load_from_scalar_spec (h : Runs) (hvg : RunsP256) (hheld : Held)
    (wrapSigning : P256SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P256VerifyingKey → high.signature.ecdsa.Key)
    (sk pk : Slice U8) :
    high.signature.ecdsa.KeyPair.load P256C wrapSigning wrapVerifying (.Scalar sk pk) ⦃ r => True ⦄ := by
  unfold high.signature.ecdsa.KeyPair.load
  simp only
  step with from_scalar_spec h hvg sk pk as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl hin
  · subst hr
    simp
  · obtain ⟨b, hb, hr⟩ := hr
    by_cases hm : pk.val = b ∨ pk.val = x962Compress b ∨ pk.val = x962Hybrid b
    · rw [ite_eq_left hm] at hr
      obtain ⟨key, rfl, hkey⟩ := hr
      apply WP.spec_mono (P256.load_tail_spec h hvg hheld key _ hkey wrapSigning wrapVerifying)
      rintro r ⟨vk, ep, rfl, -, -, -⟩
      simp [hm]
    · rw [ite_eq_right hm] at hr
      subst hr
      simp
  · subst hr
    simp

end P256

namespace P384

/-- `sec1::is_public_key` of a key's own uncompressed public key. -/
theorem is_own_public_key_spec (s enc : Slice U8) (d : Nat) (hs : p384PublicKey d s.val) :
    high.sec1.is_public_key s enc ⦃ b => b ↔ enc.val = s.val ∨ enc.val = x962Compress384 s.val ∨
      enc.val = x962Hybrid s.val ⦄ := by
  obtain ⟨hl, h4, -⟩ := hs
  obtain ⟨xy, hxy⟩ : ∃ xy, s.val = 4#u8 :: xy := by
    revert h4; cases s.val with
    | nil => simp
    | cons a t => intro h4; simp at h4; exact ⟨t, by rw [h4]⟩
  have hxyl : xy.length = 96 := by
    have := congrArg List.length hxy; rw [hl] at this; simp at this; omega
  rw [hxy]
  exact sec1_is_public_key_spec s enc xy hxy hxyl

/-! ### The signature API -/

/-- What `SigningKey::from_decoded` makes of a decoded SEC 1 key. -/
theorem from_decoded_spec (h : Runs) (hvg : RunsP384) (d : high.sec1.Decoded) :
    high.ecdsa.SigningKey.from_decoded P384C d ⦃ r =>
      ecLoad n384 p384PublicKey x962Compress384 SigningKeyOf384 d.private_key.val
        (d.public_key.map (·.val)) r ⦄ := by
  unfold high.ecdsa.SigningKey.from_decoded
  simp only [mid.p384.StaticPrivateKey.Insts.RindHighCurvePrivateKeyScalar.from_bytes,
    mid.p384.StaticPrivateKey.from_bytes]
  step with new_secret_spec h
  step with from_bytes_spec d.private_key as ⟨r, hr⟩
  unfold ecLoad
  split_ifs at hr ⊢ with hin
  · obtain ⟨k, rfl, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hk' : scNat k.scalar = beNat d.private_key.val := hk
    step with signing_new_spec k (hk' ▸ hin.1) (hk' ▸ hin.2) as ⟨key, hkey⟩
    rw [hk'] at hkey
    rcases hpub : d.public_key with _ | enc
    · obtain ⟨ep, -, hpk⟩ := WP.spec_exists (public_key_bytes_spec h hvg key _ hkey)
      simp only [WP.spec_ok, Option.map_none]
      refine ⟨_, hpk, ?_⟩
      rw [ite_eq_left (by simp)]
      exact ⟨_, rfl, hkey⟩
    · simp only [Option.map_some]
      step with is_public_key_spec h hvg key _ hkey enc as ⟨b, B, hB, hb⟩
      split
      · rename_i hbt
        simp only [WP.spec_ok]
        refine ⟨B, hB, ?_⟩
        rw [ite_eq_left (by simpa using hb.mp hbt)]
        exact ⟨_, rfl, hkey⟩
      · rename_i hbf
        simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
        refine ⟨B, hB, ?_⟩
        rw [ite_eq_right (by simpa using fun h => hbf (hb.mpr h))]
        trivial
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem from_pkcs8_der_spec (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    high.ecdsa.SigningKey.from_pkcs8_der P384C der ⦃ r =>
      ecLoadDer n384 p384PublicKey x962Compress384 SigningKeyOf384
        (rind.der.decodeSec1Pkcs8 rind.der.secp384r1Oid) der.val r ⦄ := by
  unfold high.ecdsa.SigningKey.from_pkcs8_der
  step with new_secret_spec h
  step with p384_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_pkcs8_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact from_decoded_spec h hvg d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem from_sec1_der_spec (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    high.ecdsa.SigningKey.from_sec1_der P384C der ⦃ r =>
      ecLoadDer n384 p384PublicKey x962Compress384 SigningKeyOf384
        (rind.der.decodeSec1 rind.der.secp384r1Oid) der.val r ⦄ := by
  unfold high.ecdsa.SigningKey.from_sec1_der
  step with new_secret_spec h
  step with p384_oid_spec as ⟨oi, hoi⟩
  step with sec1_decode_spec der oi as ⟨r, hr⟩
  rw [hoi] at hr
  unfold ecLoadDer
  rcases r with d | e
  · rw [hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact from_decoded_spec h hvg d
  · rw [hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Every P-384 signing descriptor's PKCS#8 loader is failure-free. -/
theorem load_from_pkcs8_spec (h : Runs) (hvg : RunsP384) (hheld : Held)
    (wrapSigning : P384SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P384VerifyingKey → high.signature.ecdsa.Key)
    (der : Slice U8) :
    high.signature.ecdsa.KeyPair.load P384C wrapSigning wrapVerifying (.Pkcs8 der) ⦃ r => True ⦄ := by
  unfold high.signature.ecdsa.KeyPair.load
  simp only
  step with from_pkcs8_der_spec h hvg der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P384.load_tail_spec h hvg hheld signing d hd wrapSigning wrapVerifying)
    rintro r ⟨vk, ep, rfl, -, -, -⟩
    simp
  · simp only [WP.spec_ok]

/-- Every P-384 signing descriptor's SEC 1 loader is failure-free. -/
theorem load_from_sec1_spec (h : Runs) (hvg : RunsP384) (hheld : Held)
    (wrapSigning : P384SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P384VerifyingKey → high.signature.ecdsa.Key)
    (der : Slice U8) :
    high.signature.ecdsa.KeyPair.load P384C wrapSigning wrapVerifying (.Sec1 der) ⦃ r => True ⦄ := by
  unfold high.signature.ecdsa.KeyPair.load
  simp only
  step with from_sec1_der_spec h hvg der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P384.load_tail_spec h hvg hheld signing d hd wrapSigning wrapVerifying)
    rintro r ⟨vk, ep, rfl, -, -, -⟩
    simp
  · simp only [WP.spec_ok]

/-- Every P384 signing descriptor's scalar-and-public-key loader is failure-free. -/
theorem load_from_scalar_spec (h : Runs) (hvg : RunsP384) (hheld : Held)
    (wrapSigning : P384SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P384VerifyingKey → high.signature.ecdsa.Key)
    (sk pk : Slice U8) :
    high.signature.ecdsa.KeyPair.load P384C wrapSigning wrapVerifying (.Scalar sk pk) ⦃ r => True ⦄ := by
  unfold high.signature.ecdsa.KeyPair.load
  simp only
  step with from_scalar_spec h hvg sk pk as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl hin
  · subst hr
    simp
  · obtain ⟨b, hb, hr⟩ := hr
    by_cases hm : pk.val = b ∨ pk.val = x962Compress384 b ∨ pk.val = x962Hybrid b
    · rw [ite_eq_left hm] at hr
      obtain ⟨key, rfl, hkey⟩ := hr
      apply WP.spec_mono (P384.load_tail_spec h hvg hheld key _ hkey wrapSigning wrapVerifying)
      rintro r ⟨vk, ep, rfl, -, -, -⟩
      simp [hm]
    · rw [ite_eq_right hm] at hr
      subst hr
      simp
  · subst hr
    simp

end P384

/-! ## P-256 -/

/-- An ECDSA P-256 key pair loaded from PKCS#8: refused unless its DER
decodes, as `decodeSec1Pkcs8` states, to a key on P-256 whose private key,
read big-endian, is in [1, n), with no public key or its own, and otherwise
a key pair holding that scalar and its public key. -/
theorem p256_ecdsa_from_pkcs8 (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA256_FIXED der ⦃ r =>
      ecLoadDer n256 p256PublicKey x962Compress EcdsaKeyPairOf
        (rind.der.decodeSec1Pkcs8 rind.der.prime256v1Oid) der.val r ⦄ := by
  unfold high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA256_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with P256.from_pkcs8_der_spec h hvg der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P256.load_tail_spec h hvg hheld signing d hd (fun signing => .P256Sha256Fixed signing) (fun key => .P256Sha256Fixed key))
    rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact ⟨⟨signing, rfl, hd⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

/-- An ECDSA P-256 key pair loaded from SEC 1: as `p256_ecdsa_from_pkcs8`,
decoded as `decodeSec1` states. -/
theorem p256_ecdsa_from_sec1 (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA256_FIXED der ⦃ r =>
      ecLoadDer n256 p256PublicKey x962Compress EcdsaKeyPairOf
        (rind.der.decodeSec1 rind.der.prime256v1Oid) der.val r ⦄ := by
  unfold high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA256_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with P256.from_sec1_der_spec h hvg der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P256.load_tail_spec h hvg hheld signing d hd (fun signing => .P256Sha256Fixed signing) (fun key => .P256Sha256Fixed key))
    rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact ⟨⟨signing, rfl, hd⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

/-! ## P-384 -/

/-- An ECDSA P-384 key pair loaded from PKCS#8: refused unless its DER
decodes, as `decodeSec1Pkcs8` states, to a key on P-384 whose private key,
read big-endian, is in [1, n), with no public key or its own, and otherwise
a key pair holding that scalar and its public key. -/
theorem p384_ecdsa_from_pkcs8 (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA384_FIXED der ⦃ r =>
      ecLoadDer n384 p384PublicKey x962Compress384 EcdsaKeyPairOf384
        (rind.der.decodeSec1Pkcs8 rind.der.secp384r1Oid) der.val r ⦄ := by
  unfold high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA384_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with P384.from_pkcs8_der_spec h hvg der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P384.load_tail_spec h hvg hheld signing d hd (fun signing => .P384Sha384Fixed signing) (fun key => .P384Sha384Fixed key))
    rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact ⟨⟨signing, rfl, hd⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

/-- An ECDSA P-384 key pair loaded from SEC 1: as `p384_ecdsa_from_pkcs8`,
decoded as `decodeSec1` states. -/
theorem p384_ecdsa_from_sec1 (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA384_FIXED der ⦃ r =>
      ecLoadDer n384 p384PublicKey x962Compress384 EcdsaKeyPairOf384
        (rind.der.decodeSec1 rind.der.secp384r1Oid) der.val r ⦄ := by
  unfold high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA384_FIXED
    high.signature.ecdsa.KeyPair.load
  simp only
  step with P384.from_sec1_der_spec h hvg der as ⟨r, hr⟩
  rcases r with signing | e
  · obtain ⟨d, hd⟩ := ecLoadDer_ok hr
    apply WP.spec_mono (P384.load_tail_spec h hvg hheld signing d hd (fun signing => .P384Sha384Fixed signing) (fun key => .P384Sha384Fixed key))
    rintro r ⟨vk, ep, rfl, hvk, hep, hpk⟩
    refine ecLoadDer_ok_map ?_ hr
    intro d' hd'
    have : d' = d := hd'.1.symm.trans hd.1
    subst this
    exact ⟨⟨signing, rfl, hd⟩, ⟨vk, hvk, rfl⟩, hep, hpk⟩
  · simp only [WP.spec_ok]
    exact ecLoadDer_err_map hr

end rind.x86_64
