module
public import Rind.PanicFree
public import Rind.X86_64.RsaKey
public import Rind.Der.Keys
-- BEGIN rsa_vg
public import Rind.X86_64.Buffer
public import Rind.X86_64.RsaSign
public import Rind.RsaPssHacl
-- END rsa_vg
-- mcu: public import Rind.X86_64.Buffer
-- mcu: public import Rind.X86_64.RsaDer
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# The signature API's RSA keys

What `rsa::PublicKey` and `rsa::KeyPair` load, verify, and sign, over their
translation, `Rind.X86_64.Rsa.Funs`: for RSASSA-PKCS1-v1_5 and RSASSA-PSS with
SHA-256, SHA-384, and SHA-512, any-salt PSS, and the legacy algorithms. Only
the targets whose translation includes the private key share the signing
sections.
-/

namespace rind.x86_64

open rind.x86_64.rsa

/-- A bind that returns ran its first step to a value. -/
theorem bind_eq_ok {α β : Type} {m : Result α} {k : α → Result β} {y : β} (h : Std.bind m k = ok y) :
    ∃ x, m = ok x ∧ k x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k' =>
    have : WP.spec (Std.bind (vis e k') k) (fun _ => True) := by rw [h]; simp [WP.spec_ok]
    rw [bind_vis, WP.spec_vis] at this; exact this.elim
  | div =>
    have : WP.spec (Std.bind div k) (fun _ => True) := by rw [h]; simp [WP.spec_ok]
    rw [bind_div, WP.spec_div] at this; exact this.elim

-- BEGIN lazy DER
/-- `PublicKey::from_key` always returns the key it was given, with nothing
encoded yet. -/
theorem from_key_eq (key : high.rsa.VerifyingKey) :
    ∃ encoding, high.signature.rsa.PublicKey.from_key key = ok (.Ok ⟨key, encoding⟩) := by
  refine ⟨(⟨⟨Array.repeat 1088#usize 0#u8, 0#usize⟩⟩, Std.Array.empty U64), ?_⟩
  simp [high.signature.rsa.PublicKey.from_key, high.signature.Buffer.new,
    rsa.low.generic.wait_once.WaitOnce.new]
-- END lazy DER

/-- What `PublicKey::from_pkcs1` or `PublicKey::from_spki` returns for `der`, whose
modulus and exponent `decode` reads: refused if it does not decode; otherwise
refused only when the exponent takes more than eight bytes or the numbers
fail `KeyOk`, and else the `(n, e)` key, of 1017 to 8192 bits, whose
numbers meet `KeyOk` with the exponent in at most eight bytes, as
`KeyLoad.lean`'s `ecLoadDer` states EC keys' loading. -/
def rsaLoadDer (decode : List U8 → Option (List U8 × List U8)) (der : List U8)
    (r : core.result.Result high.signature.rsa.PublicKey error.Error) : Prop :=
  match decode der with
  | none => ∃ e, r = .Err e
  | some (n, e) =>
    match r with
    | .Ok pk => KeyLoaded pk.key (beNat n) (beNat e) ∧ 1017 ≤ (beNat n).size ∧ (beNat n).size ≤ 8192 ∧
        e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e)
    | .Err _ => ¬ (e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e))

/-- What `VerifyingKey::from_pkcs1_der` or `VerifyingKey::from_spki_der`
returns for `der`, whose modulus and exponent `decode` reads. -/
def rsaKeyLoad (decode : List U8 → Option (List U8 × List U8)) (der : List U8)
    (r : core.result.Result high.rsa.VerifyingKey error.Error) : Prop :=
  match decode der with
  | none => ∃ e, r = .Err e
  | some (n, e) =>
    match r with
    | .Ok key => KeyLoaded key (beNat n) (beNat e) ∧ e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e)
    | .Err _ => ¬ (e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e))

/-- `VerifyingKey::from_spki_der`, in full. -/
theorem rsa_verifying_key_from_spki_der_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.rsa.VerifyingKey.from_spki_der der ⦃ r => rsaKeyLoad rind.der.spkiComponents der.val r ⦄ := by
  unfold high.rsa.VerifyingKey.from_spki_der
  step with new_public_spec h
  unfold high.rsa.spki_components
  step with rind.der.spki_components_spec der as ⟨x, hx⟩
  rcases x with ⟨n, e⟩ | err
  · simp only [componentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step with from_unsigned_spec h hheld n e as ⟨r, hr⟩
    unfold rsaKeyLoad
    rw [hx]
    rcases r <;> exact hr
  · simp [componentsOfDer, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, rsaKeyLoad, hx]

/-- `VerifyingKey::from_pkcs1_der`, in full. -/
theorem rsa_verifying_key_from_pkcs1_der_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.rsa.VerifyingKey.from_pkcs1_der der ⦃ r => rsaKeyLoad rind.der.pkcs1Components der.val r ⦄ := by
  unfold high.rsa.VerifyingKey.from_pkcs1_der
  step with new_public_spec h
  unfold high.rsa.pkcs1_components
  step with rind.der.pkcs1_components_spec der as ⟨x, hx⟩
  rcases x with ⟨n, e⟩ | err
  · simp only [componentsOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step with from_unsigned_spec h hheld n e as ⟨r, hr⟩
    unfold rsaKeyLoad
    rw [hx]
    rcases r <;> exact hr
  · simp [componentsOfDer, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, rsaKeyLoad, hx]

/-- The loaders' common tail: a loaded key, then `k`, which passes an error on
and makes a public key of a loaded one with `from_key`. -/
theorem rsa_public_key_load (h : Runs) {decode : List U8 → Option (List U8 × List U8)} {der : List U8}
    {m : Result (core.result.Result high.rsa.VerifyingKey error.Error)}
    (hm : m ⦃ r => rsaKeyLoad decode der r ⦄)
    (k : core.ops.control_flow.ControlFlow (core.result.Result Never error.Error)
      high.rsa.VerifyingKey → Result (core.result.Result high.signature.rsa.PublicKey error.Error))
    (hok : ∀ key, k (.Continue key) = high.signature.rsa.PublicKey.from_key key)
    (herr : ∀ err, k (.Break (.Err err)) = ok (.Err err)) :
    (do
      let r ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      k cf) ⦃ r => rsaLoadDer decode der r ⦄ := by
  step with hm as ⟨r, hr⟩
  unfold rsaKeyLoad at hr
  unfold rsaLoadDer
  rcases r with key | err
  · rcases hd : decode der with _ | ⟨n, e⟩ <;> simp only [hd] at hr ⊢
    · simp at hr
    obtain ⟨hk, hok'⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hok]
    -- BEGIN lazy DER
    obtain ⟨encoding, he⟩ := from_key_eq key
    simp only [he, WP.spec_ok]
    -- END lazy DER
    -- mcu: unfold high.signature.rsa.PublicKey.from_key
    -- mcu: simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
    -- mcu: apply WP.spec_bind (rsaDer.pkcs1_der_fits h hk hok'.2.2.2.2.2.2)
    -- mcu: rintro ⟨r, _⟩ ⟨s, rfl, -, hs⟩
    -- mcu: simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    -- mcu: apply WP.spec_bind (buffer_from_slice_spec (N := 1088#usize) s hs)
    -- mcu: intro _ _
    -- mcu: refine (WP.spec_ok _).mpr ?_
    have hmin := hk.1.2.2.2.2.2.2.2.1
    have hmax := hk.1.2.2.2.2.2.2.2.2.1
    rw [hk.2.1] at hmin hmax
    exact ⟨hk, hmin, hmax, hok'⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, herr, WP.spec_ok]
    rcases hd : decode der with _ | ⟨n, e⟩ <;> simpa [hd] using hr

/-- `PublicKey::from_spki`, in full: refused unless `der` is RSA
`SubjectPublicKeyInfo` DER, which `spkiComponents` decodes, and otherwise
the `(N, E)` key it holds, refused only when that fails `KeyOk` or `E`
takes more than eight bytes. -/
theorem rsa_signature_from_spki_load_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.signature.rsa.PublicKey.from_spki der ⦃ r => rsaLoadDer rind.der.spkiComponents der.val r ⦄ := by
  unfold high.signature.rsa.PublicKey.from_spki
  refine rsa_public_key_load h (rsa_verifying_key_from_spki_der_spec h hheld der) _ (fun _ => rfl) fun _ => ?_
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- `PublicKey::from_pkcs1`, in full: refused unless `der` is PKCS#1 `RSAPublicKey`
DER, which `pkcs1Components` decodes, and otherwise the `(N, E)` key it
holds, refused only when that fails `KeyOk` or `E` takes more than eight
bytes. -/
theorem rsa_signature_from_pkcs1_load_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.signature.rsa.PublicKey.from_pkcs1 der ⦃ r => rsaLoadDer rind.der.pkcs1Components der.val r ⦄ := by
  unfold high.signature.rsa.PublicKey.from_pkcs1
  refine rsa_public_key_load h (rsa_verifying_key_from_pkcs1_der_spec h hheld der) _ (fun _ => rfl) fun _ => ?_
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem rsa_signature_from_pkcs1_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ()) (der : Slice U8)
    (pk : high.signature.rsa.PublicKey) (hpk : high.signature.rsa.PublicKey.from_pkcs1 der = ok (.Ok pk)) :
    ∃ n e, rind.der.pkcs1Components der.val = some (n, e) ∧ KeyLoaded pk.key (beNat n) (beNat e) ∧
      1017 ≤ (beNat n).size ∧ (beNat n).size ≤ 8192 ∧ e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e) := by
  have hs := rsa_signature_from_pkcs1_load_spec h hheld der
  rw [hpk, WP.spec_ok] at hs
  unfold rsaLoadDer at hs
  rcases hd : rind.der.pkcs1Components der.val with _ | ⟨n, e⟩ <;> simp only [hd] at hs
  · simp at hs
  · exact ⟨n, e, rfl, hs⟩

/-- `PublicKey::from_spki`: a key it returns is the `(N, E)` key of 1017 to
8192 bits whose modulus and exponent `der` holds as RSA
`SubjectPublicKeyInfo` DER, which `spkiComponents` decodes, and meets `KeyOk`
with `E` in at most eight bytes. -/
theorem rsa_signature_from_spki_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ()) (der : Slice U8)
    (pk : high.signature.rsa.PublicKey) (hpk : high.signature.rsa.PublicKey.from_spki der = ok (.Ok pk)) :
    ∃ n e, rind.der.spkiComponents der.val = some (n, e) ∧ KeyLoaded pk.key (beNat n) (beNat e) ∧
      1017 ≤ (beNat n).size ∧ (beNat n).size ≤ 8192 ∧ e.length ≤ 8 ∧ KeyOk (beNat n) (beNat e) := by
  have hs := rsa_signature_from_spki_load_spec h hheld der
  rw [hpk, WP.spec_ok] at hs
  unfold rsaLoadDer at hs
  rcases hd : rind.der.spkiComponents der.val with _ | ⟨n, e⟩ <;> simp only [hd] at hs
  · simp at hs
  · exact ⟨n, e, rfl, hs⟩

/-- `PublicKey::from_components(&PublicKeyComponents { n, e })`, of
components whose bytes are `n` and `e`: a key it returns has the modulus and
exponent they encode, of 1017 to 8192 bits, which meet `KeyOk` with `e` at most
eight bytes. It refuses only a component with a leading zero byte, or a pair
that fails `KeyOk`. -/
theorem rsa_signature_from_components_spec (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    {T : Type} (inst : core.convert.AsRef T (Slice U8)) (c : high.signature.rsa.PublicKeyComponents T)
    (n e : Slice U8) (hn : inst.as_ref c.n = ok n) (he : inst.as_ref c.e = ok e) :
    high.signature.rsa.PublicKey.from_components inst c ⦃ r => match r with
      | .Ok pk => KeyLoaded pk.key (beNat n.val) (beNat e.val) ∧ 1017 ≤ (beNat n.val).size ∧
          (beNat n.val).size ≤ 8192 ∧ e.length ≤ 8 ∧ KeyOk (beNat n.val) (beNat e.val)
      | .Err _ => ¬ (n.val.head? ≠ some 0#u8 ∧ e.val.head? ≠ some 0#u8 ∧ KeyOk (beNat n.val) (beNat e.val)) ⦄ := by
  unfold high.signature.rsa.PublicKey.from_components
  simp only [hn, he, bind_ok]
  step with from_components_spec h hheld n e as ⟨r, hr⟩
  rcases r with key | err
  · obtain ⟨hk, hok⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hmin := hk.1.2.2.2.2.2.2.2.1
    have hmax := hk.1.2.2.2.2.2.2.2.2.1
    rw [hk.2.1] at hmin hmax
    -- BEGIN lazy DER
    obtain ⟨encoding, hf⟩ := from_key_eq key
    simp only [hf, WP.spec_ok]
    -- END lazy DER
    -- mcu: unfold high.signature.rsa.PublicKey.from_key
    -- mcu: simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
    -- mcu: apply WP.spec_bind (rsaDer.pkcs1_der_fits h hk hok.2.2.2.2.2.2)
    -- mcu: rintro ⟨r, _⟩ ⟨s, rfl, -, hs⟩
    -- mcu: simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    -- mcu: apply WP.spec_bind (buffer_from_slice_spec (N := 1088#usize) s hs)
    -- mcu: intro _ _
    -- mcu: refine (WP.spec_ok _).mpr ?_
    exact ⟨hk, hmin, hmax, hok⟩
  · simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] using hr

theorem rsa_signature_from_components_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    {T : Type} (inst : core.convert.AsRef T (Slice U8)) (c : high.signature.rsa.PublicKeyComponents T)
    (n e : Slice U8) (hn : inst.as_ref c.n = ok n) (he : inst.as_ref c.e = ok e) :
    PanicFree (high.signature.rsa.PublicKey.from_components inst c) :=
  .of_spec (rsa_signature_from_components_spec h held inst c n e hn he)

/-- `PublicKey::verify` with a loaded `(N, E)` key refuses it if its modulus
is under the algorithm's floor of `B` bits, and otherwise does what `run`, which
its match on the algorithm picks, does. -/
theorem public_key_verify_spec (pk : high.signature.rsa.PublicKey)
    (algorithm : high.signature.rsa.VerificationAlgorithm) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) {B : Nat} (hB : algorithm.min_bits.val = B)
    (run : Result (core.result.Result Unit error.Error))
    (hrun : ∀ bits, high.rsa.VerifyingKey.modulus_len_bits pk.key = ok bits → ¬ bits < algorithm.min_bits →
      high.signature.rsa.PublicKey.verify pk algorithm message signature = run)
    {P : core.result.Result Unit error.Error → Prop} (hv : B ≤ N.size → run ⦃ P ⦄) :
    high.signature.rsa.PublicKey.verify pk algorithm message signature ⦃ r =>
      if N.size < B then r = .Err (.KeyRejected .RsaModulus) else P r ⦄ := by
  obtain ⟨hinv, hN, -, -⟩ := hk
  have hbits : pk.key.bits.val = N.size := by rw [← hN]; exact hinv.2.2.2.2.2.2.2.2.2.2
  have hl : high.rsa.VerifyingKey.modulus_len_bits pk.key = ok pk.key.bits := by
    simp [high.rsa.VerifyingKey.modulus_len_bits, mid.rsa_pub.RsaPublicKey.modulus_len_bits]
  subst hB
  by_cases hlt : pk.key.bits < algorithm.min_bits
  · have hlt' : N.size < algorithm.min_bits.val := by rw [← hbits]; exact hlt
    unfold high.signature.rsa.PublicKey.verify
    simp only [hl, hlt, hlt', bind_ok, ↓reduceIte, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, WP.spec_ok]
  · have hge : ¬ N.size < algorithm.min_bits.val := by rw [← hbits]; exact hlt
    rw [hrun _ hl hlt]
    simpa only [hge, ↓reduceIte] using hv (by omega)

/-- The match in `PublicKey::verify`, for an algorithm above its floor. -/
local macro "verify_runs" : tactic =>
  `(tactic| (intro bits hb hlt; simp_all [high.signature.rsa.PublicKey.verify, global_simps]))

/-- `PublicKey::verify(&verify::PKCS1_SHA256, ..)` with a loaded `(N, E)`
key: refused if the modulus is under 2048 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-256, over Montgomery products at its
width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pkcs1_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pkcs1_sha256 pk.key signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pkcs1_sha256_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PSS_SHA256, ..)` with a loaded `(N, E)` key:
refused if the modulus is under 2048 bits, and otherwise RSASSA-PSS-VERIFY
with SHA-256, MGF1 with SHA-256, and a 32-byte salt, over Montgomery
products at its width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pss_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) (some 32)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pss_sha256 pk.key (some .Hash) signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  have := verify_pss_sha256_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma (some .Hash)
    signature message hm /- armv7: hm32 -/
  simpa [pssSaltLen] using this

/-- `PublicKey::verify(&verify::PSS_SHA256_ANY_SALT, ..)` with a loaded `(N,
E)` key: as `rsa_pss_sha256_verify_spec`, for a salt of any length. -/
theorem rsa_pss_sha256_any_salt_verify_spec (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256_ANY_SALT message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) none) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pss_sha256 pk.key none signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pss_sha256_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma none
    signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PSS_SHA384_ANY_SALT, ..)` with a loaded `(N,
E)` key: refused if the modulus is under 2048 bits, and otherwise
RSASSA-PSS-VERIFY with SHA-384, MGF1 with SHA-384, and a salt of any length. -/
theorem rsa_pss_sha384_any_salt_verify_spec (h : Runs) (hs : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384_ANY_SALT message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha384Bytes 48 (bv message.val) (bv signature.val) none) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pss_sha384 pk.key none signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pss_sha384_spec h hs pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma none
    signature message hm /- armv7: hm32 -/

/-- As `rsa_pss_sha384_any_salt_verify_spec`, with SHA-512. -/
theorem rsa_pss_sha512_any_salt_verify_spec (h : Runs) (hs : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512_ANY_SALT message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha512Bytes 64 (bv message.val) (bv signature.val) none) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pss_sha512 pk.key none signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pss_sha512_spec h hs pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma none
    signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify` for a SHA-1 algorithm, `verify::legacy::PKCS1_SHA1` or
`PKCS1_1024_SHA1`, with a loaded `(N, E)` key: refused if the modulus is under
the algorithm's floor, and otherwise RSASSA-PKCS1-V1_5-VERIFY with SHA-1. -/
theorem rsa_pkcs1_sha1_verify_spec (h : Runs) (hb : Sha1Blocks)
    (algorithm : high.signature.rsa.VerificationAlgorithm) (ha : algorithm.verification = .Pkcs1Sha1)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk algorithm message signature ⦃ r =>
      if N.size < algorithm.min_bits.val then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha1.hash digestInfoSha1 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature rfl
    (high.rsa.VerifyingKey.verify_pkcs1_sha1 pk.key signature message)
    (by intro bits hb hlt; simp_all [high.signature.rsa.PublicKey.verify]) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pkcs1_sha1_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::legacy::PKCS1_1024_SHA256, ..)`: as
`rsa_pkcs1_sha256_verify_spec`, with a floor of 1024 bits. -/
theorem rsa_pkcs1_1024_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 message signature ⦃ r =>
      if N.size < 1024 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pkcs1_sha256 pk.key signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pkcs1_sha256_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::legacy::PKCS1_1024_SHA512, ..)` with a loaded
`(N, E)` key: refused if the modulus is under 1024 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-512. -/
theorem rsa_pkcs1_1024_sha512_verify_spec (h : Runs) (hs : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA512 message signature ⦃ r =>
      if N.size < 1024 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha512Bytes digestInfoSha512 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pkcs1_sha512 pk.key signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pkcs1_sha512_spec h hs pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::legacy::PKCS1_3072_SHA384, ..)` with a loaded
`(N, E)` key: refused if the modulus is under 3072 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-384. -/
theorem rsa_pkcs1_3072_sha384_verify_spec (h : Runs) (hs : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_3072_SHA384 message signature ⦃ r =>
      if N.size < 3072 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha384Bytes digestInfoSha384 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pkcs1_sha384 pk.key signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pkcs1_sha384_spec h hs pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PKCS1_SHA384, ..)` with a loaded `(N, E)`
key: refused if the modulus is under 2048 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-384, over Montgomery products at its
width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pkcs1_sha384_verify_spec (h : Runs) (hb : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA384 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha384Bytes digestInfoSha384 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pkcs1_sha384 pk.key signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pkcs1_sha384_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PSS_SHA384, ..)` with a loaded `(N, E)` key:
refused if the modulus is under 2048 bits, and otherwise RSASSA-PSS-VERIFY
with SHA-384, MGF1 with SHA-384, and a 48-byte salt, over Montgomery
products at its width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pss_sha384_verify_spec (h : Runs) (hb : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha384Bytes 48 (bv message.val) (bv signature.val) (some 48)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pss_sha384 pk.key (some .Hash) signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  have := verify_pss_sha384_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma (some .Hash)
    signature message hm /- armv7: hm32 -/
  simpa [pssSaltLen] using this

/-- `PublicKey::verify(&verify::PKCS1_SHA512, ..)` with a loaded `(N, E)`
key: refused if the modulus is under 2048 bits, and otherwise
RSASSA-PKCS1-V1_5-VERIFY with SHA-512, over Montgomery products at its
width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pkcs1_sha512_verify_spec (h : Runs) (hb : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA512 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha512Bytes digestInfoSha512 (bv message.val)
        (bv signature.val)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pkcs1_sha512 pk.key signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  exact verify_pkcs1_sha512_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma signature message hm /- armv7: hm32 -/

/-- `PublicKey::verify(&verify::PSS_SHA512, ..)` with a loaded `(N, E)` key:
refused if the modulus is under 2048 bits, and otherwise RSASSA-PSS-VERIFY
with SHA-512, MGF1 with SHA-512, and a 64-byte salt, over Montgomery
products at its width, on any CPU whose check for AVX-512 IFMA returns. -/
theorem rsa_pss_sha512_verify_spec (h : Runs) (hb : RunsSha512) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hP : MontProducts ((N.size + 63) / 64)) (hifma : IfmaCheckReturns)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha512Bytes 64 (bv message.val) (bv signature.val) (some 64)) ⦄ := by
  refine public_key_verify_spec pk _ N E hk message signature (by simp [global_simps])
    (high.rsa.VerifyingKey.verify_pss_sha512 pk.key (some .Hash) signature message) (by verify_runs) fun _ => ?_
  obtain ⟨hinv, hN, hE, hused⟩ := hk
  rw [← hN, ← hE]
  have := verify_pss_sha512_spec h hb pk.key hinv (by rw [hused, ← hN]; exact hN ▸ hP) hifma (some .Hash)
    signature message hm /- armv7: hm32 -/
  simpa [pssSaltLen] using this

-- BEGIN x86_64
/-- A 2048-bit modulus fills 32 words. Its Montgomery products run
s2n-bignum's Karatsuba routines on a CPU with BMI2 and ADX and `bn_mul4x_mont`
and `bn_sqr8x_mont` on one without, so they never reach `bn_mulx4x_mont`, for
which alone `mont_products` takes `LinuxBuild`. -/
theorem rsa2048_mont_products (o : Option low.x86_64.cpu.HaveBmi2Adx)
    (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o) (N : Nat) (hN : N.size = 2048) :
    MontProducts ((N.size + 63) / 64) := by
  rw [hN]
  cases o with
  | none => exact mont_products none hcheck (by simp)
  | some t => exact karatsuba_products (some t) hcheck rfl (Or.inr rfl)

/-- RSA-2048 verification with `verify::PKCS1_SHA256`:
`rsa_pkcs1_sha256_verify_spec` with its products proven, on every CPU. -/
theorem rsa2048_pkcs1_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (hifma : IfmaCheckReturns)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size = 2048)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature ⦃ r =>
      r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val) ⦄ := by
  obtain ⟨-, -, ⟨o, ho⟩, -⟩ := id h
  apply WP.spec_mono (rsa_pkcs1_sha256_verify_spec h hb pk N E hk (rsa2048_mont_products o ho N hN) hifma
    message signature hm)
  intro r hr
  rwa [ite_eq_right (by omega)] at hr

/-- RSA-2048 verification with `verify::PSS_SHA256`:
`rsa_pss_sha256_verify_spec` with its products proven, on every CPU. -/
theorem rsa2048_pss_sha256_verify_spec (h : Runs) (hb : Sha256Blocks) (hifma : IfmaCheckReturns)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size = 2048)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature ⦃ r =>
      r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) (some 32) ⦄ := by
  obtain ⟨-, -, ⟨o, ho⟩, -⟩ := id h
  apply WP.spec_mono (rsa_pss_sha256_verify_spec h hb pk N E hk (rsa2048_mont_products o ho N hN) hifma
    message signature hm)
  intro r hr
  rwa [ite_eq_right (by omega)] at hr
-- END x86_64

-- BEGIN rsa_vg
/-! ## Key pairs -/

/-- The Rust hash an algorithm names. -/
def RsaHash.id : RsaHash → high.signature.HashId
  | .sha256 => .Sha256
  | .sha384 => .Sha384
  | .sha512 => .Sha512

/-- The PKCS#1 v1.5 signing algorithm with this hash. -/
def RsaHash.pkcs1Algorithm (a : RsaHash) : high.signature.rsa.SigningAlgorithm := ⟨⟨.Pkcs1, a.id⟩⟩

/-- The PSS signing algorithm with this hash and a salt as long as its output. -/
def RsaHash.pssAlgorithm (a : RsaHash) : high.signature.rsa.SigningAlgorithm := ⟨⟨.Pss .Hash, a.id⟩⟩

/-- `KeyPair::sign` runs the algorithm's `sign` on the first `k` bytes of its
buffer, `k` the modulus's length, and returns what that wrote. -/
theorem key_pair_sign_of (h : Runs) (kp : high.signature.rsa.KeyPair) (hinv : PubKeyInv kp.key.public)
    (algorithm : high.signature.rsa.SigningAlgorithm) (message : Slice U8)
    (sign : Slice U8 → Result (core.result.Result (Slice U8) error.Error × Slice U8))
    (hsign : high.signature.rsa.KeyPair.sign kp algorithm message = (do
      let i ← high.rsa.SigningKey.modulus_len_bytes kp.key
      let (o, _) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.repeat 1024#usize 0#u8).to_slice { «end» := i }
      match o with
      | none => ok (.Err .WrongLength)
      | some output => do
        let (r, _) ← sign output
        match r with
        | .Err e => ok (.Err e)
        | .Ok signature => do
          let buffer ← high.signature.Buffer.from_slice 1024#usize signature
          ok (.Ok buffer)))
    (P : core.result.Result (Slice U8) error.Error → Prop)
    (hs : ∀ out : Slice U8, out.length = octetLen (keyN kp.key) →
      sign out ⦃ r sig' =>
        P r ∧ ∀ s, r = .Ok s → sig'.length = out.length ∧ sig'.val.take s.length = s.val ⦄) :
    high.signature.rsa.KeyPair.sign kp algorithm message ⦃ r =>
      (∀ sig, r = .Ok sig → ∃ s, P (.Ok s) ∧
        high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b => b.val = s.val ⦄) ∧
      ∀ e, r = .Err e → P (.Err e) ⦄ := by
  rw [hsign]
  step with signing_modulus_len_bytes_spec h kp.key hinv as ⟨k, hk⟩
  obtain ⟨-, -, -, -, -, -, -, -, hs2, -⟩ := hinv
  have hk1024 : k.val ≤ 1024 := by rw [hk, octetLen]; unfold keyN; omega
  have hzl : (Array.repeat 1024#usize 0#u8).to_slice.length = 1024 := by
    simp only [Slice.length, Array.val_to_slice]; exact (Array.repeat 1024#usize 0#u8).property
  have hle : k ≤ (Array.repeat 1024#usize 0#u8).to_slice.length := by rw [hzl]; exact hk1024
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, hle,
    ↓reduceIte, bind_ok]
  set Z := (Array.repeat 1024#usize 0#u8).to_slice with hZ
  have hZL : Z.val.length = 1024 := hzl
  have hXl : (List.slice 0 k.val Z.val).length = k.val := by
    rw [List.slice_zero_j, List.length_take]; omega
  apply WP.spec_bind (hs (Slice.from (List.slice 0 k.val Z.val) (by scalar_tac)) (by
    simp only [Slice.length, Slice.from_val]; rw [hXl, hk]))
  rintro ⟨r, sig'⟩ ⟨hP, hok⟩
  rcases r with sv | e
  · obtain ⟨hl, ht⟩ := hok sv rfl
    have hsvl : sv.length ≤ 1024 := by
      have h := congrArg List.length ht
      rw [List.length_take] at h
      simp only [Slice.length, Slice.from_val] at hl h ⊢
      omega
    apply WP.spec_bind (buffer_from_slice_spec (N := 1024#usize) sv hsvl)
    intro buffer hb
    simp only [WP.spec_ok]
    refine ⟨fun sig hsig => ⟨sv, hP, ?_⟩, fun e h => nomatch h⟩
    cases hsig
    exact hb
  · refine (WP.spec_ok _).mpr ⟨fun sig h => (nomatch h), fun e' h => ?_⟩
    cases h
    exact hP

/-- What `KeyPair::sign`'s match on a PKCS#1 v1.5 algorithm runs. -/
theorem sign_pkcs1_eq (kp : high.signature.rsa.KeyPair) (a : RsaHash) (message : Slice U8) :
    high.signature.rsa.KeyPair.sign kp a.pkcs1Algorithm message = (do
      let i ← high.rsa.SigningKey.modulus_len_bytes kp.key
      let (o, _) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.repeat 1024#usize 0#u8).to_slice { «end» := i }
      match o with
      | none => ok (.Err .WrongLength)
      | some output => do
        let (r, _) ← a.pkcs1 kp.key output message
        match r with
        | .Err e => ok (.Err e)
        | .Ok signature => do
          let buffer ← high.signature.Buffer.from_slice 1024#usize signature
          ok (.Ok buffer)) := by
  unfold high.signature.rsa.KeyPair.sign
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
  congr 1; funext i
  congr 1; funext ⟨o, _⟩
  rcases o with _ | output
  · rfl
  · cases a <;>
    · simp only [RsaHash.pkcs1Algorithm, RsaHash.id, RsaHash.pkcs1, uncurry_apply_pair]
      congr 1; funext ⟨r, _⟩
      rcases r with v | e <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

/-- What `KeyPair::sign`'s match on a PSS algorithm runs. -/
theorem sign_pss_eq (kp : high.signature.rsa.KeyPair) (a : RsaHash) (message : Slice U8) :
    high.signature.rsa.KeyPair.sign kp a.pssAlgorithm message = (do
      let i ← high.rsa.SigningKey.modulus_len_bytes kp.key
      let (o, _) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.repeat 1024#usize 0#u8).to_slice { «end» := i }
      match o with
      | none => ok (.Err .WrongLength)
      | some output => do
        let (r, _) ← a.pss kp.key .Hash output message
        match r with
        | .Err e => ok (.Err e)
        | .Ok signature => do
          let buffer ← high.signature.Buffer.from_slice 1024#usize signature
          ok (.Ok buffer)) := by
  unfold high.signature.rsa.KeyPair.sign
  simp only [lift, bind_ok, Array.to_slice_mut, uncurry_apply_pair]
  congr 1; funext i
  congr 1; funext ⟨o, _⟩
  rcases o with _ | output
  · rfl
  · cases a <;>
    · simp only [RsaHash.pssAlgorithm, RsaHash.id, RsaHash.pss, uncurry_apply_pair]
      congr 1; funext ⟨r, _⟩
      rcases r with v | e <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]

/-- A private key and its public key, holding the two-prime RSA private key `(n, e, d, p, q, dP, dQ,
qInv)`, which meets RFC 8017's relations but for the primes' primality, with
the values `RsaPrivateKey::new` computes from it, working at the wider
prime's width, its own public key and a modulus of at least 2047 bits
as required by `PrivKeyOk.nMin`. -/
def RsaKeysOf (key : high.rsa.SigningKey) (pk : high.rsa.VerifyingKey) (N E D P Q DP DQ QINV : Nat) : Prop :=
  PrivKeyInv key ∧ pk = key.public ∧ KeyLoaded pk N E ∧
    wordsNat (lowWords key.d key.d.used) = D ∧
    wordsNat (lowWords key.p key.p.used) = P ∧
    wordsNat (lowWords key.q key.p.used) = Q ∧
    wordsNat (lowWords key.dp key.dp.used) = DP ∧
    wordsNat (lowWords key.dq key.dq.used) = DQ ∧
    wordsNat (lowWords key.iqmp key.p.used) = QINV ∧
    key.p.used.val = keyWords P Q ∧
    CrtRelations N P Q D DP DQ QINV E ∧ 2047 ≤ N.size

/-- `RsaKeysOf` for a signing key pair. -/
abbrev RsaKeyPairOf (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat) : Prop :=
  RsaKeysOf kp.key kp.public.key N E D P Q DP DQ QINV

/-- PKCS#1 v1.5 signing and the exact CRT fault condition, for any key the
loader accepts, whose factors it does not test for primality. -/
def Pkcs1Signed (a : RsaHash) (N E P Q DP DQ QINV : Nat) (message : Slice U8)
    (r : core.result.Result high.signature.rsa.Signature error.Error) : Prop :=
  (∀ sig, r = .Ok sig → (∃ EM, emsaPkcs1v15Encode a.hash a.info (bv message.val)
      (octetLen N) = some EM ∧ rsasp1Crt P Q DP DQ QINV (os2ip EM) ^ E % N = os2ip EM) ∧
    high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
    rsassaPkcs1v15Sign N P Q DP DQ QINV a.hash a.info (bv message.val) = some (bv b.val) ⦄) ∧
  ∀ e, r = .Err e → e = .Fault ∧ ∃ EM, emsaPkcs1v15Encode a.hash a.info (bv message.val)
    (octetLen N) = some EM ∧ rsasp1Crt P Q DP DQ QINV (os2ip EM) ^ E % N ≠ os2ip EM

/-- The signature API implements RSASSA-PKCS1-v1_5 with each SHA-2 signing static. -/
theorem rsa_pkcs1_sign_spec (h : Runs) (a : RsaHash) (hb : a.Pkcs1Spec)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     /- armv7: (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) -/ (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.KeyPair.sign kp a.pkcs1Algorithm message ⦃ r =>
      Pkcs1Signed a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨hinv, hpub, hkl, hD, hP, hQ, hDP, hDQ, hQI, hpw, hrel, hmin⟩ := hkp
  obtain ⟨-, hN, hE, hused⟩ := hkl
  rw [hpub] at hN hE hused
  have hkN : keyN kp.key = N := hN
  have hkey : ∀ c, keyRsasp1 kp.key c = rsasp1Crt P Q DP DQ QINV c := by
    intro c; unfold keyRsasp1; rw [hP, hQ, hDP, hDQ, hQI]
  have hs := key_pair_sign_of h kp hinv.1 a.pkcs1Algorithm message
    (fun out => a.pkcs1 kp.key out message) (sign_pkcs1_eq kp a message)
    (fun r => ∃ EM : List U8, emsaPkcs1v15Encode a.hash a.info (bv message.val)
      (octetLen (keyN kp.key)) = some (bv EM) ∧ SignedAs kp.key EM r)
    (fun out hout => by
-- BEGIN x86_64
      apply WP.spec_mono (sign_pkcs1_sha2_spec h a hb adx hadx hifma kp.key hinv (by rw [hused]; exact hPn)
        (by rw [hpw]; exact hcrt) out message hm (by omega))
-- END x86_64
-- aarch64:       apply WP.spec_mono (sign_pkcs1_sha2_spec h a hb /- armv7: hc -/ kp.key hinv hcrt out message hm /- armv7: hm32 -/ (by omega))
      rintro ⟨r, sig'⟩ hr
      obtain ⟨EM, hEM, hSA, hok⟩ := hr
      exact ⟨⟨EM, hEM, hSA⟩, hok⟩)
  apply WP.spec_mono hs
  rintro r ⟨hok, herr⟩
  refine ⟨fun sig hsig => ?_, fun e he => ?_⟩
  · obtain ⟨s, ⟨EM, hEM, hSA⟩, has⟩ := hok sig hsig
    simp only [SignedAs] at hSA
    obtain ⟨hSA, hchk⟩ := hSA
    refine ⟨⟨bv EM, by rw [← hkN]; exact hEM, ?_⟩, ?_⟩
    · rw [os2ip_bv, ← hkey, ← hkN, ← hE]
      exact hchk
    apply WP.spec_mono has
    intro b hb
    unfold rsassaPkcs1v15Sign
    rw [← hkN, hEM, Option.bind_some, os2ip_bv, ← hkey, hb]
    exact hSA
  · obtain ⟨EM, hEM, hSA⟩ := herr e he
    simp only [SignedAs] at hSA
    obtain ⟨rfl, hne⟩ := hSA
    refine ⟨rfl, bv EM, by rw [← hkN]; exact hEM, ?_⟩
    rw [os2ip_bv, ← hkey, ← hkN, ← hE]
    exact hne

/-- PSS signing with a digest-length salt, including RNG and CRT errors, for
any key the loader accepts, whose factors it does not test for primality. -/
def PssSigned (a : RsaHash) (N E P Q DP DQ QINV : Nat) (message : Slice U8)
    (r : core.result.Result high.signature.rsa.Signature error.Error) : Prop :=
  (∀ sig, r = .Ok sig → ∃ salt : List U8, salt.length = a.len.val ∧
    (∃ EM, emsaPssEncode a.hash a.len.val (bv message.val) (bv salt) (N.size - 1) = some EM ∧
      rsasp1Crt P Q DP DQ QINV (os2ip EM) ^ E % N = os2ip EM) ∧
    high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
      rsassaPssSign N P Q DP DQ QINV a.hash a.len.val (bv message.val) (bv salt) = some (bv b.val) ⦄) ∧
  ∀ e, r = .Err e → e = .RngFailed ∨ e = .Fault ∧ ∃ salt : List U8, salt.length = a.len.val ∧
    ∃ EM, emsaPssEncode a.hash a.len.val (bv message.val) (bv salt) (N.size - 1) = some EM ∧
      rsasp1Crt P Q DP DQ QINV (os2ip EM) ^ E % N ≠ os2ip EM

/-- The signature API implements RSASSA-PSS with each SHA-2 signing static. -/
theorem rsa_pss_sign_spec (h : Runs) (a : RsaHash) (hb : a.PssSpec) (hfill : getrandom.Returns a.len)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     /- armv7: (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) -/ (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.KeyPair.sign kp a.pssAlgorithm message ⦃ r =>
      PssSigned a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨hinv, hpub, hkl, hD, hP, hQ, hDP, hDQ, hQI, hpw, hrel, hmin⟩ := hkp
  have hlen : a.len.val ≤ 64 := by
    obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := hb
    exact hs.out.2.1
  obtain ⟨-, hN, hE, hused⟩ := hkl
  rw [hpub] at hN hE hused
  have hkN : keyN kp.key = N := hN
  have hkey : ∀ c, keyRsasp1 kp.key c = rsasp1Crt P Q DP DQ QINV c := by
    intro c; unfold keyRsasp1; rw [hP, hQ, hDP, hDQ, hQI]
  have hsalt : pssSaltLen (((keyN kp.key).size - 1 + 7) / 8) a.len.val .Hash = a.len.val := rfl
  have hs := key_pair_sign_of h kp hinv.1 a.pssAlgorithm message
    (fun out => a.pss kp.key .Hash out message) (sign_pss_eq kp a message)
    (fun r => (∃ e, r = .Err e ∧ e = .RngFailed) ∨ ∃ salt : List U8, salt.length = a.len.val ∧
      ∃ EM : List U8, emsaPssEncode a.hash a.len.val (bv message.val) (bv salt) ((keyN kp.key).size - 1) =
        some (bv EM) ∧ SignedAs kp.key EM r)
    (fun out hout => by
-- BEGIN x86_64
      apply WP.spec_mono (sign_pss_sha2_spec h a hb hfill adx hadx hifma kp.key hinv (by rw [hused]; exact hPn)
        (by rw [hpw]; exact hcrt) .Hash out message hm (by omega) rfl)
-- END x86_64
-- aarch64:       apply WP.spec_mono (sign_pss_sha2_spec h a hb hfill /- armv7: hc -/ kp.key hinv hcrt .Hash out message hm /- armv7: hm32 -/ (by omega) rfl)
      rintro ⟨r, sig'⟩ hr
      rw [hsalt] at hr
      rcases hr with ⟨e, he, hrng | ⟨-, hlt⟩⟩ | ⟨salt, hsl, EM, hEM, hSA, hok⟩
      · exact ⟨Or.inl ⟨e, he, hrng⟩, fun s h => by rw [he] at h; exact (nomatch h)⟩
      · exfalso; rw [hkN] at hlt; omega
      · exact ⟨Or.inr ⟨salt, hsl, EM, hEM, hSA⟩, hok⟩)
  apply WP.spec_mono hs
  rintro r ⟨hok, herr⟩
  refine ⟨fun sig hsig => ?_, fun e he => ?_⟩
  · obtain ⟨s, hPs, has⟩ := hok sig hsig
    rcases hPs with ⟨e, he, -⟩ | ⟨salt, hsl, EM, hEM, hSA⟩
    · cases he
    simp only [SignedAs] at hSA
    obtain ⟨hSA, hchk⟩ := hSA
    refine ⟨salt, hsl, ⟨bv EM, by rw [← hkN]; exact hEM, ?_⟩, ?_⟩
    · rw [os2ip_bv, ← hkey, ← hkN, ← hE]
      exact hchk
    apply WP.spec_mono has
    intro b hb
    unfold rsassaPssSign
    rw [← hkN, hEM, Option.bind_some, os2ip_bv, ← hkey, hb]
    exact hSA
  · rcases herr e he with ⟨e', he', hrng⟩ | ⟨salt, hsl, EM, hEM, hSA⟩
    · cases he'; exact Or.inl hrng
    · simp only [SignedAs] at hSA
      obtain ⟨rfl, hne⟩ := hSA
      refine Or.inr ⟨rfl, salt, hsl, bv EM, by rw [← hkN]; exact hEM, ?_⟩
      rw [os2ip_bv, ← hkey, ← hkN, ← hE]
      exact hne

/-! The signing constants are these algorithms. -/

theorem sign_pkcs1_sha256 :
    high.signature.rsa.sign.PKCS1_SHA256 = RsaHash.sha256.pkcs1Algorithm := by
  simp [global_simps, RsaHash.pkcs1Algorithm, RsaHash.id]

theorem sign_pkcs1_sha384 :
    high.signature.rsa.sign.PKCS1_SHA384 = RsaHash.sha384.pkcs1Algorithm := by
  simp [global_simps, RsaHash.pkcs1Algorithm, RsaHash.id]

theorem sign_pkcs1_sha512 :
    high.signature.rsa.sign.PKCS1_SHA512 = RsaHash.sha512.pkcs1Algorithm := by
  simp [global_simps, RsaHash.pkcs1Algorithm, RsaHash.id]

theorem sign_pss_sha256 :
    high.signature.rsa.sign.PSS_SHA256 = RsaHash.sha256.pssAlgorithm := by
  simp [global_simps, RsaHash.pssAlgorithm, RsaHash.id]

theorem sign_pss_sha384 :
    high.signature.rsa.sign.PSS_SHA384 = RsaHash.sha384.pssAlgorithm := by
  simp [global_simps, RsaHash.pssAlgorithm, RsaHash.id]

theorem sign_pss_sha512 :
    high.signature.rsa.sign.PSS_SHA512 = RsaHash.sha512.pssAlgorithm := by
  simp [global_simps, RsaHash.pssAlgorithm, RsaHash.id]

/-- HACL*'s name for the hash. -/
def RsaHash.haclAlg : RsaHash → hacl.HashAlg
  | .sha256 => .SHA2_256
  | .sha384 => .SHA2_384
  | .sha512 => .SHA2_512

/-- PKCS#1 v1.5 signing with a valid key: always a signature, never a fault,
and RSASP1 is `m^d mod n`, the first form RFC 8017 gives the private key. -/
def Pkcs1SignedValid (a : RsaHash) (N D : Nat) (message : Slice U8)
    (r : core.result.Result high.signature.rsa.Signature error.Error) : Prop :=
  ∃ sig, r = .Ok sig ∧ high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
    ∃ EM, emsaPkcs1v15Encode a.hash a.info (bv message.val) (octetLen N) = some EM ∧
      i2osp (os2ip EM ^ D % N) (octetLen N) = some (bv b.val) ⦄

/-- PSS signing with a valid key: HACL*'s `rsapss_sign` under `(n, e, d)`,
with a digest-length salt, unless the salt's draw fails. -/
def PssSignedValid (a : RsaHash) (N E D : Nat) (message : Slice U8)
    (r : core.result.Result high.signature.rsa.Signature error.Error) : Prop :=
  r = .Err .RngFailed ∨ ∃ (sig : high.signature.rsa.Signature) (salt : List U8)
      (skey : hacl.RsapssSkey N.size), r = .Ok sig ∧ salt.length = a.len.val ∧
    skey.pkey.n = N ∧ skey.pkey.e = E ∧ skey.d = D ∧
    high.signature.rsa.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig ⦃ b =>
      hacl.rsapssSign (fun _ => a.hash) a.haclAlg N.size skey a.len.val (bv salt) message.length
        (bv message.val) = some (bv b.val) ⦄

/-- A loaded key pair's components meet RFC 8017's relations. -/
theorem RsaKeysOf.crt {key : high.rsa.SigningKey} {pk : high.rsa.VerifyingKey} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeysOf key pk N E D P Q DP DQ QINV) : CrtRelations N P Q D DP DQ QINV E :=
  hkp.2.2.2.2.2.2.2.2.2.2.1

/-- For prime factors the loader's CRT relations make PKCS#1 v1.5 signing
RSASP1 with `d`, and rule its fault out. -/
theorem RsaKeyPairOf.pkcs1_valid {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hP : P.Prime) (hQ : Q.Prime) {a : RsaHash}
    {message : Slice U8} {x : Result (core.result.Result high.signature.rsa.Signature error.Error)}
    (h : x ⦃ r => Pkcs1Signed a N E P Q DP DQ QINV message r ⦄) :
    x ⦃ r => Pkcs1SignedValid a N D message r ⦄ := by
  have hrel := hkp.crt
  have hN : 0 < N := by have := hrel.odd hP hQ; omega
  apply WP.spec_mono h
  rintro (sig | e) ⟨hok, herr⟩
  · obtain ⟨⟨EM, hEM, -⟩, hs⟩ := hok sig rfl
    refine ⟨sig, rfl, WP.spec_mono hs fun b hb => ⟨EM, hEM, ?_⟩⟩
    rwa [rsassaPkcs1v15Sign, hEM, Option.bind_some, hrel.rsasp1Crt_eq hP hQ] at hb
  · obtain ⟨-, EM, hEM, hne⟩ := herr e rfl
    exact absurd (hrel.rsasp1Crt_pow hP hQ (emsaPkcs1v15Encode_lt _ _ _ N hN EM hEM)) hne

/-- For prime factors the loader's CRT relations make PSS signing HACL*'s,
and rule its fault out. -/
theorem RsaKeyPairOf.pss_valid {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hP : P.Prime) (hQ : Q.Prime) {a : RsaHash}
    (ha : a.PssSpec) {message : Slice U8} (hm : message.length ≤ maxInput)
    {x : Result (core.result.Result high.signature.rsa.Signature error.Error)}
    (h : x ⦃ r => PssSigned a N E P Q DP DQ QINV message r ⦄) :
    x ⦃ r => PssSignedValid a N E D message r ⦄ := by
  have hrel := hkp.crt
  have hN : 0 < N := by have := hrel.odd hP hQ; omega
  have hH : ∀ m, (a.hash m).length = a.len.val := by
    obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := ha
    exact hs.out.2.2.2.2
  have hlen : hacl.hashLength a.haclAlg = a.len.val := by cases a <;> rfl
  apply WP.spec_mono h
  rintro (sig | e) ⟨hok, herr⟩
  · obtain ⟨salt, hsalt, -, hs⟩ := hok sig rfl
    obtain ⟨skey, hn, he, hd⟩ := hrel.hacl_skey hP hQ
    refine .inr ⟨sig, salt, skey, rfl, hsalt, hn, he, hd, WP.spec_mono hs fun b hb => ?_⟩
    have hsign := hacl_rsapssSign (fun _ => a.hash) a.haclAlg (by cases a <;> rfl)
      (fun m => by rw [hlen]; exact hH m) N.size skey P Q DP DQ QINV (by rw [hn, he, hd]; exact hrel)
      hP hQ a.len.val (bv salt) (by rw [bv_length, hsalt]) (bv message.val)
    have hbound : message.val.length ≤ 2 ^ 61 - 1 := hm.trans (by unfold maxInput; scalar_tac)
    rw [bv_length, hn, hlen, if_pos] at hsign
    · exact hsign.trans hb
    · cases a <;>
        simp [RsaHash.len, RsaHash.haclAlg, hacl.maxSizeT, hacl.lessThanMaxInputLength,
          hacl.maxInputLength] <;> omega
  · rcases herr e rfl with rfl | ⟨-, salt, hsalt, EM, hEM, hne⟩
    · exact .inl rfl
    · have hlt := (emsaPssEncode_lt a.hash _ (by cases a <;> decide) hH _ _ _ _ hEM).2
      exact absurd (hrel.rsasp1Crt_pow hP hQ (hlt.trans_le (two_pow_size_le _ hN))) hne

/-- A 2048-bit modulus fills 32 words, and primes of at most 1024 bits whose
product it is fill 16: each has exactly 1024 bits. -/
theorem rsa2048_widths (N P Q : Nat) (hn : N = P * Q) (hN : N.size = 2048) (hP : P.size ≤ 1024)
    (hQ : Q.size ≤ 1024) : (N.size + 63) / 64 = 32 ∧ keyWords P Q = 16 := by
  have hlt : N < 2 ^ (P.size + Q.size) := by
    rw [hn, pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self P) (Nat.lt_size_self Q)
  have := (Nat.size_le).mpr hlt
  unfold keyWords
  omega

/-- Primes of at most 2048 bits whose product has 4096 bits fill 32 words. -/
theorem rsa4096_key_words (N P Q : Nat) (hn : N = P * Q) (hN : N.size = 4096) (hP : P.size ≤ 2048)
    (hQ : Q.size ≤ 2048) : keyWords P Q = 32 := by
  have hlt : N < 2 ^ (P.size + Q.size) := by
    rw [hn, pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self P) (Nat.lt_size_self Q)
  have := Nat.size_le.mpr hlt
  unfold keyWords
  omega

/-- RSA signing with `sign::PKCS1_SHA256`. -/
theorem rsa_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     /- armv7: (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) -/ (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ := by
  rw [sign_pkcs1_sha256]
  exact
-- BEGIN x86_64
  hkp.pkcs1_valid hPp hQp
    (rsa_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pkcs1_valid hPp hQp
-- aarch64:     (rsa_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) /- armv7: hc -/ kp N E D P Q DP DQ QINV hkp hcrt message hm /- armv7: hm32 -/)

/-- RSA signing with `sign::PKCS1_SHA384`. -/
theorem rsa_pkcs1_sha384_sign_spec (h : Runs) (hb : RunsSha512)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     /- armv7: (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) -/ (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA384 message ⦃ r =>
      Pkcs1SignedValid .sha384 N D message r ⦄ := by
  rw [sign_pkcs1_sha384]
  exact
-- BEGIN x86_64
  hkp.pkcs1_valid hPp hQp
    (rsa_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pkcs1_valid hPp hQp
-- aarch64:     (rsa_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) /- armv7: hc -/ kp N E D P Q DP DQ QINV hkp hcrt message hm /- armv7: hm32 -/)

/-- RSA signing with `sign::PKCS1_SHA512`. -/
theorem rsa_pkcs1_sha512_sign_spec (h : Runs) (hb : RunsSha512)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     /- armv7: (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) -/ (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA512 message ⦃ r =>
      Pkcs1SignedValid .sha512 N D message r ⦄ := by
  rw [sign_pkcs1_sha512]
  exact
-- BEGIN x86_64
  hkp.pkcs1_valid hPp hQp
    (rsa_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pkcs1_valid hPp hQp
-- aarch64:     (rsa_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) /- armv7: hc -/ kp N E D P Q DP DQ QINV hkp hcrt message hm /- armv7: hm32 -/)

-- BEGIN x86_64
/-- For a full-width RSA-4096 key both 32-word primes use Karatsuba,
and the Linux 64-word products suffice for the public check. -/
theorem rsa4096_products (hl : LinuxBuild) (t : low.x86_64.cpu.HaveBmi2Adx)
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048) :
    MontProducts ((N.size + 63) / 64) ∧ (kp.key.ifma.w = 0#usize → CrtProducts (some t) (keyWords P Q)) :=
  ⟨mont_products _ hadx (fun _ => hl), fun _ =>
    karatsuba_crt t hadx (Or.inr (rsa4096_key_words N P Q hkp.crt.1 hN hP hQ))⟩

/-- RSA-2048 PKCS#1 v1.5 signing for all three hashes, discharging the products and CRT. -/
theorem rsa2048_pkcs1_sign_spec (h : Runs) (a : RsaHash) (hb : a.Pkcs1Spec)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pkcs1Algorithm message ⦃ r =>
      Pkcs1Signed a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨h32, h16⟩ := rsa2048_widths N P Q hkp.crt.1 hN hP hQ
  exact rsa_pkcs1_sign_spec h a hb (some t) hadx hifma kp N E D P Q DP DQ QINV hkp
    (by rw [h32]; exact karatsuba_products (some t) hadx rfl (Or.inr rfl))
    (fun _ => karatsuba_crt t hadx (Or.inl h16)) message hm

/-- RSA-2048 signing with `sign::PKCS1_SHA256`. -/
theorem rsa2048_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ := by
  rw [sign_pkcs1_sha256]
  exact
  hkp.pkcs1_valid hPp hQp
    (rsa2048_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-2048 signing with `sign::PKCS1_SHA384`. -/
theorem rsa2048_pkcs1_sha384_sign_spec (h : Runs) (hb : RunsSha512)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA384 message ⦃ r =>
      Pkcs1SignedValid .sha384 N D message r ⦄ := by
  rw [sign_pkcs1_sha384]
  exact
  hkp.pkcs1_valid hPp hQp
    (rsa2048_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-2048 signing with `sign::PKCS1_SHA512`. -/
theorem rsa2048_pkcs1_sha512_sign_spec (h : Runs) (hb : RunsSha512)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA512 message ⦃ r =>
      Pkcs1SignedValid .sha512 N D message r ⦄ := by
  rw [sign_pkcs1_sha512]
  exact
  hkp.pkcs1_valid hPp hQp
    (rsa2048_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 PKCS#1 v1.5 signing for all three hashes, discharging the products and CRT. -/
theorem rsa4096_pkcs1_sign_spec (h : Runs) (a : RsaHash) (hb : a.Pkcs1Spec)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pkcs1Algorithm message ⦃ r =>
      Pkcs1Signed a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨h32, hc⟩ := rsa4096_products hlinux t hadx hkp hN hP hQ
  exact rsa_pkcs1_sign_spec h a hb (some t) hadx hifma kp N E D P Q DP DQ QINV hkp
    h32 hc message hm

/-- RSA-4096 signing with `sign::PKCS1_SHA256`. -/
theorem rsa4096_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ := by
  rw [sign_pkcs1_sha256]
  exact
  hkp.pkcs1_valid hPp hQp
    (rsa4096_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 signing with `sign::PKCS1_SHA384`. -/
theorem rsa4096_pkcs1_sha384_sign_spec (h : Runs) (hb : RunsSha512)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA384 message ⦃ r =>
      Pkcs1SignedValid .sha384 N D message r ⦄ := by
  rw [sign_pkcs1_sha384]
  exact
  hkp.pkcs1_valid hPp hQp
    (rsa4096_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 signing with `sign::PKCS1_SHA512`. -/
theorem rsa4096_pkcs1_sha512_sign_spec (h : Runs) (hb : RunsSha512)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA512 message ⦃ r =>
      Pkcs1SignedValid .sha512 N D message r ⦄ := by
  rw [sign_pkcs1_sha512]
  exact
  hkp.pkcs1_valid hPp hQp
    (rsa4096_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)
-- END x86_64

/-- RSA signing with `sign::PSS_SHA256`. -/
theorem rsa_pss_sha256_sign_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     /- armv7: (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) -/ (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message ⦃ r =>
      PssSignedValid .sha256 N E D message r ⦄ := by
  rw [sign_pss_sha256]
  exact
-- BEGIN x86_64
  hkp.pss_valid hPp hQp (RsaHash.pssSpec256 hb) hm
    (rsa_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pss_valid hPp hQp (RsaHash.pssSpec256 hb) hm
-- aarch64:     (rsa_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill /- armv7: hc -/ kp N E D P Q DP DQ QINV hkp hcrt message hm /- armv7: hm32 -/)

/-- RSA signing with `sign::PSS_SHA384`. -/
theorem rsa_pss_sha384_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 48#usize)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     /- armv7: (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) -/ (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA384 message ⦃ r =>
      PssSignedValid .sha384 N E D message r ⦄ := by
  rw [sign_pss_sha384]
  exact
-- BEGIN x86_64
  hkp.pss_valid hPp hQp (RsaHash.pssSpec384 hb) hm
    (rsa_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pss_valid hPp hQp (RsaHash.pssSpec384 hb) hm
-- aarch64:     (rsa_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill /- armv7: hc -/ kp N E D P Q DP DQ QINV hkp hcrt message hm /- armv7: hm32 -/)

/-- RSA signing with `sign::PSS_SHA512`. -/
theorem rsa_pss_sha512_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 64#usize)
-- BEGIN x86_64
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hPn : MontProducts ((N.size + 63) / 64))
    (hcrt : kp.key.ifma.w = 0#usize → CrtProducts adx (keyWords P Q))
-- END x86_64
-- aarch64:     /- armv7: (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) -/ (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
-- aarch64:     (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
-- aarch64:     (hPp : P.Prime) (hQp : Q.Prime)
-- aarch64:     (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) /- armv7: (hm32 : message.length < 2 ^ 32) -/ :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA512 message ⦃ r =>
      PssSignedValid .sha512 N E D message r ⦄ := by
  rw [sign_pss_sha512]
  exact
-- BEGIN x86_64
  hkp.pss_valid hPp hQp (RsaHash.pssSpec512 hb) hm
    (rsa_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill adx hadx hifma kp N E D P Q DP DQ QINV hkp
    hPn hcrt message hm)
-- END x86_64
-- aarch64:   hkp.pss_valid hPp hQp (RsaHash.pssSpec512 hb) hm
-- aarch64:     (rsa_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill /- armv7: hc -/ kp N E D P Q DP DQ QINV hkp hcrt message hm /- armv7: hm32 -/)

-- END rsa_vg
-- BEGIN x86_64
/-- RSA-2048 PSS signing for all three hashes, discharging the products and CRT. -/
theorem rsa2048_pss_sign_spec (h : Runs) (a : RsaHash) (hb : a.PssSpec) (hfill : getrandom.Returns a.len)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pssAlgorithm message ⦃ r =>
      PssSigned a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨h32, h16⟩ := rsa2048_widths N P Q hkp.crt.1 hN hP hQ
  exact rsa_pss_sign_spec h a hb hfill (some t) hadx hifma kp N E D P Q DP DQ QINV hkp
    (by rw [h32]; exact karatsuba_products (some t) hadx rfl (Or.inr rfl))
    (fun _ => karatsuba_crt t hadx (Or.inl h16)) message hm

/-- RSA-2048 signing with `sign::PSS_SHA256`. -/
theorem rsa2048_pss_sha256_sign_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message ⦃ r =>
      PssSignedValid .sha256 N E D message r ⦄ := by
  rw [sign_pss_sha256]
  exact
  hkp.pss_valid hPp hQp (RsaHash.pssSpec256 hb) hm
    (rsa2048_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-2048 signing with `sign::PSS_SHA384`. -/
theorem rsa2048_pss_sha384_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 48#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA384 message ⦃ r =>
      PssSignedValid .sha384 N E D message r ⦄ := by
  rw [sign_pss_sha384]
  exact
  hkp.pss_valid hPp hQp (RsaHash.pssSpec384 hb) hm
    (rsa2048_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-2048 signing with `sign::PSS_SHA512`. -/
theorem rsa2048_pss_sha512_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 64#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA512 message ⦃ r =>
      PssSignedValid .sha512 N E D message r ⦄ := by
  rw [sign_pss_sha512]
  exact
  hkp.pss_valid hPp hQp (RsaHash.pssSpec512 hb) hm
    (rsa2048_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill t hadx hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 PSS signing for all three hashes, discharging the products and CRT. -/
theorem rsa4096_pss_sign_spec (h : Runs) (a : RsaHash) (hb : a.PssSpec) (hfill : getrandom.Returns a.len)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp a.pssAlgorithm message ⦃ r =>
      PssSigned a N E P Q DP DQ QINV message r ⦄ := by
  obtain ⟨h32, hc⟩ := rsa4096_products hlinux t hadx hkp hN hP hQ
  exact rsa_pss_sign_spec h a hb hfill (some t) hadx hifma kp N E D P Q DP DQ QINV hkp
    h32 hc message hm

/-- RSA-4096 signing with `sign::PSS_SHA256`. -/
theorem rsa4096_pss_sha256_sign_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message ⦃ r =>
      PssSignedValid .sha256 N E D message r ⦄ := by
  rw [sign_pss_sha256]
  exact
  hkp.pss_valid hPp hQp (RsaHash.pssSpec256 hb) hm
    (rsa4096_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 signing with `sign::PSS_SHA384`. -/
theorem rsa4096_pss_sha384_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 48#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA384 message ⦃ r =>
      PssSignedValid .sha384 N E D message r ⦄ := by
  rw [sign_pss_sha384]
  exact
  hkp.pss_valid hPp hQp (RsaHash.pssSpec384 hb) hm
    (rsa4096_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

/-- RSA-4096 signing with `sign::PSS_SHA512`. -/
theorem rsa4096_pss_sha512_sign_spec (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 64#usize)
    (t : low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok (some t))
    (hlinux : LinuxBuild) (hifma : IfmaCheckReturns) (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA512 message ⦃ r =>
      PssSignedValid .sha512 N E D message r ⦄ := by
  rw [sign_pss_sha512]
  exact
  hkp.pss_valid hPp hQp (RsaHash.pssSpec512 hb) hm
    (rsa4096_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill t hadx hlinux hifma kp N E D P Q DP DQ QINV hkp
    hN hP hQ message hm)

-- END x86_64

end rind.x86_64
