module
public import Rind.X86_64.Ed25519Verify
-- COPY-BEGIN x86_64
public import Rind.X86_64.Ed25519Ifma
public import Rind.X86_64.Ed25519AvxIfma
-- COPY-END x86_64
public import Rind.Der.Keys
public import Rind.PanicFree
import all Aeneas.Std.Core.Cmp
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.x86_64.curve25519

namespace rind.x86_64

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame

private theorem spki_of (parse : ∀ b, high.signature.ed25519.PublicKey.new b ⦃ _ => True ⦄)
    (der : Slice U8) :
    PanicFree (high.signature.ed25519.PublicKey.from_spki der) := by
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.signature.ed25519.PublicKey.from_spki high.asn1.oid.id_ed25519 high.spki.decode
  step with rind.der.id_ed25519_spec as ⟨o, _⟩
  simp only [bind_ok, lift]
  step with rind.der.spki_decode_spec der _ none as ⟨r, _⟩
  rcases r with b | e
  · simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact parse b
  · simp [resultOfDer]

theorem ed25519_spki_panic_free (h : Runs) (hs : RunsSha512)
    (hi : NoCurveIfma) (ha : NoAvxIfma) (der : Slice U8) :
    PanicFree (high.signature.ed25519.PublicKey.from_spki der) :=
  spki_of (fun b => WP.spec_mono (ed25519_public_key_new h hs hi ha b) fun _ _ => trivial) der

-- COPY-BEGIN x86_64
theorem ed25519_spki_ifma_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    {t : low.x86_64.curve25519_ifma.Curve25519Ifma} (hi : CurveIfma (some t)) (der : Slice U8) :
    PanicFree (high.signature.ed25519.PublicKey.from_spki der) :=
  spki_of (fun b => WP.spec_mono (ed25519_public_key_new_ifma h held hi b) fun _ _ => trivial) der

theorem ed25519_spki_avx_ifma_panic_free (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (hi : NoCurveIfma) {t : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma} (ha : AvxIfma (some t))
    (der : Slice U8) : PanicFree (high.signature.ed25519.PublicKey.from_spki der) :=
  spki_of (fun b => WP.spec_mono (ed25519_public_key_new_avx_ifma h held hi ha b) fun _ _ => trivial) der
-- COPY-END x86_64

private theorem pkcs8_of (h : Runs)
    (P : mid.ed25519.SigningKey → List U8 → Prop) (hfs : FromSeed P)
    (hc : ∀ k seed, P k seed →
      mid.ed25519.Path.Insts.CoreCloneClone.clone k.verifying_key.path ⦃ p => p = k.verifying_key.path ⦄)
    (der : Slice U8) :
    PanicFree (high.signature.ed25519.KeyPair.from_pkcs8 der) := by
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.signature.ed25519.KeyPair.from_pkcs8 high.ed25519.Ed25519SigningKey.from_pkcs8_der
    high.asn1.oid.id_ed25519 high.pkcs8.decode_curve
  simp only [Std.bind_assoc]
  step with new_secret_spec h
  step with rind.der.id_ed25519_spec as ⟨o, _⟩
  step with rind.der.decode_curve_spec der _ as ⟨r, _⟩
  rcases r with ⟨seed, pub⟩ | e
  · simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
    step with high_seed_from_bytes_of h P hfs seed as ⟨r, hr⟩
    split_ifs at hr
    · obtain ⟨k, rfl, hk⟩ := hr
      obtain ⟨kp, hkp⟩ : ∃ kp, high.signature.ed25519.KeyPair.new k = ok kp := by
        have hp := key_pair_new_spec h k (hc k _ hk)
        cases he : high.signature.ed25519.KeyPair.new k with
        | ret v => exact ⟨v, rfl⟩
        | _ => rw [he] at hp; simp at hp
      cases pub with
      | none => simp [hkp]
      | some pk =>
        simp only [bind_ok, Std.bind_assoc]
        step with high_public_key_spec h k (hc k _ hk) as ⟨v, _⟩
        simp only [high.ed25519.Ed25519VerifyingKey.as_bytes, mid.ed25519.VerifyingKey.as_bytes, bind_ok, lift]
        step with public_bytes_ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) rfl rfl pk _ as ⟨b, _⟩
        cases b <;> simp [hkp, error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · subst r; simp
  · simp [resultOfDer]

theorem ed25519_pkcs8_panic_free (h : Runs) (hs : RunsSha512) (hi : NoCurveIfma) (der : Slice U8) :
    PanicFree (high.signature.ed25519.KeyPair.from_pkcs8 der) :=
  pkcs8_of h SeedKey (from_seed_spec h hs hi) (fun _ _ hk => hk.clone) der

-- COPY-BEGIN x86_64
theorem ed25519_pkcs8_ifma_panic_free (h : Runs)
    {t : low.x86_64.curve25519_ifma.Curve25519Ifma} (hi : CurveIfma (some t)) (der : Slice U8) :
    PanicFree (high.signature.ed25519.KeyPair.from_pkcs8 der) :=
  pkcs8_of h VgSeedKey (from_seed_ifma_spec hi) (fun _ _ hk => hk.clone) der
-- COPY-END x86_64

/- COPY-BEGIN generic
-- `PublicKey::new` for Ed25519 never panics, and neither does `verify` with
-- any key it returns.
theorem ed25519_verify_panic_free (h : Runs) (hs : RunsSha512) (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length + 64 < 2 ^ 64 →
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new h hs key)
  rintro r hr pk rfl msg sig hm
  split_ifs at hr
  simp at hr
  exact .of_spec (hr msg sig hm)
COPY-END generic -/

end rind.x86_64
