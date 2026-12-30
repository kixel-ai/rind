module
public import Rind.X86_64.AesGcmApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.gcm

/-!
# Incremental AES-GCM through the public API

`Rind.X86_64.GcmState`'s steps under `aead::Sealer`: any sequence of updates
and the consuming finish give one-shot AES-GCM of the accepted pieces.
-/

namespace rind.x86_64
open rind.x86_64.aes rind.x86_64.symmetric

/-- After `s`'s bytes so far, any further `pieces` seal as Vale's one-shot
`gcm_encrypt_LE` of the whole message. -/
abbrev GcmSeals {A : Type} {n : Usize}
    (I : aead.Algorithm A (Std.Array U8 n) mid.aes_gcm.AesGcm mid.gcm_sealer.State) (alg : Algorithm)
    (key nonce aad : List (BitVec 8)) (s : aead.Sealer A (Std.Array U8 n) mid.aes_gcm.AesGcm mid.gcm_sealer.State) :=
  SealsPieces I (fun plain => gcmEncrypt alg key nonce plain aad) limit s

variable {A : Type} {n : Usize}
  {I : aead.Algorithm A (Std.Array U8 n) mid.aes_gcm.AesGcm mid.gcm_sealer.State} {alg : Algorithm}

/-- Start from any AES-GCM key holding the schedule and table for these bytes. -/
theorem sealer_of_key (he : ∃ e, low.entry.Entry.new_secret = ok e) (hI : GcmAlgorithm I alg)
    (key : List (BitVec 8)) (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice (Slice U8))
    /- armv7: (haad32 : (joined aad).length < 2 ^ 32) -/ (pieces : List (Slice U8)) :
    aead.Sealer.new I k nonce aad ⦃ started =>
      if AadTooLong aad then started = .Err .WrongLength
      else ∃ s, started = .Ok s ∧ GcmSeals I alg key (bvs nonce.val) (bvs (joined aad)) s [] [] pieces ⦄ := by
  let d : Spec := ⟨alg, key, nonce, joined aad⟩
  have hc := sealer_methods d k hk.2
  refine key_sealer I (Inv := fun st p c =>
    ∃ p' c', p = bvs p' ∧ c = bvs c' ∧ Output d 16 p' c' ∧ mid.gcm_sealer.Sealing d st c') k nonce aad ?_ ?_ ?_ pieces
  · rw [hI.cipher]
    apply WP.spec_mono (mid.gcm_sealer.new_spec (d := d) he k hc aad rfl (by omega))
    intro r hr
    split at hr
    · rwa [ite_eq_left (by assumption)]
    · rw [ite_eq_right (by assumption)]
      obtain ⟨st, rfl, hs⟩ := hr
      exact ⟨st, rfl, [], [], rfl, rfl, ⟨rfl, by simp⟩, hs⟩
  · rintro st _ _ input ⟨p, c, rfl, rfl, ho, hs⟩
    rw [hI.cipher]
    apply WP.spec_mono (mid.gcm_sealer.update_spec he k hc hs input)
    intro r hr
    have hl : c.length = p.length := ho.1
    rw [List.length_map]
    rw [hl] at hr
    split at hr
    · rwa [ite_eq_left (by assumption)]
    · rw [ite_eq_right (by assumption)]
      exact ⟨hr.1, hr.2.1.1, _, _, (List.map_append ..).symm, (List.map_append ..).symm, ho.append hr.2.1, hr.2.2⟩
  · rintro st _ _ ⟨p, c, rfl, rfl, ho, hs⟩
    rw [hI.cipher]
    apply WP.spec_mono (mid.gcm_sealer.finish_spec he k hc hs)
    intro r htag
    have hct := Output.gctr (off := 1) ho
    change (bvs c, bvs r.1.val) = (gctrEncrypt (inc32 d.j 1) (bvs p) d.alg d.kw, _)
    rw [← hct]
    exact Prod.ext rfl htag

/-- Starting with an AES-GCM key, a 96-bit nonce and any AAD, every sequence
of updates followed by finish gives Vale's one-shot ciphertext and tag.
An oversized AAD is rejected before any sealer exists. -/
theorem aes_gcm_sealer (h : RunsAesGcm) (a : Algorithm) (key : Std.Array U8 (gcmKeyLen a)) (nonce : aead.Nonce)
    (aad : Slice (Slice U8)) /- armv7: (haad32 : (joined aad).length < 2 ^ 32) -/ (pieces : List (Slice U8)) :
    aead.Key.new (gcmApi a) key ⦃ k => aead.Sealer.new (gcmApi a) k nonce aad ⦃ started =>
      if AadTooLong aad then started = .Err .WrongLength
      else ∃ s, started = .Ok s ∧
        GcmSeals (gcmApi a) a (bvs key.val) (bvs nonce.val) (bvs (joined aad)) s [] [] pieces ⦄ ⦄ := by
  apply WP.spec_mono (aes_gcm_new h a key)
  intro k hk
  exact sealer_of_key (sealer_entry h) (gcm_api a) _ k hk nonce aad /- armv7: haad32 -/ pieces

end rind.x86_64
