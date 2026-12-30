module
public import Rind.Aarch64.AesGcmAead
public import Rind.Aarch64.AesModesLow
public import Rind.GcmMethods
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.aarch64
open rind.aarch64.aes

theorem sealer_runs (h : RunsAesGcm) : RunsAes := h.1

theorem sealer_entry (h : RunsAesGcm) : ∃ e, low.entry.Entry.new_secret = ok e := (sealer_runs h).1

/-- What the sealer needs of a key: the round keys and hash table of these bytes. -/
def SealerReady (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) : Prop :=
  GcmReady alg (seqNat8ToSeqNat32LE key) g ∧ AesIs alg key g.key

theorem SealerReady.gcm {alg : Algorithm} {key : List (BitVec 8)} {g : mid.aes_gcm.AesGcm}
    (h : SealerReady alg key g) : GcmReady alg (seqNat8ToSeqNat32LE key) g := h.1

/-- The PMULL and NEON tables both resume from the hash so far. -/
theorem sealer_methods (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hs : SealerReady d.alg d.key g) :
    gcm.Correct d (2^63) (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g) := by
  obtain ⟨hg, hk⟩ := hs
  apply gcm.methods_correct
  · intro c input hl
    exact aes_ctr_apply_spec d.alg d.key _ hk _ c input hl
  · intro xi blocks hu hl
    obtain ⟨y, hy, hp⟩ := add_dispatch d.H g.gh hg.table xi
      (Slice.from _ hu) (by rwa [Slice.length, Slice.from_val])
    simp only [mid.aes_gcm.AesGcm.ghash, low.aarch64.ghash.Ghash.new,
      core.slice.SliceArray.as_flattened, dite_eq_left hu, bind_ok, hy, WP.spec_ok, gcm.poly]
    rw [Slice.from_val] at hp
    exact hp

/-- The two methods over a whole message, from any nonce and counter. -/
theorem sealer_whole (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) (hs : SealerReady alg key g) :
    gcm.Whole alg key (2^63) (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g) where
  steps nonce aad := sealer_methods ⟨alg, key, nonce, aad⟩ g hs
  ctr nonce c input hl :=
    WP.spec_mono (aes_ctr_apply_spec alg key _ hs.2 nonce c input hl) fun _ h => h.trans (gcm.aesCtr_gctr ..)
  secret nonce c input hl :=
    WP.spec_mono (aes_ctr_apply_spec alg key _ hs.2 nonce c input hl) fun _ h => h.trans (gcm.aesCtr_gctr ..)

/-- A successful bind supplies its continuation with the value actually returned. -/
private theorem bound {α β} {m : Result α} {f : α → Result β} {p : β → Prop}
    (h : Std.bind m f ⦃ p ⦄) : ∃ x, m = ok x ∧ f x ⦃ p ⦄ := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa only [bind_ok] using h⟩
  | vis e k => simp only [bind_vis, WP.spec_vis] at h
  | div => simp only [bind_div, WP.spec_div] at h

/-- AES-NI CTR also reads the round count. Keep the stronger schedule fact
from the very same expansion that built the GHASH table. -/
theorem sealer_new_spec (h : RunsAesGcm) (alg : Algorithm) (key : Slice U8)
    (hl : key.length = 4 * nk alg) :
    mid.aes_gcm.AesGcm.new key ⦃ SealerReady alg (bvs key.val) ⦄ := by
  have hk : KeyLen alg key.length := by cases alg <;> simp_all [nk, KeyLen]
  have hg := aes_gcm_new_spec h alg key hk
  have ha := expand_key_mode_spec (sealer_runs h) alg key hl
  obtain ⟨_, he⟩ := (sealer_runs h).1
  simp only [mid.aes_gcm.AesGcm.new, he, bind_ok, lift] at hg ⊢
  obtain ⟨k, hex, rest⟩ := bound hg
  rw [hex, WP.spec_ok] at ha
  obtain ⟨_, hb, rest⟩ := bound rest
  obtain ⟨_, ht, rest⟩ := bound rest
  simp only [hex, bind_ok, hb, ht, WP.spec_ok] at rest ⊢
  exact ⟨rest, ha⟩

end rind.aarch64
