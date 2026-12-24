module
public import Rind.X86_64.AesGcmApi
public import Rind.GcmMethods
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.x86_64
open rind.x86_64.aes rind.x86_64.symmetric

theorem sealer_runs (h : RunsAesGcm) : RunsAes := by
  rcases h with h | h | h | h
  · exact ⟨h.1, .inl h.aesNi.2⟩
  · exact ⟨h.1, .inl h.aesNi.2⟩
  · exact ⟨h.1, .inl h.aesNi.2⟩
  · exact ⟨h.1, .inr h.2⟩

theorem sealer_entry (h : RunsAesGcm) : ∃ e, low.entry.Entry.new_secret = ok e := (sealer_runs h).1

/-- What the sealer needs of a key: the round keys and hash table of these bytes. -/
def SealerReady (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) : Prop :=
  GcmReady alg (seqNat8ToSeqNat32LE key) g ∧ AesIs alg key g.key

/-- Every tier's table hashes from any accumulator. This rests on no fused seal
or open kernel. VAES-256 uses the low powers of its table. -/
private theorem resumed {alg kw g} (hg : GcmReady alg kw g) :
    Hashes (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) g.gh := by
  rcases hg with ⟨_, _, _, _, hgt, ht, _⟩ | ⟨_, h, _, _, _, hh, hv⟩ | ⟨_, ht⟩
  · exact hgt.clmulOf.hashes (small_toPoly _) ht
  · rcases hv with ⟨_, vale, hgh, ht, _⟩ | ⟨t, token, hgh, hv, htc, _⟩
    · have hc : ClmulOf g.gh _ := .inr (.inr ⟨_, vale, hgh, rfl⟩)
      exact hc.hashes (small_toPoly _) ht
    · have hp := hh ▸ avx512Powers_of t h token hv
      rw [hgh]
      exact avx512_hashes (small_toPoly _) hp htc
  · exact ht

/-- Translate each call independently. -/
theorem sealer_methods (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hs : SealerReady d.alg d.key g) :
    gcm.Correct d (2^63) (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g) := by
  obtain ⟨hg, hk⟩ := hs
  apply gcm.methods_correct
  · intro c input hl
    exact aes_ctr_apply_spec d.alg d.key _ hk _ c input hl
  · intro xi blocks hu hl
    simp only [mid.aes_gcm.AesGcm.ghash, low.x86_64.ghash.Ghash.new, core.slice.SliceArray.as_flattened,
      dite_eq_left hu, bind_ok]
    apply WP.spec_bind ((resumed hg).add ⟨g.gh, xi⟩ rfl (Slice.from _ hu) (by rwa [Slice.length, Slice.from_val]))
    rintro y ⟨_, hy⟩
    rw [Slice.from_val] at hy
    exact (WP.spec_ok _).2 hy

end rind.x86_64
