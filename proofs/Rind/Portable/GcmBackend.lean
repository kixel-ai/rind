module
public import Rind.Portable.AesGcm
public import Rind.GcmMethods
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# What incremental AES-GCM needs of `mid/portable/aes_gcm.rs`

`AesGcm::ctr` builds one counter block and `AesGcm::ghash` resumes from any
accumulator, so the steps' contract, `gcm.Correct`, follows from
`Rind.Portable.AesGcm`'s `ctr_from_spec` and `Rind.Portable.GhashFold`'s
`ghash_spec`. `admin/prove` copies this module for the MCUs.
-/

namespace rind.portable
open rind.portable.aes

theorem sealer_entry (h : RunsAesGcm) : ∃ e, low.entry.Entry.new_secret = ok e :=
  h

/-- What the sealer needs of a key: the round keys and hash table of these bytes. -/
def SealerReady (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) : Prop :=
  GcmReady alg (seqNat8ToSeqNat32LE key) g

theorem SealerReady.gcm {alg : Algorithm} {key : List (BitVec 8)} {g : mid.aes_gcm.AesGcm}
    (h : SealerReady alg key g) : GcmReady alg (seqNat8ToSeqNat32LE key) g := h

theorem sealer_new_spec (h : RunsAesGcm) (alg : Algorithm) (key : Slice U8) (hl : key.length = 4 * nk alg) :
    mid.aes_gcm.AesGcm.new key ⦃ g => SealerReady alg (bvs key.val) g ⦄ :=
  aes_gcm_new_spec h alg key (by cases alg <;> simp_all [nk, KeyLen])

/-- One CTR call from the block of the nonce and the count. -/
theorem ctr_spec {alg : Algorithm} {kw : List (BitVec 32)} {g : mid.aes_gcm.AesGcm} (hg : GcmReady alg kw g)
    (nonce : Std.Array U8 12#usize) (count : U32) (input : Slice U8) :
    mid.aes_gcm.AesGcm.ctr g nonce count input ⦃ out => out.length = input.length ∧ ∀ i < input.length,
      out.val[i]!.bv = input.val[i]!.bv ^^^ ksByte alg kw (gcm.counterQ nonce count.val) i ⦄ := by
  unfold mid.aes_gcm.AesGcm.ctr
  step*
  · simp [n_post, s1_post]
  step*
  · simp [n_post1, s2_post, s_post, Slice.length]
  step*
  apply WP.spec_bind (ctr_from_spec hg (gcm.counterQ nonce count.val) _ ?_ input)
  · rintro ⟨_, out⟩ ⟨-, ho⟩
    exact (WP.spec_ok _).2 ho
  have hs : s.length = 16 := by simp [Slice.length, s_post]
  have hv := (n_post4 n1 c1 (by simp [n1_post, s1_post]) (by simp [c1_post, s2_post, hs])).1
  rw [blockQ, to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by rw [hv, List.length_append]; simp [n1_post, s1_post, c1_post, s2_post]),
    hv, n1_post, s1_post, c1_post, s2_post, Array.val_to_slice, Array.val_to_slice, a_post,
    load_nonce_counter _ _ count rfl, gcm.counterQ, reverseBytesQuad32_involutive]

/-- One GHASH call from any accumulator. -/
private theorem ghash_whole {d : gcm.Spec} {g : mid.aes_gcm.AesGcm} (hg : GcmReady d.alg d.kw g)
    (xi : gcm.Block) (blocks : Slice gcm.Block) :
    mid.aes_gcm.AesGcm.ghash g xi blocks ⦃ out =>
      gcm.poly out = gcm.hash d (gcm.poly xi) (blocks.val.flatMap (·.val)) ⦄ := by
  unfold mid.aes_gcm.AesGcm.ghash
  apply WP.spec_mono (ghash_spec _ (small_toPoly _) _ hg.2 xi blocks)
  intro r hr
  rw [gcm.hash_blocks]
  exact hr

/-- The translated methods meet the steps' contract on whichever tier the key runs. -/
theorem sealer_methods (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hg : SealerReady d.alg d.key g) :
    gcm.Correct d (2 ^ 61) (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g)
      (mid.aes_gcm.AesGcm.seal_blocks g d.nonce) := by
  refine ⟨by decide, fun m c input hc _ => ?_, fun xi blocks _ _ => ?_,
    fun m c xi blocks _ _ _ => by simp [mid.aes_gcm.AesGcm.seal_blocks]⟩
  · apply WP.spec_mono (ctr_spec hg d.nonce c input)
    rintro out ⟨hl, hb⟩
    refine ⟨hl, fun i hi => ?_⟩
    rw [hb i hi, gcm.counterQ, gcm.counter_block d m _ hc, reverseBytesQuad32_involutive, ksByte_inc]
  · exact ghash_whole hg xi blocks

/-- CTR over a whole message, from any nonce and counter. -/
private theorem ctr_whole {alg : Algorithm} {key : List (BitVec 8)} {g : mid.aes_gcm.AesGcm} (hs : SealerReady alg key g)
    (nonce : Std.Array U8 12#usize) (c : U32) (input : Slice U8) :
    mid.aes_gcm.AesGcm.ctr g nonce c input ⦃ out => bvs out.val =
      gctrEncrypt (gcm.counterQ nonce c.val) (bvs input.val) alg (seqNat8ToSeqNat32LE key) ⦄ :=
  WP.spec_mono (ctr_spec hs nonce c input) fun out ⟨hol, hb⟩ =>
    eq_gctr _ _ _ _ _ (by simpa [Slice.length] using hol) fun i hi => by
      have hi : i < input.val.length := by simpa using hi
      rw [getElem!_bvs _ (by rw [show out.val.length = _ from hol]; exact hi), getElem!_bvs _ hi]
      exact hb i hi

/-- The methods over a whole message, from any nonce and counter. -/
theorem sealer_whole (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) (hs : SealerReady alg key g) :
    gcm.Whole alg key (2 ^ 61) (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g) (mid.aes_gcm.AesGcm.seal_blocks g) where
  steps nonce aad := sealer_methods ⟨alg, key, nonce, aad⟩ g hs
  ctr nonce c input _ := ctr_whole hs nonce c input
  secret nonce c input _ := by
    unfold mid.aes_gcm.AesGcm.ctr_from_secret
    exact ctr_whole hs nonce c input

end rind.portable
