module
public import Rind.Armv7.AesGcm
public import Rind.GcmMethods
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# What incremental AES-GCM needs of `mid/portable/aes_gcm.rs`

`AesGcm::ctr` builds one counter block and `AesGcm::ghash` resumes from any
accumulator, each through the `Parts` of the tier the key was built for. So the
steps' contract, `gcm.Correct`, follows from `PartsFor` alone, which
`Rind.Armv7.AesGcm` proves of every tier. `admin/prove` copies this module for
the portable backend and the MCUs, whose integer GHASH takes any length the API
does.
-/

namespace rind.armv7
open rind.armv7.aes

theorem sealer_entry (h : RunsAesGcm) : ∃ e, low.entry.Entry.new_secret = ok e :=
-- COPY-BEGIN armv7
  h.1
-- COPY-END armv7
  -- not-armv7: h

/-- What the sealer needs of a key: the round keys and hash table of these bytes. -/
def SealerReady (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) : Prop :=
  GcmReady alg (seqNat8ToSeqNat32LE key) g

theorem SealerReady.gcm {alg : Algorithm} {key : List (BitVec 8)} {g : mid.aes_gcm.AesGcm}
    (h : SealerReady alg key g) : GcmReady alg (seqNat8ToSeqNat32LE key) g := h

theorem sealer_new_spec (h : RunsAesGcm) (alg : Algorithm) (key : Slice U8) (hl : key.length = 4 * nk alg) :
    mid.aes_gcm.AesGcm.new key ⦃ g => SealerReady alg (bvs key.val) g ⦄ :=
  aes_gcm_new_spec h alg key (by cases alg <;> simp_all [nk, KeyLen])

/-- One CTR call from the block of the nonce and the count, on any tier. -/
theorem ctr_spec {alg : Algorithm} {kw : List (BitVec 32)} {g : mid.aes_gcm.AesGcm} (hg : GcmReady alg kw g)
    (nonce : Std.Array U8 12#usize) (count : U32) (input : Slice U8) (hi : input.length < 2 ^ 32) :
    mid.aes_gcm.AesGcm.ctr g nonce count input ⦃ out => out.length = input.length ∧ ∀ i < input.length,
      out.val[i]!.bv = input.val[i]!.bv ^^^ ksByte alg kw (gcm.counterQ nonce count.val) i ⦄ := by
  cases g
  all_goals
    simp only [GcmReady] at hg
    -- not-armv7: replace hg := portable_partsFor _ _ _ hg
    unfold mid.aes_gcm.AesGcm.ctr
    step*
    · simp [n_post, s1_post]
    step*
    · simp [n_post1, s2_post, s_post, Slice.length]
    step*
    apply WP.spec_bind (hg.ctr (gcm.counterQ nonce count.val) _ ?_ input hi)
    · rintro ⟨_, out⟩ ⟨-, ho⟩
      exact (WP.spec_ok _).2 ho
    have hs : s.length = 16 := by simp [Slice.length, s_post]
    have hv := (n_post4 n1 c1 (by simp [n1_post, s1_post]) (by simp [c1_post, s2_post, hs])).1
    rw [blockQ, to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by rw [hv, List.length_append]; simp [n1_post, s1_post, c1_post, s2_post]),
      hv, n1_post, s1_post, c1_post, s2_post, Array.val_to_slice, Array.val_to_slice, a_post,
      load_nonce_counter _ _ count rfl, gcm.counterQ, reverseBytesQuad32_involutive]

/-- One GHASH call from any accumulator, on any tier. -/
private theorem parts_ghash {d : gcm.Spec} {S T : Type} {PI : mid.aes_gcm.Parts S T} {key : S}
    (hP : PartsFor d.alg d.kw PI key) (xi : gcm.Block) (blocks : Slice gcm.Block)
    (hl : (blocks.val.flatMap (·.val)).length < 2 ^ 32) :
    (do let t ← PI.table key; PI.GhashInst.ghash t xi blocks) ⦃ out =>
      gcm.poly out = gcm.hash d (gcm.poly xi) (blocks.val.flatMap (·.val)) ⦄ := by
  obtain ⟨t, ht, hG⟩ := hP.table
  rw [ht, bind_ok]
  rw [length_flatMap16] at hl
  apply WP.spec_mono (hG xi blocks hl)
  intro r hr
  rw [gcm.hash_blocks]
  exact hr

/-- Both translated methods meet the steps' contract on whichever tier the key runs. -/
theorem sealer_methods (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hg : SealerReady d.alg d.key g) :
    gcm.Correct d (2 ^ 32) (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g) := by
  refine ⟨by decide, fun m c input hc hi => ?_, fun xi blocks _ hl => ?_⟩
  · apply WP.spec_mono (ctr_spec hg d.nonce c input (by omega))
    rintro out ⟨hl, hb⟩
    refine ⟨hl, fun i hi => ?_⟩
    rw [hb i hi, gcm.counterQ, gcm.counter_block d m _ hc, reverseBytesQuad32_involutive, ksByte_inc]
  · cases g
    all_goals
      simp only [SealerReady, GcmReady] at hg
      -- not-armv7: replace hg := portable_partsFor _ _ _ hg
      exact parts_ghash hg xi blocks hl

/-- CTR over a whole message, from any nonce and counter. -/
private theorem ctr_whole {alg : Algorithm} {key : List (BitVec 8)} {g : mid.aes_gcm.AesGcm} (hs : SealerReady alg key g)
    (nonce : Std.Array U8 12#usize) (c : U32) (input : Slice U8) (hl : input.length < 2 ^ 32) :
    mid.aes_gcm.AesGcm.ctr g nonce c input ⦃ out => bvs out.val =
      gctrEncrypt (gcm.counterQ nonce c.val) (bvs input.val) alg (seqNat8ToSeqNat32LE key) ⦄ :=
  WP.spec_mono (ctr_spec hs nonce c input hl) fun out ⟨hol, hb⟩ =>
    eq_gctr _ _ _ _ _ (by simpa [Slice.length] using hol) fun i hi => by
      have hi : i < input.val.length := by simpa using hi
      rw [getElem!_bvs _ (by rw [show out.val.length = _ from hol]; exact hi), getElem!_bvs _ hi]
      exact hb i hi

/-- The methods over a whole message, from any nonce and counter. -/
theorem sealer_whole (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) (hs : SealerReady alg key g) :
    gcm.Whole alg key (2 ^ 32) (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g) where
  steps nonce aad := sealer_methods ⟨alg, key, nonce, aad⟩ g hs
  ctr := ctr_whole hs
  secret nonce c input hl := by
    unfold mid.aes_gcm.AesGcm.ctr_from_secret
    exact ctr_whole hs nonce c input hl

end rind.armv7
