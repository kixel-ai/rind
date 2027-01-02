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

open pmull long in
/-- A stitched kernel seals whole blocks from any counter and accumulator. -/
private theorem seal_blocks_spec (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hg : GcmReady d.alg d.kw g)
    (m : Nat) (c : U32) (xi : gcm.Block) (blocks : Slice U8) (hc : c.val = (1 + m) % 2^32)
    (hb : blocks.length % 16 = 0) (hl : blocks.length ≤ gcm.limit) :
    mid.aes_gcm.AesGcm.seal_blocks g d.nonce c xi blocks ⦃ r =>
      if r.1 then r.2.2.val.map (·.bv) = gctrEncrypt (inc32 d.j m) (blocks.val.map (·.bv)) d.alg d.kw ∧
        gcm.poly r.2.1 = gcm.hash d (gcm.poly xi) r.2.2.val
      else r.2 = (xi, blocks) ⦄ := by
  obtain ⟨key, gh⟩ := g
  unfold mid.aes_gcm.AesGcm.seal_blocks low.aarch64.aes_gcm.seal_blocks
  cases hg with
  | neon _ _ => simp
  | @hw hk t hkey ht =>
    -- One kernel call, for every key size `stitched` takes.
    have run (h192 : d.alg ≠ .AES_192) : (do
        let a ← low.aarch64.aes_gcm.counter_block d.nonce
        let y0 ← lift (core.num.U128.from_be_bytes a)
        let i ← lift (y0 ^^^ 1#u128)
        let i1 ← lift (core.convert.num.FromU128U32.from c)
        let i2 ← lift (i ^^^ i1)
        let block ← lift (core.num.U128.to_be_bytes i2)
        let ((s, s1), back) ← core.slice.Slice.as_chunks_mut 16#usize blocks
        let (xi1, _, s2) ← low.aarch64.aes_gcm.stitched true hk t xi block s
        let blocks1 := back (s2, s1)
        ok (true, xi1, blocks1)) ⦃ r =>
          if r.1 then r.2.2.val.map (·.bv) = gctrEncrypt (inc32 d.j m) (blocks.val.map (·.bv)) d.alg d.kw ∧
            gcm.poly r.2.1 = gcm.hash d (gcm.poly xi) r.2.2.val
          else r.2 = (xi, blocks) ⦄ := by
      apply WP.spec_bind (counter_block_eq d.h d.nonce)
      intro y0 hy
      simp only [lift, bind_ok]
      step with as_chunks_mut_spec 16#usize blocks (by decide) as ⟨W, R, back, hWl, hWi, hR, hback⟩
      have e16 : (16#usize : Usize).val = 16 := rfl
      have hbl : blocks.val.length = blocks.length := rfl
      have hR0 : R.val = [] := by rw [hR]; exact List.drop_eq_nil_of_le (by omega)
      have hlim : gcm.limit < 2 ^ 57 := by decide
      have hin : blocks.val = W.val.flatMap (·.val) := by
        rw [flatMap_chunks W.val blocks.val hWi, hWl, e16, List.take_of_length_le (by omega)]
      -- The counter block one step before the first, as `short`'s loop counts.
      let j0 := reverseBytesQuad32 (leBytesToQuad32 (d.nonce.val.map (·.bv) ++ be32 (m % 2 ^ 32)))
      have hj0 : inc32 j0 1 = inc32 d.j m := gcm.counter_block_before d m _ rfl
      apply WP.spec_bind (stitched_spec true hk d.alg d.kw hkey t h192 ht xi _ (blockBE xi.val) (inc32 j0 1)
        (rev_rev _).symm ?_ W (by change W.val.length < _; omega))
      · rintro ⟨xi1, c1, W'⟩ ⟨hWl2, hW, -, hg⟩
        dsimp only at hWl2 hW hg
        have hWl3 : W'.val.length = W.val.length := hWl2
        have hout : (back (W', R)).val = W'.val.flatMap (·.val) := by
          rw [hback W' R (by
            have := blocks.property
            rw [hin, length_flatMap_val] at this
            rwa [hR0, List.append_nil, length_flatMap_val, hWl3]), hR0, List.append_nil]
        have hch : chunksUpTo 16 blocks.val = W.val.map (·.val) := by
          have := short.chunksUpTo_flatten (W.val.map (·.val)) [] (by
            intro c hc; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc; simp) (by simp)
          rw [List.append_nil, ← List.flatMap_def, ← hin] at this
          simpa using this
        refine (WP.spec_ok _).2 ⟨?_, ?_⟩
        · change bvs (back (W', R)).val = gctrEncrypt _ (bvs blocks.val) _ _
          rw [← hj0, ← short.loop_gctr, hch, ← blocks_out d.alg d.kw j0 W.val W'.val hWl3 hW, hout, List.flatMap_def]
        · change gcm.poly xi1 = gcm.hash d (gcm.poly xi) (back (W', R)).val
          rw [hout, gcm.hash_blocks]
          refine Eq.trans hg (congrArg _ ?_)
          simp only [ite_true]
          rw [← hWl2, Slice.length, range_map_getElem! W'.val (fun a => polyLE (loadBytes a.val))]
          rfl
      · rw [load_to_be, hj0, ← gcm.counter_block d m _ hc, ← rev_rev (leBytesToQuad32 _), ← gcm.set_counter,
          show d.j = (core.num.U128.from_be_bytes y0).bv by
            rw [gcm.from_be_bytes_block, blockBE, hy, rev_rev]]
        rfl
    rcases hk with k | k | k
    · exact run (by rw [hkey.1]; decide)
    · simp
    · exact run (by rw [hkey.1]; decide)

/-- The PMULL and NEON tables both resume from the hash so far. -/
theorem sealer_methods (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hs : SealerReady d.alg d.key g) :
    gcm.Correct d (2^63) (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g)
      (mid.aes_gcm.AesGcm.seal_blocks g d.nonce) := by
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
  · intro m c xi blocks hc hb hl
    exact seal_blocks_spec d g hg m c xi blocks hc hb hl

/-- The methods over a whole message, from any nonce and counter. -/
theorem sealer_whole (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) (hs : SealerReady alg key g) :
    gcm.Whole alg key (2^63) (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g) (mid.aes_gcm.AesGcm.seal_blocks g) where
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
