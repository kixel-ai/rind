module
public import Rind.X86_64.AesGcmAead
public import Rind.X86_64.AesModesLow
public import Rind.GcmMethods
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.x86_64
open rind.x86_64.aes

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

theorem SealerReady.gcm {alg : Algorithm} {key : List (BitVec 8)} {g : mid.aes_gcm.AesGcm}
    (h : SealerReady alg key g) : GcmReady alg (seqNat8ToSeqNat32LE key) g := h.1

/-- Every tier's table hashes from any accumulator. This rests on no fused seal
or open kernel. VAES-256 uses the low powers of its table. -/
private theorem resumed {alg kw g} (hg : GcmReady alg kw g) :
    Hashes (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) g.gh := by
  rcases hg with ⟨_, _, _, _, hgt, ht, _⟩ | ⟨_, h, _, _, _, hh, hv⟩ | ⟨_, ht⟩
  · exact hgt.clmulOf.hashes (small_toPoly _) ht
  · rcases hv with ⟨_, vale, hgh, ht, _⟩ | ⟨t, token, hgh, hv, htc⟩
    · have hc : ClmulOf g.gh _ := .inr (.inr ⟨_, vale, hgh, rfl⟩)
      exact hc.hashes (small_toPoly _) ht
    · have hp := hh ▸ avx512Powers_of t h token hv
      rw [hgh]
      exact avx512_hashes (small_toPoly _) hp htc
  · exact ht

open low.x86_64.aes_gcm_vaes in
/-- The kernel picked for whole blocks seals them from any counter block. -/
private theorem picked {alg kw g} (hg : GcmReady alg kw g) (len : Usize) :
    low.x86_64.aes_gcm.vaes g.key g.gh len ⦃ o => ∀ p, o = some p → ∀ j0 y0 inout,
      loadBytes y0.val = reverseBytesQuad32 j0 → VaesCipherSpec true p.2 p.1 alg kw g.gh j0 y0 inout ⦄ := by
  have hh := resumed hg
  obtain ⟨key, gh⟩ := g
  unfold low.x86_64.aes_gcm.vaes
  split
  · simp
  rcases hg with ⟨hk, t, hkey, _, hgt, _⟩ | ⟨hk, h, hkey, hhk, _, hp, hv⟩ | ⟨hb, _⟩
  · dsimp only at hkey hgt
    subst hkey
    rcases hgt with rfl | ⟨a, rfl⟩ <;> simp
  · dsimp only at hkey hv hh
    subst hkey
    rcases hv with ⟨token, vale, rfl, _⟩ | ⟨t, token, rfl, hv, _⟩
    · simp only [WP.spec_ok, Option.some.injEq]
      rintro _ rfl j0 y0 inout hy gs hgs hbig
      exact vaes_cipher_of_bulk true _ hk alg kw hhk _ j0 y0 hy inout
        (avx2_bulk true h token hk alg kw hhk hp j0 inout hbig) hh gs hgs hbig
    · obtain ⟨b, hb⟩ := use_avx512_kernel_total t.zen5 len
      simp only [hb, bind_ok]
      cases b
      · simp
      · simp only [ite_true, WP.spec_ok, Option.some.injEq]
        rintro _ rfl j0 y0 inout hy gs hgs hbig
        exact vaes_cipher_of_bulk true t.vaes hk alg kw hhk _ j0 y0 hy inout
          (hv ▸ avx512_bulk true h token hk alg kw hhk hp j0 inout hbig) hh gs hgs hbig
  · cases hb <;> simp

/-- A VAES kernel seals whole blocks from any counter and accumulator. -/
private theorem seal_blocks_spec (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hg : GcmReady d.alg d.kw g)
    (m : Nat) (c : U32) (xi : gcm.Block) (blocks : Slice U8) (hc : c.val = (1 + m) % 2^32)
    (hl : blocks.length ≤ gcm.limit) :
    mid.aes_gcm.AesGcm.seal_blocks g d.nonce c xi blocks ⦃ r =>
      if r.1 then r.2.2.val.map (·.bv) = gctrEncrypt (inc32 d.j m) (blocks.val.map (·.bv)) d.alg d.kw ∧
        gcm.poly r.2.1 = gcm.hash d (gcm.poly xi) r.2.2.val
      else r.2 = (xi, blocks) ⦄ := by
  unfold mid.aes_gcm.AesGcm.seal_blocks low.x86_64.aes_gcm.seal_blocks
  apply WP.spec_bind (picked hg _)
  intro o ho
  cases o with
  | none => simp
  | some p =>
    obtain ⟨hk, k⟩ := p
    have hbv : (core.num.U32.wrapping_sub c 1#u32).val = m % 2^32 := by
      rw [core.num.U32.wrapping_sub_val_eq, hc]
      simp only [UScalar.size, UScalarTy.numBits, UScalar.ofNatCore_val_eq]
      omega
    simp only [low.x86_64.ghash.Ghash.new, lift, bind_ok]
    apply WP.spec_bind (aes_ctr_counter_block_spec d.nonce (core.num.U32.wrapping_sub c 1#u32))
    intro y0 hy
    simp only [one_store_eq, bind_ok]
    apply WP.spec_bind (ho _ rfl _ _ blocks hy ⟨g.gh, xi⟩ rfl (hl.trans_lt (by decide)))
    rintro ⟨g', out⟩ ⟨-, hout, hp⟩
    have hj : inc32 (gcmCounter d.nonce (core.num.U32.wrapping_sub c 1#u32)) 1 = inc32 d.j m :=
      gcm.counter_block_before d m _ hbv
    rw [hj] at hout
    exact (WP.spec_ok _).2 ⟨hout, hp⟩

/-- Translate each call independently. -/
theorem sealer_methods (d : gcm.Spec) (g : mid.aes_gcm.AesGcm) (hs : SealerReady d.alg d.key g) :
    gcm.Correct d (2^63) (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g)
      (mid.aes_gcm.AesGcm.seal_blocks g d.nonce) := by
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
  · intro m c xi blocks hc _ hl
    exact seal_blocks_spec d g hg m c xi blocks hc hl

/-- The methods over a whole message, from any nonce and counter. -/
theorem sealer_whole (alg : Algorithm) (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm) (hs : SealerReady alg key g) :
    gcm.Whole alg key (2^63) (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g) (mid.aes_gcm.AesGcm.seal_blocks g) where
  steps nonce aad := sealer_methods ⟨alg, key, nonce, aad⟩ g hs
  ctr nonce c input hl :=
    WP.spec_mono (aes_ctr_apply_spec alg key _ hs.2 nonce c input hl) fun _ h => h.trans (gcm.aesCtr_gctr ..)
  secret nonce c input hl :=
    WP.spec_mono (aes_ctr_apply_from_secret_spec alg key _ hs.2 nonce c input hl) fun _ h => h.trans (gcm.aesCtr_gctr ..)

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

end rind.x86_64
