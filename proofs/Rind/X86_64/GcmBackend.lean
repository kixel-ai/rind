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
    · obtain ⟨b, hb⟩ := use_avx512_kernel_total true hk t.zen5 len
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
    obtain ⟨y0, hcb, hy⟩ := counter_block_eq d.h d.nonce
    have hbv : (core.num.U32.wrapping_sub c 1#u32).val = m % 2^32 := by
      rw [core.num.U32.wrapping_sub_val_eq, hc]
      simp only [UScalar.size, UScalarTy.numBits, UScalar.ofNatCore_val_eq]
      omega
    simp only [low.x86_64.ghash.Ghash.new, hcb, lift, bind_ok, load_eq, store_eq,
      core.core_arch.x86.sse2._mm_xor_si128]
    apply WP.spec_bind (ho _ rfl (reverseBytesQuad32 (leBytesToQuad32 (d.nonce.val.map (·.bv) ++
      be32 (core.num.U32.wrapping_sub c 1#u32).val))) _ blocks ?_ ⟨g.gh, xi⟩ rfl (hl.trans_lt (by decide)))
    · rintro ⟨g', out⟩ ⟨-, hout, hp⟩
      rw [gcm.counter_block_before d m _ hbv] at hout
      exact (WP.spec_ok _).2 ⟨hout, hp⟩
    · rw [load_store, hy, ← rev_blockBE (core.num.U128.to_be_bytes _).val, blockBE_to_be, ← s2n.rev_xor,
        ← gcm.set_counter, BitVec.xor_assoc]
      rfl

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

end rind.x86_64
