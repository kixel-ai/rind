module
public import Rind.Slice
public import Rind.X86_64.AesKey
public import Rind.X86_64.CipherConstants
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-! # AES key expansion and block encryption through the cipher API -/

namespace rind.x86_64
open rind.x86_64.aes

theorem store_bytes (q : BitVec 128) : bvs (storeBytes q).val = leQuad32ToBytes q := by
  simp [storeBytes, Std.Array.from_val, Function.comp_def, bvs]

/-- A `cipher::Aes` key is refused unless it is the algorithm's length, and
otherwise holds FIPS 197's round keys for its bytes. -/
theorem aes_new (h : RunsAes) (alg : Algorithm) (algorithm : cipher.Algorithm)
    (hlen : algorithm.key_len.val = 4 * nk alg) (key : Slice U8) :
    mid.aes.Aes.new algorithm key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok k ∧ AesIs alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  have he := h.1
  obtain ⟨e, he⟩ := he
  unfold mid.aes.Aes.new
  rw [he, bind_ok]
  by_cases hk : key.length = 4 * nk alg
  · have hne : ¬ (Slice.len key != algorithm.key_len) = true := by
      simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac
    simp only [hne, ite_eq_left hk]
    apply WP.spec_bind (expand_key_mode_spec h alg key hk)
    intro k hkey
    exact (WP.spec_ok _).2 ⟨k, rfl, hkey⟩
  · have hne : (Slice.len key != algorithm.key_len) = true := by
      simp only [bne_iff_ne, ne_eq]; intro he; apply hk; rw [← hlen, ← he]; simp
    simp only [hne, ite_true, ite_eq_right hk, WP.spec_ok]

/-- `cipher::Aes::encrypt_block` replaces the block with FIPS 197's cipher of
it under the key. -/
theorem aes_encrypt_block (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k) (block : Std.Array U8 16#usize) :
    mid.aes.Aes.encrypt_block k block ⦃ out => bvs out.val = aesBlock alg key (bvs block.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes.Aes.encrypt_block
  simp only [he, bind_ok, lift, low.ct.secret_slice, low.ct.public_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, aes_encrypt alg key k hk,
    WP.spec_ok]
  rw [store_bytes, aesBlock]

end rind.x86_64
