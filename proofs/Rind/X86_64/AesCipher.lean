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
theorem aes_new (h : RunsAes) (alg : Algorithm) {A KeyBytes : Type}
    (algorithm : cipher.Algorithm A KeyBytes)
    (key : KeyBytes) (hkey : ∃ s : Slice U8,
      algorithm.coreconvertAsRefSelf_KeyBytesSliceU8Inst.as_ref key = Result.ok s ∧
      s.length = 4 * nk alg) :
    mid.aes.Aes.new algorithm key ⦃ r =>
      ∃ (s : Slice U8) (k : mid.aes.Aes A KeyBytes),
        algorithm.coreconvertAsRefSelf_KeyBytesSliceU8Inst.as_ref key = Result.ok s ∧
        r = k ∧ AesIs alg (bvs s.val) k.key ⦄ := by
  obtain ⟨e, he⟩ := h.1
  obtain ⟨s, hs, hlen⟩ := hkey
  unfold mid.aes.Aes.new
  rw [he, hs, bind_ok]
  simp only [bind_ok]
  apply WP.spec_bind (expand_key_mode_spec h alg s hlen)
  intro ak hak
  exact (WP.spec_ok _).2 ⟨s, { key := ak, _algorithm := () }, rfl, rfl, hak⟩

/-- `cipher::Aes::encrypt_block` replaces the block with FIPS 197's cipher of
it under the key. -/
theorem aes_encrypt_block (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    {A KeyBytes : Type} (algorithm : cipher.Algorithm A KeyBytes) (key : List (BitVec 8))
    (k : mid.aes.Aes A KeyBytes)
    (hk : AesIs alg key k.key) (block : Std.Array U8 16#usize) :
    mid.aes.Aes.encrypt_block algorithm k block ⦃ out => bvs out.val = aesBlock alg key (bvs block.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes.Aes.encrypt_block
  simp only [he, bind_ok, lift, low.ct.secret_slice, low.ct.public_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, aes_encrypt alg key k.key hk,
    WP.spec_ok]
  rw [store_bytes, aesBlock]

end rind.x86_64
