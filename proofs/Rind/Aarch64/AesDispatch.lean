module
public import Rind.Aarch64.AesKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.aarch64
open rind.aarch64.symmetric

/-- Either result of the public CPU test selects a verified path. -/
def RunsAes : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ opt, low.aarch64.cpu.HaveCryptoExt.check = ok opt)

def EncKeyIs (alg : Algorithm) (kw : List (BitVec 32)) (k : mid.aes.Aes) : Prop :=
  (∃ hk, k = .Hw hk ∧ HwKeyIs alg kw hk) ∨ k = .Vpaes ⟨alg, kw⟩

def AesIs (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) : Prop :=
  key.length = 4 * nk alg ∧ EncKeyIs alg (seqNat8ToSeqNat32LE key) k

def AesDecIs (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesDecKey) : Prop :=
  (∃ hk, k = .Hw hk ∧ HwDecKeyIs alg (seqNat8ToSeqNat32LE key) hk) ∨
    k = .Vpaes ⟨alg, seqNat8ToSeqNat32LE key⟩

theorem encrypt_dispatch (alg : Algorithm) (kw : List (BitVec 32)) (k : mid.aes.Aes)
    (hk : EncKeyIs alg kw k) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesKey.encrypt_block k b = ok (storeBytes (aesEncrypt alg kw (loadBytes b.val))) := by
  rcases hk with ⟨hwk, rfl, hwk_is⟩ | rfl
  · exact hw_encrypt_block hwk alg _ hwk_is b
  · rfl

theorem aes_encrypt (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k)
    (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesKey.encrypt_block k b =
      ok (storeBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 (bvs b.val)))) :=
  encrypt_dispatch alg _ k hk.2 b

theorem aes_decrypt (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesDecKey)
    (hk : AesDecIs alg key k) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesDecKey.decrypt_block k b =
      ok (storeBytes (aesDecrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val))) := by
  rcases hk with ⟨hwk, rfl, hwk_is⟩ | rfl
  · exact hw_decrypt_block_spec hwk alg _ hwk_is b
  · rfl

theorem aes_dec_new_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    low.aarch64.aes.AesDecKey.new key ⦃ k => AesDecIs alg (bvs key.val) k ⦄ := by
  obtain ⟨he, _ | tok, hc⟩ := h
  · cases alg <;> simp [nk] at hk <;>
      simp [low.aarch64.aes.AesDecKey.new, hc, hk, low.aarch64.vpaes_armv8.VpaesDecKey.new,
        low.aarch64.vpaes_armv8.expand, WP.spec_ok, AesDecIs, bvs]
  · exact WP.spec_mono (dec_key_new_spec ⟨he, tok, hc⟩ alg key hk) fun _ h => .inl h

/-- `expand_copy` passes `AesKey::new` its key unchanged. -/
theorem expand_copy_eq (n : Usize) (key : Slice U8) (hn : n.val ≤ 32) (hk : key.length = n.val) :
    mid.aes.expand_copy n key = low.aarch64.aes.AesKey.new key := by
  have h1 : n.val ≤ (Std.Array.repeat 32#usize 0#u8).to_slice.length := by simpa using hn
  simp only [mid.aes.expand_copy, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h1, ite_true, bind_ok,
    core.slice.Slice.copy_from_slice, low.ct.secret_slice]
  simp
  split
  · simp only [bind_ok]
  · rename_i hne
    exact absurd (by apply UScalar.eq_of_val_eq; simpa [List.slice, hn] using hk.symm) hne

/-- `mid::aes::expand_key` passes `AesKey::new` its key unchanged. -/
theorem expand_key_eq (key : Slice U8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    mid.aes.expand_key key = low.aarch64.aes.AesKey.new key := by
  rcases hk with hk | hk | hk
  · rw [expand_key_16_eq key hk]; exact expand_copy_eq _ key (by simp) (by simpa using hk)
  · rw [expand_key_24_eq key hk]; exact expand_copy_eq _ key (by simp) (by simpa using hk)
  · rw [expand_key_32_eq key hk]; exact expand_copy_eq _ key (by simp) (by simpa using hk)

theorem vpaes_expand (hc : low.aarch64.cpu.HaveCryptoExt.check = ok none)
    (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key = ok (.Vpaes ⟨alg, seqNat8ToSeqNat32LE (bvs key.val)⟩) := by
  rw [expand_key_eq key (by cases alg <;> simp only [nk] at hk <;> omega)]
  cases alg <;> simp [nk] at hk <;>
    simp [low.aarch64.aes.AesKey.new, hc, hk, low.aarch64.vpaes_armv8.VpaesKey.new,
      low.aarch64.vpaes_armv8.expand, bvs]

theorem aes_expand_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => AesIs alg (bvs key.val) k ⦄ := by
  have hl : (bvs key.val).length = 4 * nk alg := by simp [bvs, hk]
  obtain ⟨he, _ | tok, hc⟩ := h
  · rw [vpaes_expand hc alg key hk, WP.spec_ok]
    exact ⟨hl, .inr rfl⟩
  have h : RunsAesHw := ⟨he, tok, hc⟩
  cases alg
  · exact WP.spec_mono (expand_key128_spec h key (by simpa [nk] using hk))
      fun k ⟨k128, hk1, hk2⟩ => ⟨hl, .inl ⟨_, hk1, rfl, hk2⟩⟩
  · exact WP.spec_mono (expand_key192_spec h key (by simpa [nk] using hk))
      fun k ⟨k192, hk1, hk2⟩ => ⟨hl, .inl ⟨_, hk1, rfl, hk2⟩⟩
  · exact WP.spec_mono (expand_key256_spec h key (by simpa [nk] using hk))
      fun k ⟨k256, hk1, hk2⟩ => ⟨hl, .inl ⟨_, hk1, rfl, hk2⟩⟩

end rind.aarch64
