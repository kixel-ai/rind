module
public import Rind.X86_64.AesCipher
public import Rind.X86_64.Symmetric.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES header protection

`Rind.X86_64.AesKey` proves key expansion and block encryption for the
backends in `RunsAes` against FIPS 197. These theorems compose them through
`mid::aes` to `aead::quic::HeaderProtectionKey` for AES-128 and AES-256, the
key lengths RFC 9001 defines header protection for. `admin/prove` writes the
aarch64, portable and MCU copies of this file.
-/

namespace rind.x86_64
open rind.x86_64.symmetric rind.x86_64.aes

variable {A C Inner State : Type}

/-- An algorithm of the API whose header cipher is AES under `alg`. -/
structure AesQuicAlgorithm {n : Usize}
    (Q : aead.quic.QuicAlgorithm A (mid.aes.Aes C (Std.Array U8 n)) (Std.Array U8 n) Inner State)
    (alg : Algorithm) : Prop where
  cipher : ∃ I, Q.sealedHeaderCipherInst = mid.aes.Aes.Insts.RindAeadQuicSealedHeaderCipher I
  bytes : Q.AlgorithmInst.coreconvertAsRefSelf_KeyBytesSliceU8Inst = Array.Insts.CoreConvertAsRefSlice U8 n
  len : n.val = 4 * nk alg

theorem aes_128_quic :
    AesQuicAlgorithm aead.Aes128Gcm.Insts.RindAeadQuicQuicAlgorithmAesAes128ArrayU816ArrayU816AesGcmState .AES_128 :=
  ⟨⟨_, rfl⟩, rfl, rfl⟩

theorem aes_256_quic :
    AesQuicAlgorithm aead.Aes256Gcm.Insts.RindAeadQuicQuicAlgorithmAesAes256ArrayU832ArrayU832AesGcmState .AES_256 :=
  ⟨⟨_, rfl⟩, rfl, rfl⟩

/-- Header protection's AES algorithms: AES-256 where `long`, and AES-128 otherwise. -/
def quicAes (long : Bool) : Algorithm := if long then .AES_256 else .AES_128

/-- The type that names the algorithm in the API. -/
def QuicName : Bool → Type
  | false => aead.Aes128Gcm
  | true => aead.Aes256Gcm

/-- The cipher that masks its headers. -/
def QuicCipher : Bool → Type
  | false => cipher.Aes128
  | true => cipher.Aes256

/-- The bytes of its key. -/
def quicKeyLen : Bool → Usize
  | false => 16#usize
  | true => 32#usize

/-- Its `aead::quic::QuicAlgorithm`. -/
def quicApi : (long : Bool) → aead.quic.QuicAlgorithm (QuicName long)
    (mid.aes.Aes (QuicCipher long) (Std.Array U8 (quicKeyLen long))) (Std.Array U8 (quicKeyLen long)) aes.mid.aes_gcm.AesGcm aes.mid.gcm_sealer.State
  | false => aead.Aes128Gcm.Insts.RindAeadQuicQuicAlgorithmAesAes128ArrayU816ArrayU816AesGcmState
  | true => aead.Aes256Gcm.Insts.RindAeadQuicQuicAlgorithmAesAes256ArrayU832ArrayU832AesGcmState

theorem quic_api : (long : Bool) → AesQuicAlgorithm (quicApi long) (quicAes long)
  | false => aes_128_quic
  | true => aes_256_quic

variable {n : Usize} {alg : Algorithm}
  {Q : aead.quic.QuicAlgorithm A (mid.aes.Aes C (Std.Array U8 n)) (Std.Array U8 n) Inner State}

/-- `HeaderProtectionKey::expand`, from as many bytes as the algorithm's key,
holds FIPS 197's round keys for them. -/
theorem aes_header_expand (h : RunsAes) (hQ : AesQuicAlgorithm Q alg) (key : Slice U8)
    (hk : key.length = 4 * nk alg) :
    aead.quic.HeaderProtectionKey.expand Q key ⦃ k => AesIs alg (bvs key.val) k.key ⦄ := by
  obtain ⟨e, he⟩ := h.1
  unfold aead.quic.HeaderProtectionKey.expand
  obtain ⟨I, hI⟩ := hQ.cipher
  rw [hI]
  simp only [mid.aes.Aes.Insts.RindAeadQuicSealedHeaderCipher.new]
  unfold mid.aes.Aes.expand
  simp only [he, bind_ok]
  have hx : (do
      let k ← mid.aes.expand_key key
      ok ({ key := k, _algorithm := () } : mid.aes.Aes C (Std.Array U8 n))) ⦃ k => AesIs alg (bvs key.val) k.key ⦄ :=
    WP.spec_bind (expand_key_mode_spec h alg key hk) fun _ hkey => (WP.spec_ok _).2 hkey
  apply WP.spec_bind hx
  intro k hkey
  exact (WP.spec_ok _).2 hkey

/-- `HeaderProtectionKey::new` for AES-128 or AES-256 holds FIPS 197's round
keys for the key's bytes. -/
theorem aes_header_new (h : RunsAes) (long : Bool) (key : Std.Array U8 (quicKeyLen long)) :
    aead.quic.HeaderProtectionKey.new (quicApi long) key ⦃ k => AesIs (quicAes long) (bvs key.val) k.key ⦄ := by
  have hQ := quic_api long
  unfold aead.quic.HeaderProtectionKey.new
  rw [hQ.bytes]
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  apply WP.spec_mono (aes_header_expand h hQ key.to_slice (by rw [← hQ.len]; simp [Slice.length, Std.Array.to_slice]))
  intro k hk
  rwa [Std.Array.val_to_slice] at hk

/-- An AES header-protection key's mask for a sample: RFC 9001's, the first
five bytes of FIPS 197's cipher of the sample under the key, whichever
algorithm the API's types name. -/
theorem aes_header_mask (he : ∃ e, low.entry.Entry.new_secret = ok e) (long : Bool)
    (key : List (BitVec 8)) (k : _) (hk : AesIs alg key k) (sample : Std.Array U8 16#usize) :
    aead.quic.HeaderProtectionKey.mask (quicApi long) { key := k, _algorithm := () } sample ⦃ mask =>
      bvs mask.val = aesHeaderMask alg key (bvs sample.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold aead.quic.HeaderProtectionKey.mask
  obtain ⟨I, hI⟩ := (quic_api long).cipher
  rw [hI]
  simp only [mid.aes.Aes.Insts.RindAeadQuicSealedHeaderCipher.mask]
  unfold mid.aes.Aes.header_protection_mask low.ct.public_slice
  simp only [he, Array.to_slice_mut,
  -- COPY-BEGIN x86_64
    uncurry_apply_pair, Array.from_slice_self, lift, bind_ok, aes_encrypt_low alg key k hk]
  generalize hq : aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 (bvs sample.val)) = q
  have byte (j : Nat) (hj : j < (q.setWidth 64).toLEBytes.length) :
      (q.setWidth 64).toLEBytes[j] = q.extractLsb' (8 * j) 8 := by
    have hj8 : j < 8 := by simpa using hj
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ hj hi (by omega)]
    simp [BitVec.getLsbD_eq_getElem, show 8 * j + i < 128 by omega]
  step*
  rw [aesHeaderMask, aesBlock, hq]
  apply List.ext_getElem (by simp [Std.Array.make, bvs, leQuad32ToBytes])
  intro j hj _
  have hj5 : j < 5 := by simpa [Std.Array.make, bvs] using hj
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals simp [Std.Array.make, bvs, i1_post, i2_post, i3_post, i4_post, i5_post, core.num.U64.to_le_bytes, byte, leQuad32ToBytes]
  -- COPY-END x86_64
  /- COPY-BEGIN not-x86_64
    uncurry_apply_pair, Array.from_slice_self, lift, bind_ok, aes_encrypt alg key k hk]
  have hl : (storeBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key)
      (leBytesToQuad32 (bvs sample.val)))).val.length = 16 := (storeBytes _).property
  step*
  rw [aesHeaderMask, aesBlock, ← store_bytes]
  apply List.ext_getElem (by simp [Std.Array.make, bvs, hl])
  intro j hj _
  have hj5 : j < 5 := by simpa [Std.Array.make, bvs] using hj
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals simp [Std.Array.make, bvs, i_post, i1_post, i2_post, i3_post, i4_post]
  COPY-END not-x86_64 -/

end rind.x86_64
