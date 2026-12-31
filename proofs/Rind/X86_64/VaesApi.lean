module
public import Rind.X86_64.VaesUpdate
public import Rind.X86_64.AeadApi
public import Rind.X86_64.AesGcmAead
import Rind.Parts
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd

/-! # Separate-tag AES-GCM through the AVX2 and AVX-512 kernels -/

namespace rind.x86_64
open rind.x86_64.aes rind.x86_64.symmetric
open low.x86_64.aes_gcm_vaes

/-- One part of associated data runs the kernels that read it from one slice. -/
private theorem sole_one {parts : Slice (Slice U8)} {aad : Slice U8} (h : parts.val = [aad]) :
    mid.util.sole_part parts ⦃ o => o = some aad ⦄ := by
  unfold mid.util.sole_part
  apply WP.spec_mono (sole_part_spec parts)
  rintro (_ | s) ⟨hnone, hsome⟩
  · have := hnone rfl; simp [h] at this
  · obtain ⟨hs, -⟩ := hsome s rfl
    rw [joined_one aad parts h] at hs
    rw [Slice.ext _ _ hs]

/-- Separate-tag seal under one slice of AAD rejects invalid lengths and
otherwise implements AES-GCM. -/
abbrev AesGcmSealSpec (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad inout : Slice U8) : Prop :=
  ∀ {A : Type} {n : Usize} {I : aead.Algorithm A (Std.Array U8 n) mid.aes_gcm.AesGcm mid.gcm_sealer.State},
    GcmAlgorithm I alg → ∀ parts : Slice (Slice U8), parts.val = [aad] →
    aead.Key.seal_in_place_separate_tag I g nonce parts inout ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        ∃ tag : aead.Tag, r.1 = .Ok tag ∧ r.2.length = inout.length ∧
          (bvs r.2.val, bvs tag.val) =
            gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄

/-- Lift the mid-level encryption contract to the separate-tag AEAD API. -/
theorem aes_gcm_seal_of_encrypt (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad inout : Slice U8)
    (hencrypt : ∀ tag, g.encrypt nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
          (bvs r.2.1.val, bvs r.2.2.val) = gcmEncrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄) :
    AesGcmSealSpec g alg raw nonce aad inout := by
  intro A n I hI parts hp
  refine key_seal I g nonce parts inout ?_
  rw [hI.cipher]
  change mid.gcm_sealer.seal g nonce parts inout _ ⦃ _ ⦄
  unfold mid.gcm_sealer.seal
  apply WP.spec_bind (sole_one hp)
  rintro _ rfl
  apply WP.spec_mono (hencrypt _)
  intro r hr
  unfold CipherSeals
  split at hr
  · rw [ite_eq_left (by assumption)]; exact ⟨hr.1, hr.2.1⟩
  · rw [ite_eq_right (by assumption)]; exact hr

/-- Separate-tag open under one slice of AAD implements AES-GCM and clears the
buffer on authentication failure. -/
abbrev AesGcmOpenSpec (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8) : Prop :=
  ∀ {A : Type} {n : Usize} {I : aead.Algorithm A (Std.Array U8 n) mid.aes_gcm.AesGcm mid.gcm_sealer.State},
    GcmAlgorithm I alg → ∀ parts : Slice (Slice U8), parts.val = [aad] →
    aead.Key.open_in_place_separate_tag I g nonce parts tag inout ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then r.1 = .Err .WrongLength ∧ r.2 r.1 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
        if o.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bvs p.val = o.1 ∧ ∀ s, r.2 (.Ok s) = s
        else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate inout.length 0#u8 ⦄

/-- Lift the mid-level decryption contract to the separate-tag AEAD API. -/
theorem aes_gcm_open_of_decrypt (g : mid.aes_gcm.AesGcm) (alg : Algorithm) (raw : List (BitVec 8))
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8)
    (hdecrypt : g.decrypt nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let o := gcmDecrypt alg raw (bvs nonce.val) (bvs inout.val) (bvs aad.val) (bvs tag.val)
        if o.2 then r.1 = .Ok () ∧ bvs r.2.val = o.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄) :
    AesGcmOpenSpec g alg raw nonce aad tag inout := by
  intro A n I hI parts hp
  refine key_open_separate I g nonce parts tag inout ?_
  rw [hI.cipher]
  change mid.gcm_sealer.open g nonce parts inout tag ⦃ _ ⦄
  unfold mid.gcm_sealer.open
  apply WP.spec_bind (sole_one hp)
  rintro _ rfl
  exact hdecrypt

/-- Separate-tag sealing on the AVX2 tier from the naked encrypt update contract. -/
theorem aes_gcm_seal_avx2_of_bulk (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (vaes : VaesKernel) (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (ht : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) vaes.lowPowers)
    (nonce : aead.Nonce) (aad inout : Slice U8)
    (hbulk : ∀ j0, inout.length < 2 ^ 61 → 256#usize ≤ inout.len →
      VaesBulkSpec true vaes hk alg (seqNat8ToSeqNat32LE raw) j0 inout) :
    AesGcmSealSpec ⟨.Hw hk, .VaesAvx2 vaes vale⟩ alg raw nonce aad inout :=
  aes_gcm_seal_of_encrypt ⟨.Hw hk, .VaesAvx2 vaes vale⟩ alg raw nonce aad inout fun tag => by
    have hg : ClmulOf (.VaesAvx2 vaes vale) vaes.lowPowers := .inr (.inr ⟨vaes, vale, rfl, rfl⟩)
    simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
      aes_gcm_encrypt_avx2 he alg _ hk _ vaes vale rfl hw ht nonce aad inout tag
        (fun j0 y0 hy hin h => vaes_cipher_of_bulk true vaes hk alg _ hw _ j0 y0 hy inout
          (hbulk j0 hin h) (hg.hashes (small_toPoly _) ht))

/-- Separate-tag opening on AVX2 from the naked decrypt update contract and
Vale's prepared key for short opens. -/
theorem aes_gcm_open_separate_tag_avx2_of_bulk (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (vaes : VaesKernel) (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (hv : alg ≠ .AES_192 → KernelKeys alg hk (seqNat8ToSeqNat32LE raw) vale)
    (ht : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) vaes.lowPowers)
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8)
    (hbulk : ∀ j0, inout.length < 2 ^ 61 → 256#usize ≤ inout.len →
      VaesBulkSpec false vaes hk alg (seqNat8ToSeqNat32LE raw) j0 inout) :
    AesGcmOpenSpec ⟨.Hw hk, .VaesAvx2 vaes vale⟩ alg raw nonce aad tag inout :=
  aes_gcm_open_of_decrypt ⟨.Hw hk, .VaesAvx2 vaes vale⟩ alg raw nonce aad tag inout (by
    have hg : ClmulOf (.VaesAvx2 vaes vale) vaes.lowPowers := .inr (.inr ⟨vaes, vale, rfl, rfl⟩)
    simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
      aes_gcm_decrypt_avx2 he hheld alg _ hk _ vaes vale rfl hw hv ht nonce aad inout tag
        (fun j0 y0 hy hin h => vaes_cipher_of_bulk false vaes hk alg _ hw _ j0 y0 hy inout
          (hbulk j0 hin h) (hg.hashes (small_toPoly _) ht)))

/-- Separate-tag sealing on the AVX-512 tier from the naked encrypt update contract. -/
theorem aes_gcm_seal_avx512_of_bulk (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (t : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) t)
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) t.vaes.lowPowers)
    (nonce : aead.Nonce) (aad inout : Slice U8)
    (hbulk : ∀ j0, inout.length < 2 ^ 61 → low.x86_64.aes_gcm.use_avx512_kernel t.zen5 inout.len = ok true →
      VaesBulkSpec true t.vaes hk alg (seqNat8ToSeqNat32LE raw) j0 inout) :
    AesGcmSealSpec ⟨.Hw hk, .Avx512 t⟩ alg raw nonce aad inout :=
  aes_gcm_seal_of_encrypt ⟨.Hw hk, .Avx512 t⟩ alg raw nonce aad inout fun tag => by
    simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
      aes_gcm_encrypt_avx512 he hk alg _ hw t ht htc nonce aad inout tag
        (fun j0 y0 hy hin h => vaes_cipher_of_bulk true t.vaes hk alg _ hw _ j0 y0 hy inout
          (hbulk j0 hin h) (avx512_hashes (small_toPoly _) ht htc))

/-- Separate-tag opening on the AVX-512 tier from the naked decrypt update contract. -/
theorem aes_gcm_open_separate_tag_avx512_of_bulk (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (t : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) t)
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) t.vaes.lowPowers)
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8)
    (hbulk : ∀ j0, inout.length < 2 ^ 61 → low.x86_64.aes_gcm.use_avx512_kernel t.zen5 inout.len = ok true →
      VaesBulkSpec false t.vaes hk alg (seqNat8ToSeqNat32LE raw) j0 inout) :
    AesGcmOpenSpec ⟨.Hw hk, .Avx512 t⟩ alg raw nonce aad tag inout :=
  aes_gcm_open_of_decrypt ⟨.Hw hk, .Avx512 t⟩ alg raw nonce aad tag inout (by
    simpa only [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)] using
      aes_gcm_decrypt_avx512 he hheld hk alg _ hw t ht htc nonce aad inout tag
        (fun j0 y0 hy hin h => vaes_cipher_of_bulk false t.vaes hk alg _ hw _ j0 y0 hy inout
          (hbulk j0 hin h) (avx512_hashes (small_toPoly _) ht htc)))

/-- Separate-tag sealing on the AVX2 tier, whose VAES kernel's table is made
from the hash key `h`. -/
theorem aes_gcm_seal_avx2 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (h : U128) (token : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (hh : toPoly h.bv = polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
    (ht : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
      (initialized h (.Avx2 token)).lowPowers)
    (nonce : aead.Nonce) (aad inout : Slice U8) :
    AesGcmSealSpec ⟨.Hw hk, .VaesAvx2 (initialized h (.Avx2 token)) vale⟩ alg raw nonce aad inout :=
  aes_gcm_seal_avx2_of_bulk he hk alg raw hw hlen _ vale ht nonce aad inout
    fun j0 hin _ => avx2_bulk true h token hk alg _ hw hh j0 inout (by omega)

/-- Separate-tag opening on the AVX2 tier, whose VAES kernel's table is made
from the hash key `h`, with Vale's prepared key for short opens. -/
theorem aes_gcm_open_separate_tag_avx2 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (h : U128) (token : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (hv : alg ≠ .AES_192 → KernelKeys alg hk (seqNat8ToSeqNat32LE raw) vale)
    (hh : toPoly h.bv = polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
    (ht : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
      (initialized h (.Avx2 token)).lowPowers)
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8) :
    AesGcmOpenSpec ⟨.Hw hk, .VaesAvx2 (initialized h (.Avx2 token)) vale⟩ alg raw nonce aad tag inout :=
  aes_gcm_open_separate_tag_avx2_of_bulk he hheld hk alg raw hw hlen _ vale hv ht nonce aad tag inout
    fun j0 hin _ => avx2_bulk false h token hk alg _ hw hh j0 inout (by omega)

/-- Separate-tag sealing on the AVX-512 tier, whose VAES kernel's table is
made from the hash key `h`. -/
theorem aes_gcm_seal_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (t : low.x86_64.ghash.GhashTableAvx512) (h : U128) (token : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (hv : t.vaes = initialized h (.Avx512 token))
    (hh : toPoly h.bv = polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) t.vaes.lowPowers)
    (nonce : aead.Nonce) (aad inout : Slice U8) :
    AesGcmSealSpec ⟨.Hw hk, .Avx512 t⟩ alg raw nonce aad inout :=
  aes_gcm_seal_avx512_of_bulk he hk alg raw hw hlen t (hh ▸ avx512Powers_of t h token hv) htc nonce aad inout
    fun j0 hin _ => hv ▸ avx512_bulk true h token hk alg _ hw hh j0 inout (by omega)

/-- Separate-tag opening on the AVX-512 tier, whose VAES kernel's table is
made from the hash key `h`. -/
theorem aes_gcm_open_separate_tag_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (raw : List (BitVec 8))
    (hw : HwKeyIs alg (seqNat8ToSeqNat32LE raw) hk) (hlen : raw.length = 4 * nk alg)
    (t : low.x86_64.ghash.GhashTableAvx512) (h : U128) (token : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (hv : t.vaes = initialized h (.Avx512 token))
    (hh : toPoly h.bv = polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0)))
    (htc : TableFor (polyLE (aesEncrypt alg (seqNat8ToSeqNat32LE raw) (mkfour 0 0 0 0))) t.vaes.lowPowers)
    (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag) (inout : Slice U8) :
    AesGcmOpenSpec ⟨.Hw hk, .Avx512 t⟩ alg raw nonce aad tag inout :=
  aes_gcm_open_separate_tag_avx512_of_bulk he hheld hk alg raw hw hlen t (hh ▸ avx512Powers_of t h token hv) htc
    nonce aad tag inout fun j0 hin _ => hv ▸ avx512_bulk false h token hk alg _ hw hh j0 inout (by omega)

/--
info: 'rind.x86_64.aes_gcm_seal_avx2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.aesni,
 sysv_x86_64_call.ghashclmul,
 sysv_x86_64_call.vaesupdate]
-/
#guard_msgs in
#print axioms aes_gcm_seal_avx2

/--
info: 'rind.x86_64.aes_gcm_seal_avx512' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.aesni,
 sysv_x86_64_call.ghashclmul,
 sysv_x86_64_call.vaesupdate]
-/
#guard_msgs in
#print axioms aes_gcm_seal_avx512

/--
info: 'rind.x86_64.aes_gcm_open_separate_tag_avx512' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.aesni,
 rind.x86_64.sysv_x86_64_call.compare,
 sysv_x86_64_call.ghashclmul,
 sysv_x86_64_call.vaesupdate]
-/
#guard_msgs in
#print axioms aes_gcm_open_separate_tag_avx512

end rind.x86_64
