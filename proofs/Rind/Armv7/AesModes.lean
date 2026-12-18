module
public import Rind.Armv7.AesGcm
public import Rind.Armv7.AesNohwInverse
public import Rind.Armv7.CtrBlocks
public import Rind.Armv7.AesQuicDispatch
public import Rind.AesKw
public import Rind.AesModesBytes
public import Rind.Slice
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# ARMv7 AES on every tier

The translated AES block and QUIC header-protection operations compute FIPS
197's cipher on a CPU with the crypto extension, whose routines
`Rind.Armv7.AesHw` restates, on one with NEON but not the crypto extension,
whose vpaes and bsaes routines `Rind.Armv7.AesNeon` restates, and on one
with neither, whose bitsliced Rust `Rind.Armv7.AesNohwCtr` and
`Rind.Armv7.AesNohwInverse` prove. The
backend's CTR dispatcher composes each tier's routines with the SP 800-38A
byte specification, NEON's CTR through the split
`Rind.Armv7.AesGcm`'s `neon_ctr32_vale` proves. Both CBC directions are in
`Rind.Armv7.AesModesCbc`, over the `Armv7.Aes` translation family.
`Rind.Armv7.AesModesApi` composes the cipher API over these theorems.
-/

namespace rind.armv7

open low.arm.aes (AesKey AesDecKey)

/-- The expanded key is the crypto extension's schedule for these key bytes,
NEON's schedules of them, or the bitsliced schedule of them. -/
def ModeKeyIs (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey) : Prop :=
  (∃ hw, k = .Hw hw ∧ hwRoundKeys hw = keyToRoundKeys alg (seqNat8ToSeqNat32LE key)) ∨
    (∃ nk, k = .Neon nk ∧ NeonKeyed alg (seqNat8ToSeqNat32LE key) nk) ∨
    ∃ p, k = .Portable p ∧ Keyed alg (seqNat8ToSeqNat32LE key) p

/-- The key holds the equivalent inverse schedule in the selected backend's
representation or, on the bitsliced tier, which runs the inverse cipher, the
cipher's schedule. -/
def ModeDecKeyIs (alg : Algorithm) (key : List (BitVec 8)) (k : AesDecKey) : Prop :=
  (∃ hw, k = .Hw hw ∧ (hwDecRoundKeys hw).reverse =
    eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE key))) ∨
    (∃ nk, k = .Neon nk ∧ NeonDecKeyed alg (seqNat8ToSeqNat32LE key) nk) ∨
    ∃ p, k = .Portable p ∧ Keyed alg (seqNat8ToSeqNat32LE key) p

/-- The CPU checks return: they find the crypto extension, or else report
whether the CPU has NEON. -/
def CpuChecks : Prop :=
  (∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)) ∨
    (low.arm.cpu.HaveCryptoExt.check = ok none ∧ ∃ o, low.arm.cpu.HaveNeon.check = ok o)

/-- The entry guard and the CPU checks return. -/
def RunsAes : Prop := (∃ e, low.entry.Entry.new_secret = ok e) ∧ CpuChecks

private theorem keyLen_of_length (alg : Algorithm) (n : Nat) (h : n = 4 * nk alg) : KeyLen alg n := by
  cases alg <;> simp_all [KeyLen, nk]

/-- A valid raw key expands to FIPS 197's encryption schedule. -/
theorem mode_key_new (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length) (hc : CpuChecks) :
    AesKey.new key ⦃ k => ModeKeyIs alg (bvs key.val) k ⦄ := by
  rcases hc with ⟨t, ht⟩ | ⟨hn, o, ho⟩
  · simp only [AesKey.new, ht, bind_ok]
    apply WP.spec_bind (aes_hw_key_new_vale alg key hk t)
    intro hw h
    exact (WP.spec_ok _).2 (.inl ⟨hw, rfl, h⟩)
  rcases o with _ | t
  · simp only [AesKey.new, hn, ho, bind_ok]
    apply WP.spec_bind (aes_key_new_spec alg key hk)
    intro p h
    exact (WP.spec_ok _).2 (.inr (.inr ⟨p, rfl, h⟩))
  · simp only [AesKey.new, hn, ho, bind_ok]
    apply WP.spec_bind (neon_key_new_vale alg key hk t)
    intro nk h
    exact (WP.spec_ok _).2 (.inr (.inl ⟨nk, rfl, h⟩))

/-- A valid raw key expands to FIPS 197's equivalent inverse schedule. -/
theorem mode_dec_key_new (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length)
    (hc : CpuChecks) :
    AesDecKey.new key ⦃ k => ModeDecKeyIs alg (bvs key.val) k ⦄ := by
  rcases hc with ⟨t, ht⟩ | ⟨he, o, ho⟩
  · simp only [AesDecKey.new, ht, bind_ok]
    apply WP.spec_bind (aes_hw_dec_key_new_vale alg key hk t)
    intro hw h
    exact (WP.spec_ok _).2 (.inl ⟨hw, rfl, h⟩)
  rcases o with _ | t
  · simp only [AesDecKey.new, he, ho, bind_ok]
    apply WP.spec_bind (dec_key_new_spec alg key hk)
    intro p h
    exact (WP.spec_ok _).2 (.inr (.inr ⟨p, rfl, h⟩))
  · simp only [AesDecKey.new, he, ho, bind_ok]
    apply WP.spec_bind (neon_dec_key_new_vale alg key hk t)
    intro nk h
    exact (WP.spec_ok _).2 (.inr (.inl ⟨nk, rfl, h⟩))

private theorem expand_copy_eq (n : Usize) (key : Slice U8) (hn : n.val ≤ 32) (hk : key.length = n.val) :
    mid.aes.expand_copy n key = AesKey.new key := by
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

private theorem expand_key_eq (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key = AesKey.new key := by
  have hlen : key.len.val = 4 * nk alg := hk
  cases alg
  · have h : key.len = 16#usize := by simp [nk] at hlen; scalar_tac
    unfold mid.aes.expand_key
    simp (config := { decide := true }) [h, expand_copy_eq 16#usize key (by decide) (by simpa [nk] using hk)]
  · have h : key.len = 24#usize := by simp [nk] at hlen; scalar_tac
    unfold mid.aes.expand_key
    simp (config := { decide := true }) [h, expand_copy_eq 24#usize key (by decide) (by simpa [nk] using hk)]
  · have h : key.len = 32#usize := by simp [nk] at hlen; scalar_tac
    unfold mid.aes.expand_key
    simp (config := { decide := true }) [h, expand_copy_eq 32#usize key (by decide) (by simpa [nk] using hk)]

private theorem expand_dec_copy_eq (n : Usize) (key : Slice U8) (hn : n.val ≤ 32) (hk : key.length = n.val) :
    mid.aes.expand_dec_copy n key = AesDecKey.new key := by
  have h1 : n.val ≤ (Std.Array.repeat 32#usize 0#u8).to_slice.length := by simpa using hn
  simp only [mid.aes.expand_dec_copy, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h1, ite_true, bind_ok,
    core.slice.Slice.copy_from_slice, low.ct.secret_slice]
  simp
  split
  · simp only [bind_ok]
  · rename_i hne
    exact absurd (by apply UScalar.eq_of_val_eq; simpa [List.slice, hn] using hk.symm) hne

private theorem expand_dec_key_eq (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_dec_key key = AesDecKey.new key := by
  have hlen : key.len.val = 4 * nk alg := hk
  cases alg
  · have h : key.len = 16#usize := by simp [nk] at hlen; scalar_tac
    unfold mid.aes.expand_dec_key
    simp (config := { decide := true }) [h, expand_dec_copy_eq 16#usize key (by decide) (by simpa [nk] using hk)]
  · have h : key.len = 24#usize := by simp [nk] at hlen; scalar_tac
    unfold mid.aes.expand_dec_key
    simp (config := { decide := true }) [h, expand_dec_copy_eq 24#usize key (by decide) (by simpa [nk] using hk)]
  · have h : key.len = 32#usize := by simp [nk] at hlen; scalar_tac
    unfold mid.aes.expand_dec_key
    simp (config := { decide := true }) [h, expand_dec_copy_eq 32#usize key (by decide) (by simpa [nk] using hk)]

/-- The mid-level constructor expands the original key bytes on every tier. -/
theorem expand_key_mode_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => ModeKeyIs alg (bvs key.val) k ⦄ := by
  rw [expand_key_eq alg key hk]
  exact mode_key_new alg key (keyLen_of_length alg _ hk) h.2

/-- The mid-level constructor expands the original key bytes on every tier. -/
theorem expand_dec_key_spec (hc : CpuChecks) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_dec_key key ⦃ k => ModeDecKeyIs alg (bvs key.val) k ⦄ := by
  rw [expand_dec_key_eq alg key hk]
  exact mode_dec_key_new alg key (keyLen_of_length alg _ hk) hc

/-- A block key has a valid length and holds the schedule for its bytes. -/
def AesIs (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) : Prop :=
  key.length = 4 * nk alg ∧ ModeKeyIs alg key k

/-- The constructor checks the algorithm's key length before expanding it. -/
theorem aes_new (h : RunsAes) (alg : Algorithm) (algorithm : cipher.Algorithm)
    (hlen : algorithm.key_len.val = 4 * nk alg) (key : Slice U8) :
    mid.aes.Aes.new algorithm key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok k ∧ AesIs alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  obtain ⟨⟨e, he⟩, hc⟩ := h
  unfold mid.aes.Aes.new
  rw [he, bind_ok]
  by_cases hk : key.length = 4 * nk alg
  · have hne : ¬ (Slice.len key != algorithm.key_len) = true := by
      simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac
    simp only [hne, ite_eq_left hk, expand_key_eq alg key hk]
    apply WP.spec_bind (mode_key_new alg key (keyLen_of_length alg _ hk) hc)
    intro k h
    exact (WP.spec_ok _).2 ⟨k, rfl, by simp [hk], h⟩
  · have hne : (Slice.len key != algorithm.key_len) = true := by
      simp only [bne_iff_ne, ne_eq]; intro he; apply hk; rw [← hlen, ← he]; simp
    simp only [hne, ite_true, ite_eq_right hk, WP.spec_ok]

private theorem bytes_of_load (b : Std.Array U8 16#usize) :
    leQuad32ToBytes (loadBytes b.val) = bvs b.val := by
  exact leQuad32ToBytes_leBytesToQuad32 _ (by simp)

private theorem mode_encrypt_block (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey)
    (hk : ModeKeyIs alg key k) (b : Std.Array U8 16#usize) :
    AesKey.encrypt_block k b ⦃ r => bvs r.val = aesBlock alg key (bvs b.val) ⦄ := by
  have he : ∀ r : Std.Array U8 16#usize, loadBytes r.val = aesEncrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val) →
      bvs r.val = aesBlock alg key (bvs b.val) := by
    intro r hr
    rw [← bytes_of_load r, hr, aesBlock]
    rfl
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩ | ⟨p, rfl, h⟩
  · exact WP.spec_mono (aes_hw_encrypt_block_vale alg _ hw h b) he
  · exact WP.spec_mono (neon_encrypt_block_vale alg _ nk h b) he
  · exact WP.spec_mono (aes_key_encrypt_block_spec alg _ p h b)
      fun r hr => he r (by rwa [blockQ_load, blockQ_load] at hr)

/-- Block encryption replaces the input block with FIPS 197's cipher. -/
theorem aes_encrypt_block (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k) (block : Std.Array U8 16#usize) :
    mid.aes.Aes.encrypt_block k block ⦃ out => bvs out.val = aesBlock alg key (bvs block.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes.Aes.encrypt_block
  simp only [he, bind_ok, lift, low.ct.secret_slice, low.ct.public_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self]
  apply WP.spec_bind (mode_encrypt_block alg key k hk.2 block)
  intro out hout
  exact (WP.spec_ok _).2 hout

/-! ## The header-protection API, through the modelled dispatch -/

/-- An AES header-protection key is refused unless it is the algorithm's
length, and otherwise holds FIPS 197's round keys for its bytes. -/
theorem aes_header_new (h : RunsAes) (alg : Algorithm) (algorithm : aead.quic.Algorithm)
    (halg : (algorithm = aead.quic.AES_128 ∧ alg = .AES_128) ∨
      (algorithm = aead.quic.AES_256 ∧ alg = .AES_256))
    (key : Slice U8) :
    aead.quic.HeaderProtectionKey.new algorithm key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok (.Aes k) ∧ AesIs alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  have hnew : ∃ c : cipher.Algorithm, c.key_len.val = 4 * nk alg ∧ algorithm.new = (fun key => do
      let r ← mid.aes.Aes.new c key
      match r with
      | .Ok a =>
        let m ← aead.quic.Masker.new a
        ok (.Ok (.Aes m))
      | .Err e => ok (.Err e)) := by
    rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨cipher.AES_128, rfl, rfl⟩
    · exact ⟨cipher.AES_256, rfl, rfl⟩
  obtain ⟨c, hc, hn⟩ := hnew
  have hx : algorithm.new key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok (.Aes k) ∧ AesIs alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
    rw [hn]
    apply WP.spec_bind (aes_new h alg c hc key)
    intro r hr
    by_cases hk : key.length = 4 * nk alg
    · rw [ite_eq_left hk] at hr
      obtain ⟨k, rfl, hk'⟩ := hr
      simp [aead.quic.Masker.new, WP.spec_ok, hk, hk']
    · rw [ite_eq_right hk] at hr
      subst hr
      simp [WP.spec_ok, hk]
  unfold aead.quic.HeaderProtectionKey.new
  apply WP.spec_bind hx
  intro r hr
  rcases r with k | e <;> exact (WP.spec_ok _).2 hr

/-- The AES mask is the first five bytes of the FIPS 197 cipher of the sample. -/
theorem aes_header_mask (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k) (sample : Std.Array U8 16#usize) :
    aead.quic.HeaderProtectionKey.mask (.Aes k) sample ⦃ mask =>
      bvs mask.val = aesHeaderMask alg key (bvs sample.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold aead.quic.HeaderProtectionKey.mask aead.quic.Masker.mask
  simp only [mid.aes.Aes.Insts.RindAeadQuicMask.mask]
  unfold mid.aes.Aes.header_protection_mask low.ct.public_slice
  simp only [he, Array.to_slice_mut, uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  step with mode_encrypt_block alg key k hk.2 sample as ⟨encrypted, henc⟩
  step*
  rw [aesHeaderMask, ← henc]
  apply List.ext_getElem (by simp [Std.Array.make, bvs])
  intro j hj _
  have hj5 : j < 5 := by simpa [Std.Array.make, bvs] using hj
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals simp [Std.Array.make, bvs, i_post, i1_post, i2_post, i3_post, i4_post]

/-- Backend block decryption replaces the input with FIPS 197's inverse cipher. -/
theorem mode_decrypt_block (alg : Algorithm) (key : List (BitVec 8)) (k : AesDecKey)
    (hk : ModeDecKeyIs alg key k) (b : Std.Array U8 16#usize) :
    AesDecKey.decrypt_block k b ⦃ r => bvs r.val = aesBlockDecrypt alg key (bvs b.val) ⦄ := by
  suffices h : AesDecKey.decrypt_block k b ⦃ r =>
      loadBytes r.val = aesDecrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val) ⦄ by
    apply WP.spec_mono h
    intro r hr
    rw [← bytes_of_load r, hr, aesBlockDecrypt]
    rfl
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩ | ⟨p, rfl, h⟩
  · exact aes_hw_decrypt_block_vale alg _ hw h b
  · exact neon_decrypt_block_vale alg _ nk h b
  · exact portable_decrypt_block_spec alg _ p h b

/-! ## NEON's CBC encryption -/

/-- The bitsliced tier's `aes_ctr::apply`, in `ctr_blocks_spec`'s form: GCTR
from the counter block of the nonce and the big-endian `counter`. -/
theorem portable_ctr_apply_spec (alg : Algorithm) (kw : List (BitVec 32)) (p : low.portable.aes.AesKey)
    (hk : Keyed alg kw p) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    low.portable.aes_ctr.apply p nonce counter inout ⦃ r =>
      r.length = inout.length ∧ ∀ j < inout.length, (r.val[j]!).bv = (inout.val[j]!).bv ^^^
        (leQuad32ToBytes (aesEncrypt alg kw
          (leBytesToQuad32 (bvs nonce.val ++ be32 ((counter.val + j / 16) % 2 ^ 32)))))[j % 16]! ⦄ := by
  have hnl : nonce.val.length = 12 := nonce.property
  unfold low.portable.aes_ctr.apply
  step*
  have hivl : (index_mut_back1 s5).val = nonce.val ++ a.val := by
    rw [s3_post2, s5_post, s4_post, s2_post, s1_post, s_post2, Std.Array.val_to_slice,
      Std.Array.val_to_slice, nonce_counter_write nonce a.val (by rw [a_post]; exact toBEBytes_length counter)]
  have hiv : blockQ (index_mut_back1 s5) =
      reverseBytesQuad32 (reverseBytesQuad32 (leBytesToQuad32 (bvs nonce.val ++ be32 counter.val))) := by
    rw [reverseBytesQuad32_involutive, blockQ_load, hivl, load_nonce_counter nonce a.val counter a_post]
  unfold low.portable.aes.AesKey.ctr32
  apply WP.spec_mono (ctr32_spec alg kw p hk _ _ hiv inout)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun j hj => ?_⟩
  rw [hr j hj, ksByte, inc32_nonce_counter _ (by simp [hnl]),
    leQuad32ToBytes_getElem! _ (Nat.mod_lt _ (by norm_num))]

theorem hw_ctr32Is (alg : Algorithm) (kw : List (BitVec 32)) (hw : low.arm.aesv8_armx.AesHwKey)
    (hk : hwRoundKeys hw = keyToRoundKeys alg kw) :
    Ctr32Is low.arm.aesv8_armx.AesHwKey.Insts.RindLowGenericCtrCtr32 alg kw hw := fun ivec blocks =>
  aes_hw_ctr32_vale alg _ hw hk _ ivec (reverseBytesQuad32_involutive _).symm blocks

theorem neon_ctr32Is (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonKey)
    (hk : NeonKeyed alg kw k) :
    Ctr32Is low.arm.vpaes_armv7.NeonKey.Insts.RindLowGenericCtrCtr32 alg kw k := fun ivec blocks =>
  neon_ctr32_vale alg _ k hk _ ivec (reverseBytesQuad32_involutive _).symm blocks

/-- `aes_ctr::apply` is SP 800-38A's CTR mode under the key, from the counter
block of the nonce and the big-endian `counter`, counting in its last 32 bits. -/
theorem aes_ctr_apply_spec (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey)
    (hk : ModeKeyIs alg key k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    low.arm.aes_ctr.apply k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  have hnl : (bvs nonce.val).length = 12 := by simp
  refine WP.spec_mono (P₀ := fun r => r.length = inout.length ∧ ∀ j < inout.length, (r.val[j]!).bv = (inout.val[j]!).bv ^^^
      (leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key)
        (leBytesToQuad32 (bvs nonce.val ++ be32 ((counter.val + j / 16) % 2 ^ 32)))))[j % 16]!) ?_ ?_
  · rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩ | ⟨p, rfl, h⟩
    · simp only [low.arm.aes_ctr.apply]
      exact ctr_blocks_spec _ alg key hw (hw_ctr32Is alg _ hw h) nonce counter inout
    · simp only [low.arm.aes_ctr.apply]
      exact ctr_blocks_spec _ alg key nk (neon_ctr32Is alg _ nk h) nonce counter inout
    · simp only [low.arm.aes_ctr.apply]
      exact portable_ctr_apply_spec alg _ p h nonce counter inout
  rintro r ⟨hl, hj⟩
  have hrl : r.val.length = inout.val.length := hl
  apply List.ext_getElem (by simp [aesCtr, bvs, hrl])
  intro j h1 h2
  have hj' : j < inout.length := by simpa [bvs, hrl] using h1
  simp only [aesCtr, List.getElem_map, List.getElem_range]
  rw [be128_ctrBlock _ hnl, aesBlock, getElem!_bvs _ hj', ← hj j hj',
    getElem!_pos r.val j (by rw [hrl]; exact hj')]

end rind.armv7
