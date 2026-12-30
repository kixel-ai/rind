module
public import Rind.X86_64.GcmParts
public import Rind.X86_64.AeadApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-GCM's AEAD API

`aead::Key`'s `new`, seal, and open for `Aes128Gcm`, `Aes192Gcm`, and
`Aes256Gcm`, over `mid::gcm_sealer`'s, whose theorems take a `SealerReady` key.
The associated data is the concatenation of the parts the caller gives,
`rind.joined`. `admin/prove` copies this file to each target.
-/

namespace rind.x86_64
open rind.x86_64.aes rind.x86_64.symmetric rind.gcm

/-! ## The AEAD API -/

/-- An algorithm of the API whose keys are AES-GCM's under `alg`. -/
structure GcmAlgorithm {A : Type} {n : Usize}
    (I : aead.Algorithm A (Std.Array U8 n) mid.aes_gcm.AesGcm mid.gcm_sealer.State) (alg : Algorithm) : Prop where
  cipher : I.sealedCipherInst = mid.aes_gcm.AesGcm.Insts.RindAeadSealedCipherState
  bytes : I.coreconvertAsRefSelf_KeyBytesSliceU8Inst = Array.Insts.CoreConvertAsRefSlice U8 n
  len : n.val = 4 * nk alg

theorem aes_128_gcm : GcmAlgorithm aead.Aes128Gcm.Insts.RindAeadAlgorithmArrayU816AesGcmState .AES_128 :=
  ⟨rfl, rfl, rfl⟩

theorem aes_192_gcm : GcmAlgorithm aead.Aes192Gcm.Insts.RindAeadAlgorithmArrayU824AesGcmState .AES_192 :=
  ⟨rfl, rfl, rfl⟩

theorem aes_256_gcm : GcmAlgorithm aead.Aes256Gcm.Insts.RindAeadAlgorithmArrayU832AesGcmState .AES_256 :=
  ⟨rfl, rfl, rfl⟩

/-- The type that names AES-GCM under `a` in the API. -/
def GcmName : Algorithm → Type
  | .AES_128 => aead.Aes128Gcm
  | .AES_192 => aead.Aes192Gcm
  | .AES_256 => aead.Aes256Gcm

/-- The bytes of its key. -/
def gcmKeyLen : Algorithm → Usize
  | .AES_128 => 16#usize
  | .AES_192 => 24#usize
  | .AES_256 => 32#usize

/-- Its `aead::Algorithm`. -/
def gcmApi : (a : Algorithm) →
    aead.Algorithm (GcmName a) (Std.Array U8 (gcmKeyLen a)) mid.aes_gcm.AesGcm mid.gcm_sealer.State
  | .AES_128 => aead.Aes128Gcm.Insts.RindAeadAlgorithmArrayU816AesGcmState
  | .AES_192 => aead.Aes192Gcm.Insts.RindAeadAlgorithmArrayU824AesGcmState
  | .AES_256 => aead.Aes256Gcm.Insts.RindAeadAlgorithmArrayU832AesGcmState

theorem gcm_api : (a : Algorithm) → GcmAlgorithm (gcmApi a) a
  | .AES_128 => aes_128_gcm
  | .AES_192 => aes_192_gcm
  | .AES_256 => aes_256_gcm

variable {A : Type} {n : Usize}
  {I : aead.Algorithm A (Std.Array U8 n) mid.aes_gcm.AesGcm mid.gcm_sealer.State} {a alg : Algorithm}

/-- An AEAD key, which is its cipher's, holding AES-GCM for the key bytes `key` and `alg`. -/
def KeyReady (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes_gcm.AesGcm) : Prop :=
  key.length = 4 * nk alg ∧ SealerReady alg key k

/-- `Key::expand`, from as many bytes as the algorithm's key. -/
theorem aes_gcm_expand (h : RunsAesGcm) (hI : GcmAlgorithm I alg) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    aead.Key.expand I key ⦃ k => KeyReady alg (bvs key.val) k ⦄ := by
  unfold aead.Key.expand
  rw [hI.cipher]
  simp only [mid.aes_gcm.AesGcm.Insts.RindAeadSealedCipherState.new, core.mem.manually_drop.ManuallyDrop.new, bind_ok]
  apply WP.spec_bind (sealer_new_spec h alg key hk)
  intro g hg
  exact (WP.spec_ok _).2 ⟨by simpa [bvs] using hk, hg⟩

/-- `Key::new`, as `aes_gcm_new`, for any such algorithm. -/
theorem aes_gcm_new_of (h : RunsAesGcm) (hI : GcmAlgorithm I alg) (key : Std.Array U8 n) :
    aead.Key.new I key ⦃ k => KeyReady alg (bvs key.val) k ⦄ := by
  unfold aead.Key.new
  rw [hI.bytes]
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  apply WP.spec_mono (aes_gcm_expand h hI key.to_slice (by rw [← hI.len]; simp [Slice.length, Std.Array.to_slice]))
  intro k hk
  rwa [Std.Array.val_to_slice] at hk

/-- `Key::new` for AES-128, AES-192, or AES-256: the key holds AES-GCM under its bytes. -/
theorem aes_gcm_new (h : RunsAesGcm) (a : Algorithm) (key : Std.Array U8 (gcmKeyLen a)) :
    aead.Key.new (gcmApi a) key ⦃ k => KeyReady a (bvs key.val) k ⦄ :=
  aes_gcm_new_of h (gcm_api a) key

/-- What `check_lengths` refuses, before any buffer changes. -/
theorem aes_gcm_check_lengths (aad : Slice (Slice U8)) (len : Usize) :
    mid.aes_gcm.AesGcm.Insts.RindAeadSealedCipherState.check_lengths aad len ⦃ r =>
      r = if AadTooLong aad ∨ 2 ^ 36 - 32 < len.val then .Err .WrongLength else .Ok () ⦄ := by
  unfold mid.aes_gcm.AesGcm.Insts.RindAeadSealedCipherState.check_lengths
  apply WP.spec_bind (aes.mid.gcm_sealer.check_lengths_spec aad len)
  intro r hr
  split at hr
  · subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
    rw [WP.spec_ok, ite_eq_left (by assumption)]
  · obtain ⟨m, rfl, -⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_right (by assumption)]

/-- The cipher's `seal` for `Key`'s methods. -/
theorem aes_gcm_cipher_seal (he : ∃ e, low.entry.Entry.new_secret = ok e) {a : Algorithm} (hI : GcmAlgorithm I a)
    {key : List (BitVec 8)} {k : mid.aes_gcm.AesGcm}
    (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8)
    (tag : Std.Array U8 16#usize) /- armv7: (haad32 : (joined aad).length < 2 ^ 32) (hin32 : in_out.length < 2 ^ 32) -/ :
    I.sealedCipherInst.seal k nonce aad in_out tag ⦃
      CipherSeals (AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length)
        (gcmEncrypt alg key (bvs nonce.val) (bvs in_out.val) (bvs (joined aad))) in_out ⦄ := by
  rw [hI.cipher]
  apply WP.spec_mono (aes.mid.gcm_sealer.seal_spec he hk.1 hk.2 nonce aad in_out tag /- armv7: haad32 hin32 -/)
  intro r hr
  unfold CipherSeals
  split at hr
  · rw [ite_eq_left (by assumption)]; exact ⟨hr.1, hr.2.1⟩
  · rw [ite_eq_right (by assumption)]; exact hr

/-- Sealing under any of the algorithms, since only what the key holds matters:
AAD past AES-GCM's limit, or a message past 2^36 - 32 bytes, is refused, the message left as it is; otherwise the ciphertext in place and the
tag are Vale's `gcm_encrypt_LE` of the key, nonce, message, and AAD. -/
theorem aes_gcm_seal (he : ∃ e, low.entry.Entry.new_secret = ok e) (a : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8)
    /- armv7: (haad32 : (joined aad).length < 2 ^ 32) (hin32 : in_out.length < 2 ^ 32) -/ :
    aead.Key.seal_in_place_separate_tag (gcmApi a) k nonce aad in_out ⦃ r =>
      if AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        ∃ tag : aead.Tag, r.1 = .Ok tag ∧ r.2.length = in_out.length ∧
          (bvs r.2.val, bvs tag.val) =
            gcmEncrypt alg key (bvs nonce.val) (bvs in_out.val) (bvs (joined aad)) ⦄ :=
  key_seal (gcmApi a) k nonce aad in_out (aes_gcm_cipher_seal he (gcm_api a) hk nonce aad in_out _ /- armv7: haad32 hin32 -/)

/-- Sealing through any buffer `InOut`: AAD past AES-GCM's limit, or a view
past 2^36 - 32 bytes, is refused before the buffer grows. Otherwise the buffer
grows by the tag's 16 bytes, and a buffer that does not is refused. The view
then holds the ciphertext and the tag, Vale's `gcm_encrypt_LE` of what it held.
`Q` is what the buffer's own `extend` and `as_mut` give. -/
theorem aes_gcm_seal_append_tag (he : ∃ e, low.entry.Entry.new_secret = ok e) (a : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice (Slice U8))
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back))
    /- armv7: (haad32 : (joined aad).length < 2 ^ 32) (hin32 : view.length < 2 ^ 32) -/
    (Q : Slice U8 → (Slice U8 → InOut) → Prop)
    (hgrow : ∀ zeros : Slice U8, zeros.val = List.replicate 16 0#u8 →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back view) zeros ⦃ g =>
        ∃ grown back, AsMutInst.as_mut g = ok (grown, back) ∧ Q grown back ⦄) :
    aead.Key.seal_in_place_append_tag (gcmApi a) AsMutInst ExtendInst k nonce aad in_out ⦃ r =>
      if AadTooLong aad ∨ 2 ^ 36 - 32 < view.length then r = (.Err .WrongLength, back view)
      else ∃ grown back, Q grown back ∧
        if grown.length = view.length + 16 then
          ∃ s : Slice U8, r = (.Ok (), back s) ∧ s.length = view.length + 16 ∧
            (bvs (s.val.take view.length), bvs (s.val.drop view.length)) =
              gcmEncrypt alg key (bvs nonce.val) (bvs (grown.val.take view.length)) (bvs (joined aad))
        else r = (.Err .WrongLength, back grown) ⦄ :=
  key_seal_append (gcmApi a) (out := fun m => gcmEncrypt alg key (bvs nonce.val) m (bvs (joined aad)))
    k nonce aad AsMutInst ExtendInst in_out view back hview
    (by rw [(gcm_api a).cipher]; simpa only [Slice.len_val] using aes_gcm_check_lengths aad view.len)
    (fun m hm => by
      rw [← hm]
      exact aes_gcm_cipher_seal he (gcm_api a) hk nonce aad m _ /- armv7: haad32 (by rw [hm]; exact hin32) -/) Q hgrow

/-- Sealing a `Vec<u8>` with room for the tag: the vector becomes the
ciphertext followed by the tag, Vale's `gcm_encrypt_LE` of the message, or
AAD past AES-GCM's limit or a vector past 2^36 - 32 bytes is refused, the
vector left as it is. -/
theorem aes_gcm_seal_append_tag_vec (he : ∃ e, low.entry.Entry.new_secret = ok e) (a : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice (Slice U8))
    /- armv7: (haad32 : (joined aad).length < 2 ^ 32) -/
    (in_out : alloc.vec.Vec U8) (hroom : in_out.length + 16 ≤ Usize.max) :
    aead.Key.seal_in_place_append_tag (gcmApi a) VecAsMut VecExtend k nonce aad in_out ⦃ r =>
      if AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 = in_out
      else
        r.1 = .Ok () ∧ r.2.length = in_out.length + 16 ∧
          (bvs (r.2.val.take in_out.length), bvs (r.2.val.drop in_out.length)) =
            gcmEncrypt alg key (bvs nonce.val) (bvs in_out.val) (bvs (joined aad)) ⦄ := by
  have hl : in_out.slice.length = in_out.length := rfl
  refine WP.spec_mono (aes_gcm_seal_append_tag he a key k hk nonce aad VecAsMut VecExtend in_out
    in_out.slice (fun s => ⟨s⟩) (vec_as_mut in_out) /- armv7: haad32 (Nat.lt_of_le_of_lt (Nat.le_add_right _ 16) (Nat.lt_of_le_of_lt hroom (by decide))) -/
    (fun g b => g.val = in_out.val ++ List.replicate 16 0#u8 ∧ ∀ s, b s = ⟨s⟩)
    fun z hz => by
      rw [← hz]
      exact vec_grow in_out z (by rw [show z.length = 16 by simp [Slice.length, hz]]; exact hroom)) fun r hr => ?_
  rw [hl] at hr
  exact vec_sealed (out := fun m => gcmEncrypt alg key (bvs nonce.val) m (bvs (joined aad))) (v := in_out) hr

/-- Opening against a separate tag: refused as sealing is, the message left as
it is; otherwise the call succeeds exactly when Vale's `gcm_decrypt_LE`
accepts the tag, returning its plaintext in place, and otherwise fails, leaving
zeros. `r.2` gives the buffer back once the caller is done with what `r.1`
lends. -/
theorem aes_gcm_open_separate_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (a : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (tag : aead.Tag) (in_out : Slice U8)
    /- armv7: (haad32 : (joined aad).length < 2 ^ 32) (hin32 : in_out.length < 2 ^ 32) -/ :
    aead.Key.open_in_place_separate_tag (gcmApi a) k nonce aad tag in_out ⦃ r =>
      if AadTooLong aad ∨ 2 ^ 36 - 32 < in_out.length then r.1 = .Err .WrongLength ∧ r.2 r.1 = in_out
      else
        let out := gcmDecrypt alg key (bvs nonce.val) (bvs in_out.val) (bvs (joined aad)) (bvs tag.val)
        if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bvs p.val = out.1 ∧ ∀ s, r.2 (.Ok s) = s
        else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate in_out.length 0#u8 ⦄ :=
  key_open_separate (gcmApi a) k nonce aad tag in_out (by
    rw [(gcm_api a).cipher]
    exact aes.mid.gcm_sealer.open_spec he hheld hk.1 hk.2 nonce aad in_out tag /- armv7: haad32 hin32 -/)

/-- Opening the ciphertext followed by its tag: shorter than a tag is refused,
and otherwise the call opens the bytes before the tag against it, as
`aes_gcm_open_separate_tag` states, leaving the tag after them. -/
theorem aes_gcm_open (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (a : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes_gcm.AesGcm) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice (Slice U8)) (in_out : Slice U8)
    /- armv7: (haad32 : (joined aad).length < 2 ^ 32) (hin32 : in_out.length < 2 ^ 32) -/ :
    aead.Key.open_in_place (gcmApi a) k nonce aad in_out ⦃ r =>
      let m := in_out.length - 16
      let out := gcmDecrypt alg key (bvs nonce.val) (bvs (in_out.val.take m)) (bvs (joined aad))
        (bvs (in_out.val.drop m))
      if in_out.length < 16 then r.1 = .Err .DecryptFailed ∧ r.2 r.1 = in_out
      else if AadTooLong aad ∨ 2 ^ 36 - 32 < m then r.1 = .Err .WrongLength ∧ (r.2 r.1).val = in_out.val
      else if out.2 then ∃ p : Slice U8, r.1 = .Ok p ∧ bvs p.val = out.1 ∧
        ∀ s : Slice U8, s.length = m → (r.2 (.Ok s)).val = s.val ++ in_out.val.drop m
      else r.1 = .Err .DecryptFailed ∧ (r.2 r.1).val = List.replicate m 0#u8 ++ in_out.val.drop m ⦄ :=
  key_open (gcmApi a) (out := fun m tag => gcmDecrypt alg key (bvs nonce.val) m (bvs (joined aad)) tag)
    k nonce aad in_out fun m tag hm => by
      rw [(gcm_api a).cipher, ← hm]
      exact aes.mid.gcm_sealer.open_spec he hheld hk.1 hk.2 nonce aad m tag /- armv7: haad32 (by omega) -/

end rind.x86_64
