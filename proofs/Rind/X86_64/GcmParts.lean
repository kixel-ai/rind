module
public import Rind.X86_64.GcmBackend
public import Rind.X86_64.GcmState
public import Rind.X86_64.AesGcmAny
public import Rind.GcmSlices
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.gcm
open rind.vale hiding xorBytes

/-!
# AES-GCM with associated data in parts

`mid::gcm_sealer`'s `seal`, `open`, `seal_any`, and `open_any`, which the AEAD
API calls. One part or none runs `AesGcm`'s fused kernels, which their own
theorems cover. More run separate passes of the cipher and the hash. Either way
the result is AES-GCM of the parts' concatenation, `rind.joined`.
-/

namespace rind.x86_64.aes.mid.gcm_sealer
open rind.x86_64

theorem key_bytes (alg : Algorithm) (key : List (BitVec 8)) (h : key.length = 4 * nk alg) :
    seqNat32ToSeqNat8LE (seqNat8ToSeqNat32LE key) = key :=
  seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE key (by omega)

variable {alg : Algorithm} {key : List (BitVec 8)} {cap : Nat} {g : mid.aes_gcm.AesGcm}

/-- The nonce and count of GCM's first counter block, under an IV of any length. -/
theorem initial_counter_spec (W : Whole alg key cap (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g))
    (iv : Slice U8) (hiv : iv.length < 2 ^ 61) (hcap : iv.length < cap) :
    mid.gcm_sealer.initial_counter g iv ⦃ r =>
      counterQ r.1 r.2.val =
        computeIvBE (aesEncrypt alg (seqNat8ToSeqNat32LE key) (mkfour 0 0 0 0)) (bvs iv.val) ⦄ := by
  unfold mid.gcm_sealer.initial_counter
  step as ⟨r, hr⟩
  cases r with
  | Ok nonce =>
    obtain ⟨hv, -⟩ := hr
    refine (WP.spec_ok _).2 ?_
    rw [counterQ, hv, rind.modes.initial_nonce_counter _ _ (by rw [← hv]; simp)]
    rfl
  | Err e =>
    let d : Spec := ⟨alg, key, Std.Array.repeat 12#usize 0#u8, []⟩
    have h := W.steps d.nonce []
    have hne : iv.length ≠ 12 := hr
    apply WP.spec_bind (hash_padded_spec (d := d) g h _ iv hcap)
    intro xi hx
    simp only [lift, bind_ok]
    apply WP.spec_bind (lengths_spec _ _)
    rintro _ rfl
    apply WP.spec_bind (h.ghash xi _ (by simp [Std.Array.to_slice, Std.Array.make]; scalar_tac)
      (by have := h.chunk; simp [Std.Array.to_slice, Std.Array.make]; omega))
    intro y hy
    have hz : (UScalar.cast UScalarTy.U64 iv.len).val = iv.val.length := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Slice.len_val]
      exact Nat.mod_eq_of_lt (by omega)
    have hh := tag_hash (d := d) (c := iv.val) (xi := xi) (y := y) (by exact hiv)
      (by rw [hx, digest, hash_nil, poly_zero]) (by simpa [Std.Array.to_slice, Std.Array.make, hz, d] using hy)
    step*
    rw [computeIvBE_other _ _ (by simpa [bvs] using hne), ← leBytesToQuad32_leQuad32ToBytes (gcmHash _ _ _)]
    refine (counterQ_split _ _ y.val ?_).trans (congrArg (fun l => reverseBytesQuad32 (leBytesToQuad32 l)) hh)
    simp only [Std.Array.make_val, *]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have : i < 16 := by simpa using h1
    interval_cases i <;> rfl

/-- The last block's hash under the first counter block's keystream. -/
theorem masked_tag_spec (W : Whole alg key cap (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g))
    (nonce : Std.Array U8 12#usize) (first : U32) (xi : Block) (aad_len len : Usize) (d : Spec) (c : Bytes)
    (hd : d.alg = alg ∧ d.key = key) (hx : poly xi = digest d c) (ha : aad_len.val = d.aad.length)
    (hl : len.val = c.length) (hc : c.length < 2 ^ 61) :
    mid.gcm_sealer.masked_tag g nonce first xi aad_len len ⦃ t =>
      bvs t.val = gctrEncrypt (counterQ nonce first.val) (leQuad32ToBytes (gcmHash
        (aesEncrypt alg (seqNat8ToSeqNat32LE key) (mkfour 0 0 0 0)) (bvs d.aad) (bvs c)))
        alg (seqNat8ToSeqNat32LE key) ⦄ := by
  obtain ⟨alg', key', n, aad⟩ := d
  obtain ⟨rfl, rfl⟩ := hd
  have h := W.steps n aad
  have hu (x : Usize) : (UScalar.cast UScalarTy.U64 x).val = x.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (usize_lt x)
  unfold mid.gcm_sealer.masked_tag
  simp only [lift, bind_ok]
  apply WP.spec_bind (lengths_spec _ _)
  rintro _ rfl
  rw [hu, hu, ha, hl]
  apply WP.spec_bind (h.ghash xi _ (by simp [Std.Array.to_slice, Std.Array.make]; scalar_tac)
    (by have := h.chunk; simp [Std.Array.to_slice, Std.Array.make]; omega))
  intro y hy
  have hh := tag_hash hc hx (by simpa [Std.Array.to_slice, Std.Array.make] using hy)
  simp only [Std.Array.to_slice_mut, uncurry_apply_pair]
  apply WP.spec_bind (W.ctr nonce first y.to_slice (by have := h.chunk; simp [Slice.length, Std.Array.to_slice]; omega))
  intro s hs
  refine (WP.spec_ok _).2 ?_
  have hsl : s.val.length = (16#usize).val := by
    simpa [length_gctrEncrypt, Std.Array.to_slice] using congrArg List.length hs
  rw [Std.Array.from_slice_val _ _ hsl]
  refine hs.trans ?_
  rw [show y.to_slice.val = y.val by simp [Std.Array.to_slice], hh]

/-- `message_ctr` is GCTR from the block after the first, by whichever method
`iv` calls for. -/
theorem message_ctr_spec (W : Whole alg key cap (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g))
    (iv : Slice U8) (nonce : Std.Array U8 12#usize) (first : U32) (inout : Slice U8) (hin : inout.length < cap) :
    mid.gcm_sealer.message_ctr g iv nonce first inout ⦃ out =>
      out.val.map (·.bv) = gctrEncrypt (counterQ nonce (core.num.U32.wrapping_add first 1#u32).val)
        (inout.val.map (·.bv)) alg (seqNat8ToSeqNat32LE key) ⦄ := by
  unfold mid.gcm_sealer.message_ctr
  simp only [lift, bind_ok]
  split
  · exact W.ctr nonce _ inout hin
  · exact W.secret nonce _ inout hin

/-- `seal_parts` refuses what `check_gcm_iv` and `check_lengths` do, leaving
the buffers as they were, and otherwise is AES-GCM of the parts' concatenation. -/
theorem seal_parts_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (W : Whole alg key cap (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g))
    (iv : Slice U8) (aad : Slice (Slice U8)) (inout tag_out : Slice U8) (htl : tag_out.length ≤ 16)
    (hiv : iv.length < 2 ^ 61 → iv.length < cap) (haad : (joined aad).length < 2 ^ 61 → (joined aad).length < cap)
    (hin : inout.length ≤ 2 ^ 36 - 32 → inout.length < cap) :
    mid.gcm_sealer.seal_parts g iv aad inout tag_out ⦃ r =>
      if iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag_out
      else
        let out := gcmEncrypt alg key (bvs iv.val) (bvs inout.val) (bvs (joined aad))
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ r.2.2.length = tag_out.length ∧
          bvs r.2.1.val = out.1 ∧ bvs r.2.2.val = out.2.take tag_out.length ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.gcm_sealer.seal_parts
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_iv_spec iv)
  rintro r rfl
  by_cases hi : iv.length = 0 ∨ 2 ^ 61 ≤ iv.length
  · simp only [hi, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all; tauto)
  simp only [hi, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (check_lengths_spec aad _)
  intro r hr
  rw [Slice.len_val] at hr
  by_cases hl : AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length
  · rw [ite_eq_left hl] at hr
    subst hr
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left (by tauto)]; exact ⟨rfl, rfl, rfl⟩)
  rw [ite_eq_right hl] at hr
  obtain ⟨n, rfl, hn⟩ := hr
  have hal : (joined aad).length < 2 ^ 61 := by simp only [AadTooLong] at hl; omega
  simp only [bind_ok]
  apply WP.spec_bind (initial_counter_spec W iv (by omega) (hiv (by omega)))
  rintro ⟨nonce, first⟩ hJ
  have h := W.steps nonce (joined aad)
  apply WP.spec_bind (hash_aad_spec g h aad (haad hal))
  intro xi hx
  apply WP.spec_bind (message_ctr_spec W iv nonce first inout (hin (by omega)))
  intro out hout
  have hol : out.val.length = inout.length := by
    simpa [length_gctrEncrypt] using congrArg List.length hout
  apply WP.spec_bind (hash_padded_spec g h xi out (by simp only [Slice.length, hol]; exact hin (by omega)))
  intro xi1 hx1
  apply WP.spec_bind (masked_tag_spec W nonce first xi1 n out.len ⟨alg, key, nonce, joined aad⟩ out.val ⟨rfl, rfl⟩
    (by rw [hx1, hx, digest]) hn (by rw [Slice.len_val]) (by rw [hol]; omega))
  intro tag htag
  apply WP.spec_bind (index_tag tag tag_out.len (by rw [Slice.len_val]; exact htl))
  rintro s ⟨hs1, hs2⟩
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ tag_out s (by rw [hs2, Slice.len_val]))
  rintro s' rfl
  simp only [low.ct.public_slice, bind_ok]
  refine (WP.spec_ok _).2 ?_
  rw [ite_eq_right (by tauto)]
  have hct : bvs out.val = gctrEncrypt (inc32 (counterQ nonce first.val) 1) (bvs inout.val) alg
      (seqNat8ToSeqNat32LE key) := by
    rw [← counterQ_add]
    simpa only [core.num.U32.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits, show (1#u32).val = 1 from rfl] using hout
  refine ⟨rfl, hol, by rw [hs2, Slice.len_val], ?_, ?_⟩
  · rw [hct, hJ]; rfl
  · have ht' : bvs (tag.val.take tag_out.length) = (bvs tag.val).take tag_out.length := List.map_take ..
    rw [hs1, Slice.len_val, ht', htag, hct, hJ]; rfl

/-- Tags compare equal as bytes exactly when they are equal. -/
private theorem beq_bytes (a b : List U8) : (bvs a == bvs b) = decide (a = b) := by
  have hinj : Function.Injective (fun x : U8 => x.bv) := fun x y h => by cases x; cases y; simp_all
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun e => List.map_injective_iff.2 hinj e, fun e => e ▸ rfl⟩

/-- `open_parts` refuses what `seal_parts` does, leaving the buffer as it was,
and otherwise succeeds exactly when `tag` is the first bytes of AES-GCM's,
leaving the plaintext in place, and otherwise fails, leaving zeros. -/
theorem open_parts_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (W : Whole alg key cap (mid.aes_gcm.AesGcm.ctr g) (mid.aes_gcm.AesGcm.ctr_from_secret g)
      (mid.aes_gcm.AesGcm.ghash g))
    (iv : Slice U8) (aad : Slice (Slice U8)) (inout tag : Slice U8) (htl : tag.length ≤ 16)
    (hiv : iv.length < 2 ^ 61 → iv.length < cap) (haad : (joined aad).length < 2 ^ 61 → (joined aad).length < cap)
    (hin : inout.length ≤ 2 ^ 36 - 32 → inout.length < cap) :
    mid.gcm_sealer.open_parts g iv aad inout tag ⦃ r =>
      if iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecryptTrunc alg key (bvs iv.val) (bvs inout.val) (bvs (joined aad)) (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.gcm_sealer.open_parts
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_iv_spec iv)
  rintro r rfl
  by_cases hi : iv.length = 0 ∨ 2 ^ 61 ≤ iv.length
  · simp only [hi, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all; tauto)
  simp only [hi, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (check_lengths_spec aad _)
  intro r hr
  rw [Slice.len_val] at hr
  by_cases hl : AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length
  · rw [ite_eq_left hl] at hr
    subst hr
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left (by tauto)]; exact ⟨rfl, rfl⟩)
  rw [ite_eq_right hl] at hr
  obtain ⟨n, rfl, hn⟩ := hr
  have hal : (joined aad).length < 2 ^ 61 := by simp only [AadTooLong] at hl; omega
  simp only [bind_ok]
  apply WP.spec_bind (initial_counter_spec W iv (by omega) (hiv (by omega)))
  rintro ⟨nonce, first⟩ hJ
  have h := W.steps nonce (joined aad)
  apply WP.spec_bind (hash_aad_spec g h aad (haad hal))
  intro xi hx
  apply WP.spec_bind (hash_padded_spec g h xi inout (hin (by omega)))
  intro xi1 hx1
  apply WP.spec_bind (message_ctr_spec W iv nonce first inout (hin (by omega)))
  intro out hout
  have hol : out.val.length = inout.length := by
    simpa [length_gctrEncrypt] using congrArg List.length hout
  apply WP.spec_bind (masked_tag_spec W nonce first xi1 n out.len ⟨alg, key, nonce, joined aad⟩ inout.val ⟨rfl, rfl⟩
    (by rw [hx1, hx, digest]) hn (by rw [Slice.len_val]; exact hol) (by change inout.length < _; omega))
  intro want htag
  apply WP.spec_bind (index_tag want tag.len (by rw [Slice.len_val]; exact htl))
  rintro s ⟨hs1, hs2⟩
  apply WP.spec_bind (ct_equal_spec hheld s tag /- armv7: (by rw [hs2, Slice.len_val]; omega) -/)
  rintro b rfl
  simp only [show ¬ (iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length) by tauto,
    ite_false]
  have ht' : bvs (want.val.take tag.length) = (bvs want.val).take tag.length := List.map_take ..
  have h2 : (gcmDecryptTrunc alg key (bvs iv.val) (bvs inout.val) (bvs (joined aad)) (bvs tag.val)).2 =
      decide (s.val = tag.val) := by
    rw [← beq_bytes, hs1, Slice.len_val, ht', htag, hJ]
    simp only [gcmDecryptTrunc, List.length_map, Slice.length]
    rfl
  have hp : (gcmDecryptTrunc alg key (bvs iv.val) (bvs inout.val) (bvs (joined aad)) (bvs tag.val)).1 =
      bvs out.val := by
    have hout' : bvs out.val = gctrEncrypt (inc32 (counterQ nonce first.val) 1) (bvs inout.val) alg
        (seqNat8ToSeqNat32LE key) := by
      rw [← counterQ_add]
      simpa only [core.num.U32.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits, show (1#u32).val = 1 from rfl] using hout
    rw [hout', hJ]; rfl
  rw [h2, hp]
  simp only [low.ct.into_public, bind_ok]
  by_cases hc : s.val = tag.val
  · simp only [hc, decide_true, ite_true, low.ct.public_slice, bind_ok, WP.spec_ok]
    exact ⟨trivial, trivial⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    step*

/-- One slice's AAD is past the limit just when its length is. -/
theorem aad_too_long {aad : Slice (Slice U8)} {s : Slice U8} (h : s.val = joined aad) :
    2 ^ 61 ≤ s.length ↔ AadTooLong aad := by
  have := s.property
  rw [h] at this
  simp only [AadTooLong, Slice.length, h]
  omega

theorem sole_spec (aad : Slice (Slice U8)) :
    mid.util.sole_part aad ⦃ o => ∀ s, o = some s → s.val = joined aad ⦄ := by
  unfold mid.util.sole_part
  exact WP.spec_mono (sole_part_spec aad) fun _ h s hs => (h.2 s hs).1

/-- Sealing: AAD past AES-GCM's limit, or a message past 2^36 - 32 bytes, is
refused, the buffers left as they were; otherwise the ciphertext in place and
the tag are Vale's `gcm_encrypt_LE` of the key, nonce, message, and the
concatenation of the AAD's parts. -/
theorem seal_spec (he : ∃ e, low.entry.Entry.new_secret = ok e) (hkl : key.length = 4 * nk alg)
    (hg : SealerReady alg key g) (nonce : Std.Array U8 12#usize) (aad : Slice (Slice U8)) (inout : Slice U8)
    (tag : Std.Array U8 16#usize)
    /- armv7: (haad32 : (joined aad).length < 2 ^ 32) (hin32 : inout.length < 2 ^ 32) -/ :
    mid.gcm_sealer.seal g nonce aad inout tag ⦃ r =>
      if AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
        (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg key (bvs nonce.val) (bvs inout.val) (bvs (joined aad)) ⦄ := by
  unfold mid.gcm_sealer.seal
  apply WP.spec_bind (sole_spec aad)
  intro o ho
  cases o with
  | some s =>
    have hs := ho s rfl
    apply WP.spec_mono (aes_gcm_encrypt_spec he alg _ g hg.gcm nonce s inout tag /- armv7: (by rw [Slice.length, hs]; exact haad32) -/)
    intro r hr
    rw [key_bytes alg key hkl, hs] at hr
    simpa only [aad_too_long hs] using hr
  | none =>
    simp only [lift, bind_ok, Std.Array.to_slice_mut, uncurry_apply_pair]
    have hn : nonce.to_slice.length = 12 := by simp [Slice.length, Std.Array.to_slice]
    have ht : tag.to_slice.length = 16 := by simp [Slice.length, Std.Array.to_slice]
    apply WP.spec_bind (seal_parts_spec he (sealer_whole alg key g hg) nonce.to_slice aad inout tag.to_slice
      (by omega) (by omega) (by omega) (by omega))
    rintro ⟨r, out, t⟩ hr
    refine (WP.spec_ok _).2 ?_
    simp only [hn, ht, show ¬ (12 = 0) by decide, show ¬ (2 ^ 61 ≤ 12) by decide, false_or] at hr
    by_cases hl : AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length
    · rw [ite_eq_left hl] at hr ⊢
      obtain ⟨h1, h2, h3⟩ := hr
      exact ⟨h1, h2, by simp only [h3, Std.Array.from_slice_self]⟩
    · rw [ite_eq_right hl] at hr ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hr
      rw [Std.Array.val_to_slice] at h4 h5
      have htl : (gcmEncrypt alg key (bvs nonce.val) (bvs inout.val) (bvs (joined aad))).2.length = 16 := by
        simp [gcmEncrypt, length_gctrEncrypt, leQuad32ToBytes]
      rw [List.take_of_length_le (by omega)] at h5
      refine ⟨h1, h2, ?_⟩
      rw [Std.Array.from_slice_val _ _ (show t.val.length = (16#usize).val from h3), h4, h5]

/-- Opening: refused as sealing is, the buffer left as it was; otherwise it
succeeds exactly when Vale's `gcm_decrypt_LE` accepts the tag, leaving its
plaintext in place, and otherwise fails, leaving zeros. -/
theorem open_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (hkl : key.length = 4 * nk alg)
    (hg : SealerReady alg key g) (nonce : Std.Array U8 12#usize) (aad : Slice (Slice U8)) (inout : Slice U8)
    (tag : Std.Array U8 16#usize)
    /- armv7: (haad32 : (joined aad).length < 2 ^ 32) (hin32 : inout.length < 2 ^ 32) -/ :
    mid.gcm_sealer.open g nonce aad inout tag ⦃ r =>
      if AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length then r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecrypt alg key (bvs nonce.val) (bvs inout.val) (bvs (joined aad)) (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  unfold mid.gcm_sealer.open
  apply WP.spec_bind (sole_spec aad)
  intro o ho
  cases o with
  | some s =>
    have hs := ho s rfl
    apply WP.spec_mono (aes_gcm_decrypt_spec he hheld alg _ g hg.gcm nonce s inout tag /- armv7: (by rw [Slice.length, hs]; exact haad32) -/)
    intro r hr
    rw [key_bytes alg key hkl, hs] at hr
    simpa only [aad_too_long hs] using hr
  | none =>
    simp only [lift, bind_ok]
    have hn : nonce.to_slice.length = 12 := by simp [Slice.length, Std.Array.to_slice]
    have ht : tag.to_slice.length = 16 := by simp [Slice.length, Std.Array.to_slice]
    apply WP.spec_mono (open_parts_spec he hheld (sealer_whole alg key g hg) nonce.to_slice aad inout tag.to_slice
      (by omega) (by omega) (by omega) (by omega))
    intro r hr
    simp only [hn, show ¬ (12 = 0) by decide, show ¬ (2 ^ 61 ≤ 12) by decide, false_or, Std.Array.val_to_slice] at hr
    rwa [gcmDecryptTrunc_full _ _ _ _ _ _ (by simp)] at hr

/-- `seal_any` seals under an IV of any length but zero, or 2^61 bytes or more,
and writes the tag's first `tag_out.length` bytes, at most 16. -/
theorem seal_any_spec (he : ∃ e, low.entry.Entry.new_secret = ok e) (hkl : key.length = 4 * nk alg)
    (hg : SealerReady alg key g) (iv : Slice U8) (aad : Slice (Slice U8)) (inout tag_out : Slice U8)
    (htl : tag_out.length ≤ 16)
    /- armv7: (hiv32 : iv.length < 2 ^ 32) (haad32 : (joined aad).length < 2 ^ 32) (hin32 : inout.length < 2 ^ 32) -/ :
    mid.gcm_sealer.seal_any g iv aad inout tag_out ⦃ r =>
      if iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag_out
      else
        let out := gcmEncrypt alg key (bvs iv.val) (bvs inout.val) (bvs (joined aad))
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ r.2.2.length = tag_out.length ∧
          bvs r.2.1.val = out.1 ∧ bvs r.2.2.val = out.2.take tag_out.length ⦄ := by
  unfold mid.gcm_sealer.seal_any
  apply WP.spec_bind (sole_spec aad)
  intro o ho
  cases o with
  | some s =>
    have hs := ho s rfl
    apply WP.spec_mono (aes_gcm_encrypt_any_spec he alg _ g hg.gcm iv s inout tag_out htl /- armv7: hiv32 (by rw [Slice.length, hs]; exact haad32) -/)
    intro r hr
    rw [key_bytes alg key hkl, hs] at hr
    simpa only [aad_too_long hs] using hr
  | none =>
    exact seal_parts_spec he (sealer_whole alg key g hg) iv aad inout tag_out htl (by omega) (by omega) (by omega)

/-- `open_any` opens under any IV `seal_any` takes, against the first
`tag.length` bytes of the tag, at most 16. -/
theorem open_any_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (hkl : key.length = 4 * nk alg)
    (hg : SealerReady alg key g) (iv : Slice U8) (aad : Slice (Slice U8)) (inout tag : Slice U8)
    (htl : tag.length ≤ 16)
    /- armv7: (hiv32 : iv.length < 2 ^ 32) (haad32 : (joined aad).length < 2 ^ 32) (hin32 : inout.length < 2 ^ 32) -/ :
    mid.gcm_sealer.open_any g iv aad inout tag ⦃ r =>
      if iv.length = 0 ∨ 2 ^ 61 ≤ iv.length ∨ AadTooLong aad ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecryptTrunc alg key (bvs iv.val) (bvs inout.val) (bvs (joined aad)) (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  unfold mid.gcm_sealer.open_any
  apply WP.spec_bind (sole_spec aad)
  intro o ho
  cases o with
  | some s =>
    have hs := ho s rfl
    apply WP.spec_mono (aes_gcm_decrypt_any_spec he hheld alg _ g hg.gcm iv s inout tag htl /- armv7: hiv32 (by rw [Slice.length, hs]; exact haad32) -/)
    intro r hr
    rw [key_bytes alg key hkl, hs] at hr
    simpa only [aad_too_long hs] using hr
  | none =>
    exact open_parts_spec he hheld (sealer_whole alg key g hg) iv aad inout tag htl (by omega) (by omega) (by omega)

end rind.x86_64.aes.mid.gcm_sealer
