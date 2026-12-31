module
public import Rind.X86_64.AesModesBlocks
public import Rind.X86_64.VgAesCtr
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# AES-CTR and AES-CBC on AES-NI, SSSE3 and SSE2

`low::x86_64::aes_ctr::apply` and `low::x86_64::aes_cbc::{encrypt, decrypt}`
compute `Rind.AesModes`'s SP 800-38A modes, whichever routine they pick for the
key. `Rind.X86_64.AesModesBlocks` proves aws-lc's on AES-NI, `VgAesCtr` VG's CTR
on VAES and `AesCbcVaesFfi` rind's CBC decryption there. `AesNohwCtr` and
`AesNohwCbc` prove SSE2's under its compact round-key predicate, and
`VpaesModesFfi` SSSE3's under the rotated schedule predicate.
-/

namespace rind.x86_64
open rind.x86_64.aes

/-! ## CTR -/

private theorem counterBlock_eq (iv : Std.Array U8 16#usize) (i : Nat) :
    aesCtr32Block (loadBytes iv.val) i = leBytesToQuad32 (be128 (ctrBlock 32 (ofBe (bvs iv.val)) i)) := by
  let bytes := bvs iv.val
  let nonce := bytes.take 12
  let tail := bytes.drop 12
  have hn : nonce.length = 12 := by simp [nonce, bytes]
  have ht : tail.length = 4 := by simp [tail, bytes]
  have hc : ofBe tail < 2 ^ 32 := by
    simpa [ht] using ofBe_lt tail
  have hiv : bytes = nonce ++ be32 (ofBe tail) := by rw [be32_ofBe _ ht]; exact (List.take_append_drop _ _).symm
  change aesCtr32Block (leBytesToQuad32 bytes) i = leBytesToQuad32 (be128 (ctrBlock 32 (ofBe bytes) i))
  rw [hiv, aesCtr32Block_bytes _ hn _ _ hc, be128_ctrBlock _ hn]

/-- The hardware dispatch implements the same CTR32 transformation in either branch. -/
theorem hw_ctr_dispatch_spec (alg : Algorithm) (key : List (BitVec 8)) (hkey : key.length = 4 * nk alg)
    (k : low.x86_64.aes.HwKey) (hk : HwKeyIs alg (seqNat8ToSeqNat32LE key) k)
    (hr : hwRounds k = nr alg - 1)
    (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) (hn : 16 * blocks.length < 2 ^ 63) :
    low.x86_64.aes.HwKey.Insts.RindLowGenericCtrCtr32.ctr32 k ivec blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesHwEncrypt (hwRoundKeys k) (aesCtr32Block (loadBytes ivec.val) i) ⦄ := by
  obtain ⟨hs, he⟩ := hw_key_schedule hk hr
  unfold low.x86_64.aes.HwKey.Insts.RindLowGenericCtrCtr32.ctr32
  dsimp only
  split
  · simp only [low.x86_64.cpu.HaveVaesForAes.check, bind_ok]
    split
    · exact hw_ctr32_spec k ivec blocks hs (by omega)
    · rename_i token _
      apply WP.spec_mono (vgCtr32_spec alg key hkey k hk token ivec blocks hn)
      intro r h
      simp only [blockBytes] at h
      have hl' : r.val.length = blocks.val.length := by simpa using congrArg List.length h
      refine ⟨hl', fun i hi => ?_⟩
      have hi' : i < blocks.val.length := hi
      have hri : i < r.val.length := by omega
      have hh := List.getElem_of_eq h (by simpa using hri)
      simp only [crypt32, List.getElem_zipWith, List.getElem_map, List.getElem_range] at hh
      rw [getElem!_pos r.val i hri, getElem!_pos blocks.val i hi']
      rw [loadBytes, show List.map (fun x : U8 => x.bv) r.val[i].val = bvs r.val[i].val from rfl, hh,
        rind.vale.vg.aes_eq alg key _ hkey (length_be128 _), VG.Spec.Cbc.xor,
        leBytesToQuad32_xor _ _ (by simp) (by simp [aesBlock, leQuad32ToBytes]),
        aesBlock, leBytesToQuad32_leQuad32ToBytes', ← he, counterBlock_eq]
      rfl
  · exact hw_ctr32_spec k ivec blocks hs (by omega)

/-- CTR on a bitsliced schedule, including a partial final block. -/
theorem nohw_ctr_apply_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes_nohw.NohwKey)
    (hk : low.x86_64.aes_nohw.KeyIs alg (seqNat8ToSeqNat32LE key) k)
    (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8)
    (hobj : inout.length < 2 ^ 63) :
    low.x86_64.aes_ctr.apply (.Nohw k) nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  simp only [low.x86_64.aes_ctr.apply]
  apply Ctr32Is.apply (hobj := hobj)
  exact fun iv bs _ _ => hk.ctr32 iv bs

/-- `aes_ctr::apply` is SP 800-38A's CTR mode under the key, from the counter
block of the nonce and the big-endian `counter`, counting in its last 32 bits. -/
theorem aes_ctr_apply_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesKey)
    (hk : AesIs alg key k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8)
    (hobj : inout.length < 2 ^ 63) :
    low.x86_64.aes_ctr.apply k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  rcases hk with ⟨hkey, ⟨nk, rfl, h⟩ | ⟨vk, rfl, hv⟩ | ⟨hw, rfl, hwk, hr⟩⟩
  · exact nohw_ctr_apply_spec alg key nk h nonce counter inout hobj
  · simp only [low.x86_64.aes_ctr.apply]
    apply Ctr32Is.apply (hobj := hobj)
    exact fun iv bs _ hb => hv.ctr32 iv bs hb
  obtain ⟨_, he⟩ := hw_key_schedule hwk hr
  simp only [low.x86_64.aes_ctr.apply]
  apply Ctr32Is.apply (hobj := hobj)
  intro ivec blocks _ hb
  simpa only [he] using hw_ctr_dispatch_spec alg key hkey hw hwk hr ivec blocks hb

/-- `aes_ctr::apply_from_secret` is the same CTR mode, by a routine that takes
no branch on the counter. -/
theorem aes_ctr_apply_from_secret_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesKey)
    (hk : AesIs alg key k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8)
    (hobj : inout.length < 2 ^ 63) :
    low.x86_64.aes_ctr.apply_from_secret k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  rcases hk with ⟨hkey, ⟨nk, rfl, h⟩ | ⟨vk, rfl, hv⟩ | ⟨hw, rfl, hwk, hr⟩⟩
  · simp only [low.x86_64.aes_ctr.apply_from_secret]
    apply Ctr32Is.apply (hobj := hobj)
    exact fun iv bs _ _ => h.ctr32 iv bs
  · simp only [low.x86_64.aes_ctr.apply_from_secret]
    apply Ctr32Is.apply (hobj := hobj)
    exact fun iv bs _ hb => hv.ctr32 iv bs hb
  obtain ⟨hs, he⟩ := hw_key_schedule hwk hr
  simp only [low.x86_64.aes_ctr.apply_from_secret]
  apply Ctr32Is.apply (hobj := hobj)
  intro ivec blocks hn _
  have hU := usize_max_lt
  simp only [low.x86_64.aes_ctr.FromSecret.Insts.RindLowGenericCtrCtr32.ctr32]
  simpa only [he] using hw_ctr32_spec hw ivec blocks hs (by omega)

private theorem flat_bvs (l : List (Std.Array U8 16#usize)) :
    l.flatMap (fun b => bvs b.val) = bvs (l.flatMap (·.val)) := by simp [bvs, List.map_flatMap]

/-- `aes_cbc::encrypt` is SP 800-38A's CBC encryption of the blocks under the
key, from `iv`. -/
theorem aes_cbc_encrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesKey)
    (hk : AesIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    low.x86_64.aes_cbc.encrypt k iv blocks ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcEncrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  rcases hk.2 with ⟨nk, rfl, h⟩ | ⟨vk, rfl, hv⟩ | ⟨hw, rfl, hwk, hr⟩
  · simp only [low.x86_64.aes_cbc.encrypt]
    exact WP.spec_mono (h.cbc_encrypt iv blocks) fun _ hr => hr.2
  · simp only [low.x86_64.aes_cbc.encrypt]
    apply WP.spec_mono (hv.cbc_encrypt iv blocks hn)
    rintro r ⟨hl, h⟩
    rw [flat_bvs, flat_bvs, bvs_eq_of_load rfl]
    exact cbc_encrypt_chain alg key _ (fun _ => rfl) blocks.val r.val (loadBytes iv.val) hl h
  obtain ⟨hs, he⟩ := hw_key_schedule hwk hr
  simp only [low.x86_64.aes_cbc.encrypt]
  apply WP.spec_mono (hw_cbc_encrypt_spec hw iv blocks hs (by have := usize_max_lt; omega))
  rintro r ⟨hl, h⟩
  rw [flat_bvs, flat_bvs, bvs_eq_of_load rfl]
  exact cbc_encrypt_chain alg key _ he blocks.val r.val (loadBytes iv.val) hl h

/-- `aes_cbc::decrypt` is SP 800-38A's CBC decryption of the blocks under the
key, from `iv`, for blocks within Rust's `isize::MAX`-byte bound on any
object. -/
theorem aes_cbc_decrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesDecKey)
    (hk : AesDecIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hn : 16 * blocks.length ≤ Usize.max / 2) :
    low.x86_64.aes_cbc.decrypt k iv blocks ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcDecrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  rcases hk with ⟨hkey, ⟨nk, rfl, h⟩ | ⟨vk, rfl, hv⟩ | ⟨hw, rfl, hwk, hr⟩⟩
  · simp only [low.x86_64.aes_cbc.decrypt]
    exact WP.spec_mono (h.cbc_decrypt iv blocks) fun _ hr => hr.2
  · simp only [low.x86_64.aes_cbc.decrypt]
    apply WP.spec_mono (hv.cbc_decrypt iv blocks hn)
    rintro r ⟨hl, h⟩
    rw [flat_bvs, flat_bvs, bvs_eq_of_load rfl]
    exact cbc_decrypt_chain alg key _ (fun _ => rfl) blocks.val r.val (loadBytes iv.val) hl h
  obtain ⟨hs, hd⟩ := hw_dec_key_schedule hwk hr
  have hfit : 16 * blocks.length < 2 ^ 64 := by have := usize_max_lt; omega
  have hlegacy : low.x86_64.aes_cbc.hw_decrypt hw iv blocks ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcDecrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
    apply WP.spec_mono (hw_cbc_decrypt_spec hw iv blocks hs hfit)
    rintro r ⟨hl, h⟩
    rw [flat_bvs, flat_bvs, bvs_eq_of_load rfl]
    exact cbc_decrypt_chain alg key _ hd blocks.val r.val (loadBytes iv.val) hl h
  simp only [low.x86_64.aes_cbc.decrypt]
  split
  · simp only [low.x86_64.cpu.HaveVaesForAes.check, bind_ok]
    split
    · exact hlegacy
    · rename_i token _
      have hk' : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := by
        rw [hkey]; cases alg <;> decide
      have hround : vaesCbcRounds hw = VG.Spec.Aes.rounds (key.length / 4) := by
        cases hw <;> rcases hwk with ⟨rfl, _⟩ <;> simp [vaesCbcRounds, hkey, nk, VG.Spec.Aes.rounds]
      have hschedule : vaesCbcSchedule hw =
          Rind.Spec.Cbc.invExpandKey (vaesCbcRounds hw) (VG.Spec.Aes.expandKey key) := by
        rw [hround, rind.vale.vg.invExpandKey_eq alg key hkey]
        have bytes_eq (b : Std.Array U8 16#usize) :
            rind.spec.bvs b.val = leQuad32ToBytes (decodeKeyBlock b) :=
          bvs_eq_of_load (a := b) rfl
        cases hw <;> rcases hwk with ⟨rfl, h⟩ <;>
          simp [vaesCbcSchedule, ← h, leSeqQuad32ToBytes, List.flatMap_map, bytes_eq]
      apply WP.spec_mono (vaes_cbc_decrypt_spec hw token iv blocks hn key hk' hround hschedule)
      intro r h
      have bytes (s : CbcBlocks) : (cbcBlockBytes s).flatten = s.val.flatMap (fun b => bvs b.val) := rfl
      rw [← bytes r, h, ← bytes blocks]
      generalize hbs : cbcBlockBytes blocks = bs
      have hlen : ∀ b ∈ bs, List.length b = 16 := by
        rw [← hbs]
        intro b hb
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
        simp [rind.spec.bvs]
      clear hbs
      rw [show rind.spec.bvs iv.val = bvs iv.val from rfl]
      generalize bvs iv.val = v
      induction bs generalizing v with
      | nil => simp [VG.Spec.Cbc.decrypt, cbcDecrypt]
      | cons b bs ih =>
        have hb := hlen b (by simp)
        simp only [VG.Spec.Cbc.decrypt, List.flatten_cons]
        rw [cbcDecrypt, ite_eq_right (by simp [hb]), List.take_left' hb, List.drop_left' hb,
          rind.vale.vg.aesInv_eq alg key b hkey hb, VG.Spec.Cbc.xor,
          ih (fun b hb => hlen b (List.mem_cons_of_mem _ hb))]
  · exact hlegacy

end rind.x86_64
