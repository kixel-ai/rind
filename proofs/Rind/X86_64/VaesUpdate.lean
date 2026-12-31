module
public import Rind.X86_64.VaesUpdateCall
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# BoringSSL's VAES update kernels at the Rust boundary

`VaesKernel::cipher` (`low/x86_64/aes_gcm_vaes.rs`) passes its whole blocks
(AVX2) or its whole buffer (AVX-512) to one of rind's copies of BoringSSL's
`aes_gcm_{enc,dec}_update_vaes_*` kernels, whose results `VaesUpdateCall.lean`
proves. `avx2_bulk` and `avx512_bulk` prove the wrapper's contract,
`VaesBulkSpec`, from them, so the VAES tiers' seal and open need no hypothesis
about the kernels.
-/

namespace rind.x86_64
open rind.x86_64.aes

open low.x86_64.aes_gcm_vaes

/-- Zeros past a short block's bytes change nothing a load reads. -/
theorem loadBytes_pad (b : List U8) : loadBytes (b ++ List.replicate (16 - b.length) 0#u8) = loadBytes b := by
  apply eq_of_byte_eq
  intro i hi
  rw [loadBytes, loadBytes, byte_leBytesToQuad32 _ hi, byte_leBytesToQuad32 _ hi, List.map_append,
    List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
  by_cases hb : i < b.length
  · rw [List.getElem?_append_left (by simpa using hb)]
  · have hb' : (b.map (·.bv)).length ≤ i := by simpa using hb
    rw [List.getElem?_append_right hb', List.getElem?_eq_none hb']
    simp only [List.length_map, List.map_replicate, List.getElem?_replicate]
    split <;> rfl

/-- GHASH's blocks of any bytes are the byte-reversed loads of each 16,
the last zero-padded. -/
theorem padBlocks_blockAt (l : List U8) :
    (padBlocks l).map toPoly =
      (List.range ((l.length + 15) / 16)).map fun k => toPoly (reverseBytesQuad32 (blockAt l k)) := by
  have hr := chunksRest_length 16 l
  have hw : ((chunksOf 16 l).map blockBE).map toPoly =
      (List.range (l.length / 16)).map fun k => toPoly (reverseBytesQuad32 (blockAt l k)) := by
    simp only [chunksOf, List.map_map]; rfl
  rw [padBlocks, List.map_append, hw]
  split
  · rename_i he
    rw [he] at hr
    rw [show (l.length + 15) / 16 = l.length / 16 by simp at hr; omega, List.map_nil, List.append_nil]
  · rename_i he
    have hne : l.length % 16 ≠ 0 := fun h0 => he (List.eq_nil_of_length_eq_zero (by rw [hr, h0]))
    have ht : tailBlock (chunksRest 16 l) = reverseBytesQuad32 (blockAt l (l.length / 16)) := by
      rw [tailBlock, blockBE, loadBytes_pad, blockAt, ← chunksRest,
        List.take_of_length_le (by rw [hr]; omega)]
    rw [show (l.length + 15) / 16 = l.length / 16 + 1 by omega, List.range_succ, List.map_append,
      List.map_singleton, List.map_singleton, ht]

/-- The AVX2 kernels meet the naked call's contract for a table made from
the hash key. -/
theorem avx2_bulk (ENC : Bool) (h : U128) (t : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (hh : toPoly h.bv = polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (j0 : Quad32) (inout : Slice U8)
    (hbig : inout.length < 2 ^ 63) :
    VaesBulkSpec ENC (initialized h (.Avx2 t)) hk alg kw j0 inout := by
  intro c some
  have hn : (inout.val.take ((initialized h (.Avx2 t)).bulkLen inout.length)).length =
      16 * (inout.length / 16) := by
    have hle : 16 * (inout.length / 16) ≤ inout.val.length := by
      change 16 * (inout.length / 16) ≤ inout.length; omega
    simp only [VaesKernel.bulkLen, initialized, List.length_take]
    exact Nat.min_eq_left hle
  have hbig : (inout.val.take ((initialized h (.Avx2 t)).bulkLen inout.length)).length < 2 ^ 63 :=
    lt_of_le_of_lt (List.length_take_le' _ _) hbig
  have fits : (inout.val.take ((initialized h (.Avx2 t)).bulkLen inout.length)).length ≤ Usize.max :=
    (List.length_take_le' _ _).trans inout.property
  generalize inout.val.take ((initialized h (.Avx2 t)).bulkLen inout.length) = bulk at hn hbig fits some ⊢
  have h16 : bulk.length % 16 = 0 := by rw [hn]; omega
  obtain ⟨xi', out, hu, hl, hblocks, hacc⟩ := avx2_update_spec ENC h t hk alg kw hkey
    (reverseBytesQuad32 (inc32 j0 1)) (reverseBytesQuad32 c) bulk some h16 hbig fits
  refine ⟨reverseBytesQuad32 xi', out, ?_, ?_, ?_⟩
  · rw [reverseBytesQuad32_involutive]; exact hu
  · apply eq_gctr
    · simp only [bvs, List.length_map, hl]
    · intro j hj
      have hj' : j < bulk.length := by simpa [bvs] using hj
      have hk : j / 16 < bulk.length / 16 := by omega
      have he := congrArg (byte · (j % 16)) (hblocks (j / 16) hk)
      simp only [byte_xor, byte_blockAt _ _ (Nat.mod_lt j (by omega)), Nat.div_add_mod,
        reverseBytesQuad32_involutive] at he
      rw [he, ksByte, BitVec.xor_comm]
  · have hX : (if ENC then out else bulk).length = bulk.length := by split <;> simp [hl]
    rw [← hh, hacc, reverseBytesQuad32_involutive, padBlocks_blockAt, hX,
      show (bulk.length + 15) / 16 = bulk.length / 16 by omega]

/-- The AVX-512 kernels meet the naked call's contract for a table made from
the hash key. -/
theorem avx512_bulk (ENC : Bool) (h : U128) (t : low.x86_64.cpu.HaveAvx512ForAesGcm)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (hh : toPoly h.bv = polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (j0 : Quad32) (inout : Slice U8)
    (hbig : inout.length < 2 ^ 63) :
    VaesBulkSpec ENC (initialized h (.Avx512 t)) hk alg kw j0 inout := by
  intro c some
  have hbig : (inout.val.take ((initialized h (.Avx512 t)).bulkLen inout.length)).length < 2 ^ 63 :=
    lt_of_le_of_lt (List.length_take_le' _ _) hbig
  have fits : (inout.val.take ((initialized h (.Avx512 t)).bulkLen inout.length)).length ≤ Usize.max :=
    (List.length_take_le' _ _).trans inout.property
  generalize inout.val.take ((initialized h (.Avx512 t)).bulkLen inout.length) = bulk at hbig fits some ⊢
  obtain ⟨xi', out, hu, hl, hbytes, hacc⟩ := avx512_update_spec ENC h t hk alg kw hkey
    (reverseBytesQuad32 (inc32 j0 1)) (reverseBytesQuad32 c) bulk some hbig fits
  refine ⟨reverseBytesQuad32 xi', out, ?_, ?_, ?_⟩
  · rw [reverseBytesQuad32_involutive]; exact hu
  · apply eq_gctr
    · simp only [bvs, List.length_map, hl]
    · intro j hj
      rw [hbytes j (by simpa [bvs] using hj), reverseBytesQuad32_involutive, ksByte]
  · have hX : (if ENC then out else bulk).length = bulk.length := by split <;> simp [hl]
    rw [← hh, hacc, reverseBytesQuad32_involutive, padBlocks_blockAt, hX]

/-- A kernel made from the hash key `h` holds its sixteen powers. -/
theorem avx512Powers_of (t : low.x86_64.ghash.GhashTableAvx512) (h : U128)
    (token : low.x86_64.cpu.HaveAvx512ForAesGcm) (hv : t.vaes = initialized h (.Avx512 token)) :
    Avx512Powers (toPoly h.bv) t := by
  obtain ⟨s, hp, hs⟩ := avx512_powers h token
  exact ⟨s, hv ▸ hp, hs⟩

end rind.x86_64
