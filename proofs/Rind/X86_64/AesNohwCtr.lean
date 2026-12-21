module
public import Rind.X86_64.AesNohwCtrLoop
public import Rind.X86_64.AesModesSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes
set_option linter.dupNamespace false

/-! # The SSE2 CTR32 wrapper

The generic CTR driver passes a slice of whole blocks. The SSE2
wrapper flattens this to bytes and restores the original shape on
return. Express its result with the same counter blocks as AES-NI.
-/

namespace rind.x86_64.low.x86_64.aes_nohw

/-- AES-NI and GCM count the same low word in opposite byte orders. -/
theorem counter_rev (J : Quad32) (i : Nat) :
    aesCtr32Block (reverseBytesQuad32 J) i = reverseBytesQuad32 (inc32 J i) := by
  rw [aesCtr32Block, inc32, rev_closed, rev_closed]
  generalize BitVec.ofNat 32 i = c
  simp only [bswap32]
  bv_decide

/-- Every block is XORed with AES of its own wrapping, big-endian counter. -/
theorem KeyIs.ctr32 {alg : Algorithm} {kw : List (BitVec 32)} {k : NohwKey} (h : KeyIs alg kw k)
    (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) (hn : 16 * blocks.length ≤ Usize.max) :
    NohwKey.Insts.RindLowGenericCtrCtr32.ctr32 k ivec blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt alg kw (aesCtr32Block (loadBytes ivec.val) i) ⦄ := by
  simp only [NohwKey.Insts.RindLowGenericCtrCtr32.ctr32, NohwKey.ctr32, core.slice.Slice.is_empty,
    bind_ok, decide_eq_true_eq]
  split
  · rename_i hz
    have hz' : blocks.val.length = 0 := hz
    simp [List.length_eq_zero_iff.mp hz', Slice.length]
  apply WP.spec_bind h.schedule
  intro s hs
  have hflat : (blocks.val.flatMap (·.val)).length ≤ Usize.max := by rw [length_flatMap16]; exact hn
  let J := reverseBytesQuad32 (loadBytes ivec.val)
  have hiv : blockQ ivec = reverseBytesQuad32 J := by rw [blockQ_load, reverseBytesQuad32_involutive]
  simp only [core.slice.SliceArray.as_flattened_mut, dite_eq_left hflat, bind_ok, uncurry_apply_pair]
  step with ctr32_spec alg kw s hs J ivec hiv as ⟨out, hl, ho⟩
  simp only [Slice.from_val, Slice.length, length_flatMap16] at hl ho ⊢
  refine ⟨by simp, ?_⟩
  intro i hi
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]
  rw [Std.Array.from_slice_val _ _ (by simp only [Slice.from_val, List.length_take, List.length_drop]; simp; omega),
    Slice.from_val]
  apply eq_of_byte_eq
  intro j hj
  have hpos : 16 * i + j < 16 * blocks.val.length := by omega
  have hh := ho _ hpos
  have hd : (16 * i + j) / 16 = i := by omega
  have hm : (16 * i + j) % 16 = j := by omega
  rw [getElem!_flatMap16 _ hpos, ksByte, hd, hm, ← counter_rev, ← hiv, blockQ_load, getElem!_pos blocks.val i hi] at hh
  rw [byte_xor, loadBytes, loadBytes, byte_leBytesToQuad32 _ hj, byte_leBytesToQuad32 _ hj,
    getElem!_bvs _ (by simp; omega), getElem!_bvs _ (by simp; omega)]
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, Nat.mul_comm i] using hh

end rind.x86_64.low.x86_64.aes_nohw
