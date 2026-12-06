module
public import Rind.X86_64.Funs
public import Rind.SlhDsa
@[expose] public section

/-!
# SLH-DSA's addresses on x86_64

`mid::slhdsa::Address` holds FIPS 205's 32-byte address `ADRS` (figure 2).
`set_layer`, `set_keypair`, `set_chain`, `set_tree_height`, `set_hash`, and
`set_tree_index` each write the word table 1's member function of that name
does. `set_type` writes the type word's low byte alone, the only one a type
below 256 sets, and leaves the words below it for the caller to set, where
`setTypeAndClear` clears them.
-/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64

namespace SlhDsaAddress

/-- An address's bytes, FIPS 205's `ADRS`. -/
def bytes (a : mid.slhdsa.Address) : List Byte := a.val.map (·.bv)

theorem bytes_length (a : mid.slhdsa.Address) : (bytes a).length = 32 := by
  simp [bytes]

theorem toLEBytes_succ {w : ℕ} (b : BitVec (w + 8)) :
    b.toLEBytes = b.setWidth 8 :: ((b >>> 8).setWidth w).toLEBytes := by
  rw [BitVec.toLEBytes.eq_1, ite_eq_left (show w + 8 > 0 by omega)]
  rfl

theorem toLEBytes_zero (b : BitVec 0) : b.toLEBytes = [] := by
  rw [BitVec.toLEBytes.eq_1, ite_eq_right (show ¬ 0 > 0 by omega)]

/-- `u32::to_be_bytes` writes FIPS 205's `toByte(x, 4)`. -/
theorem toBEBytes_eq_toByte (x : U32) : x.bv.toBEBytes = toByte x.val 4 := by
  have hx : x.val = x.bv.toNat := rfl
  rw [hx]
  generalize x.bv = b
  have hb := b.isLt
  rw [BitVec.toBEBytes, toLEBytes_succ, toLEBytes_succ, toLEBytes_succ, toLEBytes_succ,
    toLEBytes_zero]
  simp only [toByte, List.range_succ, List.range_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat] at hb ⊢ <;> omega

/-- Writing a word's big-endian bytes from `off` puts them there. -/
theorem setSlice_bytes (a : mid.slhdsa.Address) (off : Nat) (w : List U8) (hw : w.length = 4)
    (hoff : off + 4 ≤ 32) :
    (a.val.setSlice! off w).map (·.bv) = put (bytes a) off (w.map (·.bv)) := by
  have ha : a.val.length = 32 := by simp
  simp only [List.setSlice!, put, bytes, List.map_append, List.map_take, List.map_drop,
    List.length_map, hw, ha, show min 4 (32 - off) = 4 by omega, List.take_of_length_le (l := w)
      (by omega : w.length ≤ 4)]

/-- The shape of each word setter's translation: `self[off..off + 4]` takes
`x.to_be_bytes()`. -/
theorem set_word_spec (a : mid.slhdsa.Address) (x : U32) (off : Usize) (hoff : off.val + 4 ≤ 32)
    (e : Usize) (he : e.val = off.val + 4) :
    (do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a { start := off, «end» := e }
      let b ← lift (core.num.U32.to_be_bytes x)
      let s1 ← lift (Array.to_slice b)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      ok (index_mut_back s2)) ⦃ a' => bytes a' = put (bytes a) off.val (toByte x.val 4) ⦄ := by
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step a { start := off, «end» := e }
    (by scalar_tac) (by scalar_tac) as ⟨s, back, hs, hsl, hback⟩
  step with core.num.U32.to_be_bytes.step_spec x as ⟨b, hb⟩
  rw [show lift b.to_slice = ok b.to_slice from rfl, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s b.to_slice
    (by simp [hsl, he]) as ⟨s2, hs2⟩
  subst hs2
  have hbl : b.val.length = 4 := by simp
  have hts : b.to_slice.val = b.val := Array.val_to_slice b
  rw [bytes, hback, hts, setSlice_bytes a off.val b.val hbl hoff, hb, List.map_map]
  congr 1
  rw [← toBEBytes_eq_toByte]
  simp

theorem set_layer_spec (a : mid.slhdsa.Address) (l : U32) :
    mid.slhdsa.Address.set_layer a l ⦃ a' => bytes a' = setLayerAddress (bytes a) l.val ⦄ :=
  set_word_spec a l 0#usize (by simp) 4#usize (by simp)

theorem set_keypair_spec (a : mid.slhdsa.Address) (i : U32) :
    mid.slhdsa.Address.set_keypair a i ⦃ a' => bytes a' = setKeyPairAddress (bytes a) i.val ⦄ :=
  set_word_spec a i 20#usize (by simp) 24#usize (by simp)

theorem set_chain_spec (a : mid.slhdsa.Address) (i : U32) :
    mid.slhdsa.Address.set_chain a i ⦃ a' => bytes a' = setChainAddress (bytes a) i.val ⦄ :=
  set_word_spec a i 24#usize (by simp) 28#usize (by simp)

theorem set_tree_height_spec (a : mid.slhdsa.Address) (z : U32) :
    mid.slhdsa.Address.set_tree_height a z ⦃ a' => bytes a' = setTreeHeight (bytes a) z.val ⦄ :=
  set_chain_spec a z

theorem set_hash_spec (a : mid.slhdsa.Address) (i : U32) :
    mid.slhdsa.Address.set_hash a i ⦃ a' => bytes a' = setHashAddress (bytes a) i.val ⦄ :=
  set_word_spec a i 28#usize (by simp) 32#usize (by simp)

theorem set_tree_index_spec (a : mid.slhdsa.Address) (i : U32) :
    mid.slhdsa.Address.set_tree_index a i ⦃ a' => bytes a' = setTreeIndex (bytes a) i.val ⦄ :=
  set_hash_spec a i

end SlhDsaAddress

end rind.x86_64
