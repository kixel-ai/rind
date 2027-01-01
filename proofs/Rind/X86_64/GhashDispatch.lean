module
public import Rind.Iter
public import Rind.GcmSpec
public import Rind.X86_64.GhashFold
public import Rind.X86_64.HashBlocksBridge
public import Rind.X86_64.PartialBlock
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# `Ghash` over any table

`Hashes H table` is `Ghash::add_blocks`'s one contract: whatever the CPU's
table, it continues GHASH with the key `H` over whole blocks. The rest of
`Ghash` follows from it alone: `add` zero-pads a last partial block, and
`add_lengths` hashes one block of lengths.
-/

local notation "P" => Polynomial (ZMod 2)

namespace rind.x86_64

/-- The GHASH state as a polynomial. -/
noncomputable def low.x86_64.ghash.Ghash.poly (g : low.x86_64.ghash.Ghash) : P := toPoly (blockBE g.current.val)

/-- `Ghash::add_blocks` with this table continues GHASH with the key `H`. No
Rust object is larger than `isize::MAX` bytes. -/
def Hashes (H : P) (table : low.x86_64.ghash.GhashTable) : Prop :=
  ∀ (g : low.x86_64.ghash.Ghash) (blocks : Slice (Std.Array U8 16#usize)), g.table = table →
    16 * blocks.length < 2 ^ 63 → low.x86_64.ghash.Ghash.add_blocks g blocks ⦃ g' => g'.table = table ∧
      g'.poly = ghashPoly H g.poly (blocks.val.map fun b => toPoly (blockBE b.val)) ⦄

/-! ## Bytes and blocks -/

theorem rev_blockBE (b : List U8) : reverseBytesQuad32 (blockBE b) = loadBytes b := reverseBytesQuad32_involutive _

theorem blockBE_store (x : BitVec 128) : blockBE (storeBytes x).val = reverseBytesQuad32 x := by
  rw [blockBE, load_store]

theorem blockBE_zero : blockBE (Std.Array.repeat 16#usize 0#u8).val = 0 := by decide

theorem poly_zero (table : low.x86_64.ghash.GhashTable) :
    low.x86_64.ghash.Ghash.poly ⟨table, Std.Array.repeat 16#usize 0#u8⟩ = 0 := by
  rw [low.x86_64.ghash.Ghash.poly, blockBE_zero, toPoly_zero]

theorem padBlocks_append (a b : List U8) (ha : a.length % 16 = 0) :
    padBlocks (a ++ b) = padBlocks a ++ padBlocks b := by
  have hj : a.length = 16 * (a.length / 16) := by omega
  have hr : chunksRest 16 a = [] := List.eq_nil_of_length_eq_zero (by rw [chunksRest_length]; omega)
  rw [padBlocks, padBlocks, padBlocks, chunksOf_append (by omega) _ _ _ hj, chunksRest_append (by omega) _ _ _ hj,
    hr, ite_eq_left rfl, List.append_nil, List.map_append, List.append_assoc]

/-- Whole blocks need no padding. -/
theorem padBlocks_flat (bs : List (Std.Array U8 16#usize)) :
    padBlocks (bs.flatMap (·.val)) = bs.map fun b => blockBE b.val := by
  induction bs with
  | nil => exact padBlocks_nil
  | cons b bs ih =>
    have hb : b.val.length = 16 := by simp
    rw [List.flatMap_cons, padBlocks_append _ _ (by omega), ih, padBlocks, chunksOf_16 _ hb,
      ite_eq_left (List.eq_nil_of_length_eq_zero (by rw [chunksRest_length, hb]))]
    rfl

/-- `as_chunks` splits off the whole blocks. -/
theorem as_chunks16_spec (s : Slice U8) :
    core.slice.Slice.as_chunks 16#usize s ⦃ p =>
      p.1.val.map (·.val) = chunksOf 16 s.val ∧ p.2.val = chunksRest 16 s.val ⦄ := by
  simp only [core.slice.Slice.as_chunks, show (16#usize).val = 16 from rfl,
    show ¬ (16 = 0) by decide, ite_false, WP.spec_ok]
  refine ⟨?_, by simp [Slice.from_val, chunksRest, Slice.length, Nat.mul_comm]⟩
  apply List.ext_getElem (by simp [Slice.from_val, chunksOf, Slice.length])
  intro i h1 h2
  simp [Slice.from_val, chunksOf, Std.Array.from_val, Nat.mul_comm]

private theorem and_not15_bv {w : Nat} (x m : BitVec w) (low : ∀ i, m.getLsbD i = decide (i < 4)) :
    (x &&& ~~~m).toNat = 16 * (x.toNat / 16) := by
  have e : x &&& ~~~m = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and, low]
    by_cases h : i < 4
    · simp [h]
    · simp [h, show 4 + (i - 4) = i by omega]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)]
  omega

/-- `len & !15` is a length's whole blocks. -/
theorem and_not15_val (x : Usize) : (x &&& ~~~15#usize).val = 16 * (x.val / 16) :=
  and_not15_bv (w := UScalarTy.Usize.numBits) x.bv (15#usize).bv fun i => Nat.testBit_two_pow_sub_one 4 i

/-! ## `add`, `add_lengths`, and `tag` -/

theorem usize_lt_64 (a : Usize) : a.val < 2 ^ 64 := by
  have := a.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at this <;> omega

theorem cast_u128_val (a : Usize) : (UScalar.cast .U128 a).val = a.val := by
  rw [UScalar.cast_val_eq, show UScalarTy.U128.numBits = 128 from rfl]
  exact Nat.mod_eq_of_lt ((usize_lt_64 a).trans (by decide))

/-- A length in bits, as a `u128` holds it. -/
theorem u128_bits_eq (a : Usize) (i : U128) (hi : i.val = (UScalar.cast .U128 a).val * 8) :
    i.bv = BitVec.ofNat 128 (8 * a.val) := by
  have := usize_lt_64 a
  rw [cast_u128_val] at hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  change i.val = _
  omega

section
variable {H : P} {table : low.x86_64.ghash.GhashTable} (h : Hashes H table) (g : low.x86_64.ghash.Ghash)
  (hg : g.table = table)
include h hg

/-- `Ghash::add` hashes any bytes, zero-padded to whole blocks. -/
theorem Hashes.add (bytes : Slice U8) (small : bytes.length < 2 ^ 63) :
    low.x86_64.ghash.Ghash.add g bytes ⦃ g' => g'.table = table ∧
      g'.poly = ghashPoly H g.poly ((padBlocks bytes.val).map toPoly) ⦄ := by
  rw [low.x86_64.ghash.Ghash.add]
  apply WP.spec_bind (as_chunks16_spec bytes)
  rintro ⟨blocks, tail⟩ ⟨hb, ht⟩
  simp only at hb ht ⊢
  have size : 16 * blocks.length ≤ bytes.length := by
    have l := congrArg List.length hb
    simp only [List.length_map, chunksOf_length] at l
    simp only [Slice.length] at l ⊢
    omega
  apply WP.spec_bind (h g blocks hg (by omega))
  rintro g1 ⟨t1, h1⟩
  have whole : blocks.val.map (fun b => toPoly (blockBE b.val)) = ((chunksOf 16 bytes.val).map blockBE).map toPoly := by
    simp only [← hb, List.map_map, Function.comp_def]
  rw [whole] at h1
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases empty : tail.val = []
  · rw [ite_eq_left (by simp [Slice.length, empty]), WP.spec_ok]
    refine ⟨t1, ?_⟩
    rw [h1, padBlocks, ← ht, ite_eq_left empty, List.append_nil]
  · have short : tail.length < 16 := by
      have := chunksRest_length 16 bytes.val
      rw [← ht] at this
      simp only [Slice.length]
      omega
    rw [ite_eq_right (by simpa [Slice.length] using empty)]
    apply WP.spec_bind (load_partial_spec tail short)
    intro b hlast
    simp only [lift, bind_ok]
    apply WP.spec_mono (h g1 _ t1 (by simp [Std.Array.to_slice, Slice.length]))
    rintro g2 ⟨t2, h2⟩
    refine ⟨t2, ?_⟩
    have last : blockBE b.val = tailBlock tail.val := by
      rw [tailBlock, blockBE, blockBE, loadBytes, loadBytes, List.map_append, List.map_replicate]
      exact congrArg (fun l => reverseBytesQuad32 (leBytesToQuad32 l)) hlast
    rw [h2, h1, padBlocks, ← ht, ite_eq_right empty, List.map_append, ghashPoly_append]
    simp only [Std.Array.to_slice, Slice.from_val, Std.Array.make_val, List.map_cons, List.map_nil, last]

/-- `Ghash::add_lengths` hashes the one block of `gcm_hash`'s bit lengths. -/
theorem Hashes.add_lengths (aad msg : Usize) (hm : msg.val < 2 ^ 61) :
    low.x86_64.ghash.Ghash.add_lengths g aad msg ⦃ g' => g'.table = table ∧
      g'.poly = gf128MulRev (g.poly +
        toPoly (insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * aad.val) 1) (8 * msg.val) 0)) H ⦄ := by
  unfold low.x86_64.ghash.Ghash.add_lengths
  step*
  case hmax =>
    subst i_post
    have := cast_u128_val aad
    have := usize_lt_64 aad
    have e8 : (8#u128).val = 8 := rfl
    have em : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
    rw [e8, em]; omega
  have h1 : i1.bv = BitVec.ofNat 128 (8 * aad.val) := by subst i_post; exact u128_bits_eq aad i1 i1_post
  have h4 : i4.bv = BitVec.ofNat 128 (8 * msg.val) := by subst i3_post; exact u128_bits_eq msg i4 i4_post
  have hb : block.bv = insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * aad.val) 1) (8 * msg.val) 0 := by
    simp only [block_post1, i2_post1, h1, h4]
    exact lengths_eq _ _ (by omega)
  have ha : blockBE a.val = block.bv := by
    have e : a.val = (core.num.U128.to_be_bytes block).val := by
      rw [a_post]; simp only [core.num.U128.to_be_bytes, Std.Array.from_val]
    rw [e, blockBE_to_be]
  subst s_post
  apply WP.spec_mono (h g _ hg (by simp [Std.Array.to_slice, Slice.length]))
  rintro g' ⟨t', h'⟩
  refine ⟨t', ?_⟩
  rw [h']
  simp only [Std.Array.to_slice, Slice.from_val, Std.Array.make_val, List.map_cons, List.map_nil, ha, hb,
    ghashPoly_cons, ghashPoly_nil]

end

theorem tag_eq (g : low.x86_64.ghash.Ghash) (mask : Std.Array U8 16#usize) :
    low.x86_64.ghash.Ghash.tag g mask = ok (storeBytes (loadBytes g.current.val ^^^ loadBytes mask.val)) := by
  simp only [low.x86_64.ghash.Ghash.tag, lift, bind_ok, to_le_bytes_eq, UScalar.bv_xor, from_le_bytes_bv]

/-! ## The tables of powers and the integer table -/

/-- A GHASH table whose blocks `Clmul::ghash` hashes with the powers `t`. -/
def ClmulOf (table : low.x86_64.ghash.GhashTable) (t : low.x86_64.ghash.Clmul) : Prop :=
  table = .Clmul ⟨t⟩ ∨ (∃ a, table = .Avx ⟨t⟩ a) ∨ ∃ a b, table = .VaesAvx2 a b ∧ a.lowPowers = t

theorem ClmulOf.hashes {H : P} (hH : Small H) {table : low.x86_64.ghash.GhashTable} {t : low.x86_64.ghash.Clmul}
    (ht : TableFor H t) (hg : ClmulOf table t) : Hashes H table := by
  rintro ⟨table', c⟩ blocks e small
  obtain rfl : table' = table := e
  have one := clmul_ghash_spec hH ht c blocks small
  rcases hg with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;>
  · simp only [low.x86_64.ghash.Ghash.add_blocks, low.x86_64.ghash.ClmulTable.clmul, low_powers_eq, bind_ok]
    apply WP.spec_bind one
    intro r hr
    exact (WP.spec_ok _).2 ⟨rfl, hr⟩

theorem nohw_hashes {H : P} (hH : Small H) {t : low.x86_64.ghash_nohw.NohwTable} (ht : integer.TableFor H t) :
    Hashes H (.Nohw t) := by
  rintro ⟨table', c⟩ blocks e _
  obtain rfl : table' = _ := e
  simp only [low.x86_64.ghash.Ghash.add_blocks]
  apply WP.spec_bind (integer.ghash_spec H hH t ht c blocks)
  intro r hr
  exact (WP.spec_ok _).2 ⟨rfl, hr⟩

end rind.x86_64
