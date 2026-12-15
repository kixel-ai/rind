module
public import Rind.Slice
public import Rind.X86_64.AesGcmBy8
public import Rind.X86_64.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# rind's SSE AES-GCM, `tagged`

`aes_gcm::tagged` on a PCLMULQDQ GHASH table, which `by8` hashes, is Vale's
`gcm_encrypt_LE` and `gcm_decrypt_LE` for a 96-bit nonce, without their bound
of 2^32 bytes: its counter block is `compute_iv_BE`'s, its length block
`gcm_hash`'s, and its tag GCTR on the hash under that counter block.
-/

local notation "P" => Polynomial (ZMod 2)

namespace rind.x86_64
open rind.x86_64.symmetric

/-- On a Rust slice the table hashes the zero-padded blocks. The byte-oriented
kernels prove this on arbitrary lists, but the callbacks take actual slices. -/
def GhashOnSlices (H : P) (tb : low.x86_64.ghash.GhashTable) : Prop :=
  ∀ (c : BitVec 128) (b : Slice U8), b.length < 2 ^ 63 → low.x86_64.ghash.Ghash.add ⟨tb, c⟩ b ⦃ g =>
    g.table = tb ∧ toPoly g.current = ghashPoly H (toPoly c) ((padBlocks b.val).map toPoly) ⦄

theorem GhashOf.onSlices {H : P} {tb : low.x86_64.ghash.GhashTable} (hg : GhashOf H tb) :
    GhashOnSlices H tb := by
  intro c b _
  obtain ⟨y, hy, hp⟩ := hg c b.val
  rw [low.x86_64.ghash.Ghash.add, hy, WP.spec_ok]
  exact ⟨rfl, hp⟩

/-- Aeneas bounds the element count. The byte count must also fit a
`usize` and Rust's maximum object size on x86_64 (`isize::MAX`). -/
def HashesBlocks (H : P) (hash : BlockHash) : Prop :=
  ∀ xi (blocks : Slice (Std.Array U8 16#usize)), 16 * blocks.length ≤ Usize.max →
    16 * blocks.length < 2 ^ 63 → hash xi blocks ⦃ r => toPoly (blockBE r.val) =
    ghashPoly H (toPoly (blockBE xi.val)) (blocks.val.map fun b => toPoly (blockBE b.val)) ⦄

private theorem ghash_chunks (s : Slice U8) :
    core.slice.Slice.as_chunks 16#usize s ⦃ p =>
      p.1.val.map (·.val) = chunksOf 16 s.val ∧ p.2.val = chunksRest 16 s.val ⦄ := by
  simp only [core.slice.Slice.as_chunks, show (16#usize).val = 16 from rfl,
    show ¬ (16 = 0) by decide, ite_false, WP.spec_ok]
  refine ⟨?_, by simp [Slice.from_val, chunksRest, Slice.length, Nat.mul_comm]⟩
  apply List.ext_getElem (by simp [Slice.from_val, chunksOf, Slice.length])
  intro i h1 h2
  simp [Slice.from_val, chunksOf, Std.Array.from_val, Nat.mul_comm]

/-- Both fallback tables hash the whole blocks, then a single padded block
only when there is a tail. The callback sees the state in memory order. -/
theorem add_by_spec (H : P) (hash : BlockHash) (hh : HashesBlocks H hash)
    (g : low.x86_64.ghash.Ghash) (data : Slice U8) (hobj : data.length < 2 ^ 63) :
    g.add_by data.val hash ⦃ out => out.table = g.table ∧
      toPoly out.current = ghashPoly H (toPoly g.current) ((padBlocks data.val).map toPoly) ⦄ := by
  simp only [low.x86_64.ghash.Ghash.add_by, dite_eq_left data.property, Slice.val_from, byte_reverse_eq, bind_ok]
  apply WP.spec_bind (ghash_chunks data)
  rintro ⟨blocks, tail⟩ ⟨hb, ht⟩
  simp only at hb ht
  have size : 16 * blocks.length ≤ data.length := by
    have h := congrArg List.length hb
    simp only [List.length_map, chunksOf_length, Slice.length] at h ⊢
    omega
  apply WP.spec_bind (hh _ blocks (size.trans data.property) (size.trans_lt hobj))
  intro xi hx
  have hbm : blocks.val.map (fun b => toPoly (blockBE b.val)) =
      (chunksOf 16 data.val).map (toPoly ∘ blockBE) := by
    simp only [← hb, List.map_map, Function.comp_def]
  have hxi : blockBE (storeBytes (reverseBytesQuad32 g.current)).val = g.current := by
    rw [blockBE, load_store, reverseBytesQuad32_involutive]
  rw [hxi, hbm] at hx
  by_cases he : tail.val = []
  · simp only [he, ite_true, bind_ok, WP.spec_ok, true_and]
    rw [padBlocks, ← ht, ite_eq_left he, List.append_nil, List.map_map]
    exact hx
  · simp only [he, ite_false]
    apply WP.spec_bind (hh xi _ (by simp [Slice.length, Slice.from_val]; scalar_tac)
      (by simp [Slice.length, Slice.from_val]))
    intro last hl
    simp only [WP.spec_ok, true_and]
    have hlast : blockBE (storeBytes (low.x86_64.ghash.loadPadded tail.val)).val = tailBlock tail.val := by
      rw [blockBE, load_store]; rfl
    rw [padBlocks, ← ht, ite_eq_right he, List.map_append, List.map_map, List.map_singleton, ghashPoly_append]
    rw [Slice.from_val, List.map_singleton, hlast, hx] at hl
    exact hl

/-! ## The length block -/

@[step]
theorem mul_h_spec (H : P) (hH : Small H) (t : low.x86_64.ghash.Clmul) (ht : TableFor H t) (x : BitVec 128) :
    low.x86_64.ghash.Clmul.mul_h t x ⦃ y => toPoly y = gf128MulRev (toPoly x) H ⦄ := by
  obtain ⟨y, hy, hp⟩ := mul_h_eq H hH t ht x
  rw [hy, WP.spec_ok]; exact hp

/-- The final block is hashed either by a table of powers or by ordinary GHASH. -/
def LengthsOf (H : P) (table : low.x86_64.ghash.GhashTable) : Prop :=
  (∃ t, table.clmul = ok (some t) ∧ TableFor H t) ∨
  (table.clmul = ok none ∧ GhashOnSlices H table)

/-- Integer GHASH feeds IVs and length blocks to the same whole-block routine. -/
theorem nohw_hashes (H : P) (t : low.x86_64.ghash_nohw.NohwTable) (ht : HashesBlocks H t.ghash) :
    GhashOnSlices H (.Nohw t) ∧ LengthsOf H (.Nohw t) := by
  have hg : GhashOnSlices H (.Nohw t) := fun c => add_by_spec H t.ghash ht ⟨.Nohw t, c⟩
  exact ⟨hg, .inr ⟨rfl, hg⟩⟩

/-- The assembly callback on a nonempty whole-block slice. -/
def Ssse3Call (H : P) (t : low.x86_64.ghash_ssse3_x86_64.Ssse3Table) : Prop :=
  ∀ xi (blocks : Slice (Std.Array U8 16#usize)) (len : BitVec 64),
      0 < blocks.length → len.toNat = 16 * blocks.length → len.toNat < 2 ^ 63 →
      low.x86_64.ghash_ssse3_x86_64.gcm_ghash_ssse3 xi t blocks len ⦃ r =>
        toPoly (blockBE r.val) = ghashPoly H (toPoly (blockBE xi.val))
          (blocks.val.map fun b => toPoly (blockBE b.val)) ⦄

/-- Only the nonempty case needs an assembly theorem. Its byte count is
the exact size of the slice, even before rounding down in the kernel. -/
theorem ssse3_hashes (H : P) (t : low.x86_64.ghash_ssse3_x86_64.Ssse3Table)
    (call : Ssse3Call H t) :
    GhashOnSlices H (.Ssse3 t) ∧ LengthsOf H (.Ssse3 t) := by
  have ht : HashesBlocks H t.ghash := by
    intro xi blocks _ hn
    unfold low.x86_64.ghash_ssse3_x86_64.Ssse3Table.ghash
    split
    · rename_i h
      simp only [h, List.map_nil, ghashPoly_nil, WP.spec_ok]
    · rename_i h
      have hl : (BitVec.ofNat 64 (16 * blocks.length)).toNat = 16 * blocks.length :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
      exact call xi blocks _ (List.length_pos_of_ne_nil h) hl (by rw [hl]; exact hn)
  have hg : GhashOnSlices H (.Ssse3 t) := fun c => add_by_spec H t.ghash ht ⟨.Ssse3 t, c⟩
  exact ⟨hg, .inr ⟨rfl, hg⟩⟩

private theorem clmul_eq {table : low.x86_64.ghash.GhashTable} {t : low.x86_64.ghash.Clmul}
    (hg : ClmulOf table t ∨ ∃ a, table = .Avx512 a ∧ a.vaes.lowPowers = t) :
    table.clmul = ok (some t) := by
  rcases hg with (rfl | ⟨k, rfl⟩ | ⟨k1, k2, rfl, rfl⟩) | ⟨k, rfl, rfl⟩ <;>
    simp only [low.x86_64.ghash.GhashTable.clmul, low.x86_64.ghash.ClmulTable.clmul,
      low.x86_64.aes_gcm_vaes.VaesKernel.low_powers, bind_ok]

theorem lengthsOf_clmul {H : P} {table : low.x86_64.ghash.GhashTable} {t : low.x86_64.ghash.Clmul}
    (ht : TableFor H t) (hg : ClmulOf table t ∨ ∃ a, table = .Avx512 a ∧ a.vaes.lowPowers = t) :
    LengthsOf H table := by
  exact .inl ⟨t, clmul_eq hg, ht⟩

/-- Feeding a big-endian length field to `Ghash::add` hashes exactly one block. -/
private theorem padLengths (u : U128) : padBlocks (core.num.U128.to_be_bytes u).val = [u.bv] := by
  have hlen : (core.num.U128.to_be_bytes u).val.length = 16 := by simp
  have hrest : chunksRest 16 (core.num.U128.to_be_bytes u).val = [] :=
    List.eq_nil_of_length_eq_zero (by rw [chunksRest_length, hlen])
  rw [padBlocks, chunksOf_16 _ hlen, ite_eq_left hrest, List.append_nil, List.map_singleton, blockBE_to_be]

theorem add_lengths_spec (g : low.x86_64.ghash.Ghash) (H : P) (hH : Small H)
    (hg : LengthsOf H g.table) (a m : Usize)
    (hm : m.val < 2 ^ 61) :
    g.add_lengths a m ⦃ g' => g'.table = g.table ∧
      toPoly g'.current = gf128MulRev (toPoly g.current +
        toPoly (insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * a.val) 1) (8 * m.val) 0)) H ⦄ := by
  unfold low.x86_64.ghash.Ghash.add_lengths
  step*
  case hmax =>
    subst i_post
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    have ha : a.val < 2 ^ 64 := by
      have := a.hBounds
      rcases System.Platform.numBits_eq with h | h <;>
        simp only [UScalarTy.numBits, h] at this <;> omega
    rw [Nat.mod_eq_of_lt (by omega : a.val < 2 ^ 128)]
    have e8 : (8#u128).val = 8 := rfl
    have em : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
    rw [e8, em]; omega
  have h1 : i1.bv = BitVec.ofNat 128 (8 * a.val) := by
    apply BitVec.eq_of_toNat_eq
    subst i_post
    simp only [UScalar.bv_toNat, BitVec.toNat_ofNat, i1_post, UScalar.cast_val_eq]
    scalar_tac
  have h4 : i4.bv = BitVec.ofNat 128 (8 * m.val) := by
    apply BitVec.eq_of_toNat_eq
    subst i3_post
    simp only [UScalar.bv_toNat, BitVec.toNat_ofNat, i4_post, UScalar.cast_val_eq]
    scalar_tac
  have hb : block.bv = insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * a.val) 1) (8 * m.val) 0 := by
    simp only [block_post1, i2_post1, h1, h4]
    exact lengths_eq _ _ (by omega)
  rcases hg with ⟨t, hc, ht⟩ | ⟨hc, hgh⟩
  · simp only [hc, bind_ok, u128_to_m128i_eq, core.core_arch.x86.sse2._mm_xor_si128]
    apply WP.spec_bind (mul_h_spec H hH _ ht _)
    intro y hy
    rw [WP.spec_ok]
    exact ⟨rfl, by change toPoly y = _; rw [hy, toPoly_xor, hb]⟩
  · simp only [hc, bind_ok, lift]
    apply WP.spec_mono (hgh g.current (core.num.U128.to_be_bytes block).to_slice
      (by simp [Slice.length]))
    rintro y ⟨hy, hyp⟩
    rw [Std.Array.val_to_slice, padLengths, hb, List.map_singleton, ghashPoly_cons, ghashPoly_nil] at hyp
    exact ⟨hy, hyp⟩

/-! ## The counter block and the tag -/

theorem counter_bits (hLE : Quad32) (l : List (BitVec 8)) (hl : l.length = 12) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.fromLEBytes (l.drop 8))) ||| 1#64 <<< 56) ++
      BitVec.setWidth 64 (BitVec.fromLEBytes (l.take 8)) = reverseBytesQuad32 (computeIvBE hLE l) := by
  rw [computeIvBE_96 hLE l hl]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_reverseBytesQuad32 _ hk]
  by_cases h1 : k < 64
  · have hp : ¬ 8 * (15 - k / 8) + k % 8 < 32 := by omega
    simp only [BitVec.getLsbD_append, h1, hp, ite_true, ite_false, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      getLsbD_fromLEBytes]
    rw [getLsbD_reverseBytesQuad32 _ (by omega), getLsbD_leBytesToQuad32 _ (by omega)]
    have e : 8 * (15 - (32 + (8 * (15 - k / 8) + k % 8 - 32)) / 8) + (32 + (8 * (15 - k / 8) + k % 8 - 32)) % 8
      = k := by omega
    rw [e, decide_eq_true (by omega : 8 * (15 - k / 8) + k % 8 - 32 < 96)]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, decide_true, Bool.true_and,
      List.getElem?_append_left (by omega : k / 8 < l.length), show k / 8 < 8 by omega, ite_true]
  · by_cases h2 : k < 96
    · have hp : ¬ 8 * (15 - k / 8) + k % 8 < 32 := by omega
      simp only [BitVec.getLsbD_append, h1, hp, ite_false, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_fromLEBytes]
      rw [getLsbD_reverseBytesQuad32 _ (by omega), getLsbD_leBytesToQuad32 _ (by omega)]
      have e : 8 * (15 - (32 + (8 * (15 - k / 8) + k % 8 - 32)) / 8) + (32 + (8 * (15 - k / 8) + k % 8 - 32)) % 8
        = k := by omega
      rw [e, decide_eq_true (by omega : 8 * (15 - k / 8) + k % 8 - 32 < 96), decide_eq_true (by omega : k - 64 < 64),
        decide_eq_true (by omega : k - 64 < 32)]
      have hb : (k - 64 < 56) = True := by simp only [eq_iff_iff, iff_true]; omega
      have i1 : (k - 64) / 8 = k / 8 - 8 := by omega
      have i2 : (k - 64) % 8 = k % 8 := by omega
      simp only [hb, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.true_and, i1, i2, List.getElem!_eq_getElem?_getD,
        List.getElem?_drop, List.getElem?_append_left (by omega : k / 8 < l.length), show 8 + (k / 8 - 8) = k / 8 by omega]
    · have hp : 8 * (15 - k / 8) + k % 8 < 32 := by omega
      simp only [BitVec.getLsbD_append, h1, hp, ite_false, ite_true, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, decide_eq_false (by omega : ¬ k - 64 < 32), Bool.false_and,
        Bool.and_false, Bool.false_or, BitVec.getLsbD_one]
      interval_cases k <;> simp

theorem counter_block_eq (hLE : Quad32) (nonce : Std.Array U8 12#usize) :
    ∃ y0, low.x86_64.aes_gcm.counter_block nonce = ok y0 ∧
      loadBytes y0.val = reverseBytesQuad32 (computeIvBE hLE (nonce.val.map (·.bv))) := by
  simp only [low.x86_64.aes_gcm.counter_block, core.core_arch.x86.sse2._mm_set_epi64x, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [load_store]
  have := counter_bits hLE (nonce.val.map (·.bv)) (by simp)
  rw [← List.map_drop, ← List.map_take] at this
  exact this

/-! ## One GHASH reduction over a short record -/

private theorem packed_eq (b : List U8) :
    (low.x86_64.aes_gcm.packed b).map reverseBytesQuad32 = padBlocks b := by
  simp only [low.x86_64.aes_gcm.packed, padBlocks, List.map_append, List.map_map]
  split <;> rfl

/-- Comparing the byte indices with the length keeps exactly the bytes
written back by `store_partial`. -/
private theorem keep_eq (c : BitVec 128) (n : Nat) (hn : n < 16) :
    low.x86_64.aes_gcm.keep c n =
      ok (low.x86_64.ghash.loadPadded ((low.x86_64.aes_gcm.bytes c).take n)) := by
  simp only [low.x86_64.aes_gcm.keep, core.core_arch.x86.sse2._mm_set1_epi8,
    core.core_arch.x86.sse2._mm_setr_epi8, core.core_arch.x86.sse2._mm_cmpgt_epi8,
    core.core_arch.x86.sse2._mm_and_si128, bind_ok]
  congr 1
  apply eq_of_byte_eq
  intro i hi
  have hand (x y : BitVec 128) : byte (x &&& y) i = byte x i &&& byte y i := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [byte, hj]
  rw [hand, byte_ofBytes _ hi, byte_ofBytes _ hi]
  change (byte c i &&& if (BitVec.ofNat 8 n).toInt >
      (byte (leBytesToQuad32 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]) i).toInt
      then 255 else 0) = _
  have indices : byte (leBytesToQuad32 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]) i =
      BitVec.ofNat 8 i := by interval_cases i <;> decide
  rw [indices]
  have pos (j : Nat) (hj : j < 16) : (BitVec.ofNat 8 j).toInt = (j : Int) := by
    interval_cases j <;> decide
  rw [pos n hn, pos i hi, low.x86_64.ghash.loadPadded, loadBytes, byte_leBytesToQuad32 _ hi,
    List.map_append, List.map_take, bytes_bv, List.map_replicate]
  have hl : (leQuad32ToBytes c).length = 16 := by simp [leQuad32ToBytes]
  rw [List.getElem!_eq_getElem?_getD]
  by_cases h : i < n
  · rw [ite_eq_left (by omega), List.getElem?_append_left (by simp [hl]; omega),
      List.getElem?_take_of_lt h, ← List.getElem!_eq_getElem?_getD, leQuad32ToBytes_getElem! _ hi]
    exact BitVec.and_allOnes
  · rw [ite_eq_right (by omega), List.getElem?_append_right (by simp [hl]; omega)]
    simp [hl, length_bytes, show i - n < 16 - n by omega,
      Nat.min_eq_left (by omega : n ≤ 16)]

private theorem pad_last (c : BitVec 128) (n : Nat) (hn : n < 16) (hne : n ≠ 0) :
    padBlocks ((low.x86_64.aes_gcm.bytes c).take n) =
      [reverseBytesQuad32 (low.x86_64.ghash.loadPadded ((low.x86_64.aes_gcm.bytes c).take n))] := by
  have hl : ((low.x86_64.aes_gcm.bytes c).take n).length = n := by
    rw [List.length_take, length_bytes, Nat.min_eq_left (by omega)]
  rw [padBlocks, chunksOf_of_lt (by omega), chunksRest_of_lt (by omega),
    ite_eq_right (fun h => hne (by rw [← hl, h]; rfl))]
  rfl

private theorem shortCtr_spec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (b : List U8) (hb : b.length ≤ 64) :
    ∃ out ct, low.x86_64.aes_gcm.shortCtr ENC hk y0 b = ok (out, ct) ∧
      bvs out = gctrEncrypt (inc32 j0 1) (bvs b) alg kw ∧
      ct.map reverseBytesQuad32 = padBlocks (if ENC then out else b) := by
  obtain ⟨⟨f, rks, l⟩, hrk⟩ : ∃ r, hk.round_keys = r := ⟨_, rfl⟩
  have henc : ∀ c, low.x86_64.aes_gcm.encrypt c f rks l = ok (aesEncrypt alg kw c) := by
    intro c; have := encrypt_eq hk alg kw hkey c; rw [hrk] at this; exact this
  have hcn : low.x86_64.aes_gcm.Counter.new y0 = ok (swap (inc32 (inc32 j0 1) 0)) := by
    rw [inc32_zero]; exact counter_new j0 y0 hy
  have hout := by8_out (inc32 j0 1) alg kw b
  rw [chunksOf_of_lt (by omega : b.length < 128), chunksRest_of_lt (by omega : b.length < 128)] at hout
  have hr := chunksRest_length 16 b
  have ht : (chunksRest 16 b).length < 16 := by omega
  simp only [low.x86_64.aes_gcm.shortCtr, hrk, hcn, bind_ok, uncurry_apply_pair, ctr_blocks_eq henc]
  by_cases h : chunksRest 16 b = []
  · cases ENC <;>
      simp only [h, List.isEmpty_nil, ite_true, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false,
        List.append_nil] <;>
      refine ⟨_, _, rfl, ?_, ?_⟩
    · simpa only [blocksAll, List.flatMap_nil, gctrEncryptRecursive, List.nil_append, List.length_nil,
        Nat.mul_zero, Nat.add_zero, h, List.isEmpty_nil, ite_true, List.append_nil] using hout
    · simp only [padBlocks, h, ite_true, List.append_nil, List.map_map]; rfl
    · simpa only [blocksAll, List.flatMap_nil, gctrEncryptRecursive, List.nil_append, List.length_nil,
        Nat.mul_zero, Nat.add_zero, h, List.isEmpty_nil, ite_true, List.append_nil] using hout
    · exact (padBlocks_flatMap_bytes _).symm
  · have he : (chunksRest 16 b).isEmpty = false := by simpa using h
    cases ENC <;>
      simp only [he, Bool.false_eq_true, ite_false, ite_true, ctr_block_eq henc, bind_ok,
        uncurry_apply_pair, keep_eq _ _ ht] <;>
      refine ⟨_, _, rfl, ?_, ?_⟩
    · simpa only [blocksAll, List.flatMap_nil, gctrEncryptRecursive, List.nil_append, List.length_nil,
        Nat.mul_zero, Nat.add_zero, he, Bool.false_eq_true, ite_false] using hout
    · simp only [padBlocks, h, ite_false, List.map_append, List.map_map]; rfl
    · simpa only [blocksAll, List.flatMap_nil, gctrEncryptRecursive, List.nil_append, List.length_nil,
        Nat.mul_zero, Nat.add_zero, he, Bool.false_eq_true, ite_false] using hout
    · rw [List.map_append, padBlocks_append _ _ (by rw [length_flatMap_bytes]; omega),
        padBlocks_flatMap_bytes, pad_last _ _ ht (by simpa using h)]
      rfl

/-- The four counter lanes cover the message and the eight powers cover the
whole authenticated stream, including both paddings and the length block. -/
theorem short_spec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad msg : Slice U8) (hm : msg.length ≤ 64)
    (hs : (aad.length + 15) / 16 + (msg.length + 15) / 16 + 1 ≤ 8) :
    low.x86_64.aes_gcm.short ENC hk t y0 aad msg ⦃ r =>
      r.2.length = msg.length ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs msg.val) alg kw ∧
      bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
        (bvs (if ENC then r.2.val else msg.val)))) alg kw ⦄ := by
  obtain ⟨out, ct, hrun, hout, hct⟩ := shortCtr_spec ENC hk alg kw hkey j0 y0 hy msg.val hm
  have hl : out.length = msg.length := by
    have := congrArg List.length hout
    rw [List.length_map, length_gctrEncrypt, List.length_map] at this
    exact this
  have hc : (if ENC then out else msg.val).length = msg.length := by split <;> first | exact hl | rfl
  let lengths := (BitVec.ofNat 128 (8 * aad.length) <<< 64) ||| BitVec.ofNat 128 (8 * msg.length)
  let auth := low.x86_64.aes_gcm.packed aad.val ++ ct ++ [reverseBytesQuad32 lengths]
  have ha : auth.map reverseBytesQuad32 =
      padBlocks aad.val ++ padBlocks (if ENC then out else msg.val) ++ [lengths] := by
    simp only [auth, List.map_append, packed_eq, hct, List.map_singleton, reverseBytesQuad32_involutive]
  have hbound : (auth.flatMap low.x86_64.aes_gcm.bytes).length ≤ 128 := by
    rw [length_flatMap_bytes, ← List.length_map (f := reverseBytesQuad32), ha, List.length_append,
      List.length_append, length_padBlocks, length_padBlocks, hc, List.length_singleton]
    simp only [Slice.length] at hs ⊢
    omega
  obtain ⟨hash, hh, hp⟩ := add_tail_spec _ (small_toPoly _) t ht _ 0 hbound
  rw [padBlocks_flatMap_bytes, ha, List.map_append, List.map_singleton, ghashPoly_append,
    ghashPoly_cons, ghashPoly_nil, toPoly_zero] at hp
  have hhash := gcmHash_eq (aesEncrypt alg kw (mkfour 0 0 0 0)) aad.val (if ENC then out else msg.val) hash (by
    rw [hc, ← lengths_eq _ _ (by omega)]
    exact hp)
  obtain ⟨⟨f, rks, l⟩, hrk⟩ : ∃ r, hk.round_keys = r := ⟨_, rfl⟩
  have hmask := encrypt_eq hk alg kw hkey (loadBytes y0.val)
  rw [hrk] at hmask
  dsimp only [auth, lengths] at hh
  simp only [low.x86_64.aes_gcm.short, hrk, hmask, bind_ok, hrun, uncurry_apply_pair,
    hh, low.x86_64.aes_gcm.BYTESWAP, shuffle_byteswap, core.core_arch.x86.sse2._mm_xor_si128,
    dite_eq_left (show out.length ≤ Usize.max by rw [hl]; exact msg.property), WP.spec_ok]
  refine ⟨?_, ?_, ?_⟩
  · rw [Slice.length, Slice.from_val]; exact hl
  · rw [Slice.from_val]; exact hout
  rw [Slice.from_val, store_bytes, gctr_block, ← hy, hhash, BitVec.xor_comm]

/-! ## `tagged_from` -/

/-- A GHASH table `cipher` hands to `by8` with `t` at every length. -/
def By8Of (g : low.x86_64.ghash.GhashTable) (t : low.x86_64.ghash.Clmul) : Prop :=
  g = .Clmul ⟨t⟩ ∨ ∃ a, g = .Avx ⟨t⟩ a

theorem By8Of.clmulOf {g : low.x86_64.ghash.GhashTable} {t : low.x86_64.ghash.Clmul} (h : By8Of g t) :
    ClmulOf g t := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem cipher_by8 (ENC : Bool) (hk : low.x86_64.aes.HwKey) (g : low.x86_64.ghash.Ghash)
    (t : low.x86_64.ghash.Clmul) (hg : By8Of g.table t) (y0 : Std.Array U8 16#usize) (aad inout : Slice U8) :
    low.x86_64.aes_gcm.cipher ENC (.Hw hk) g y0 aad inout = low.x86_64.aes_gcm.by8 ENC hk t g y0 aad inout := by
  obtain ⟨tb, cur⟩ := g
  simp only at hg
  rcases hg with rfl | ⟨a, rfl⟩ <;>
    simp only [low.x86_64.aes_gcm.cipher, low.x86_64.ghash.ClmulTable.clmul, bind_ok]

/-- A cipher branch encrypts or decrypts from the counter after J0, hashing
the AAD and ciphertext into the supplied GHASH state. -/
abbrev CipherSpec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (ghash : low.x86_64.ghash.Ghash) (j0 : Quad32) (y0 : Std.Array U8 16#usize) (aad inout : Slice U8) : Prop :=
  ∃ g out, low.x86_64.aes_gcm.cipher ENC (.Hw hk) ghash y0 aad inout = ok (g, out) ∧
    g.table = ghash.table ∧ bvs out.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
    toPoly g.current = ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (toPoly ghash.current)
      ((padBlocks aad.val ++ padBlocks (if ENC then out.val else inout.val)).map toPoly)

/-- The contract required from the Rust wrapper around a VAES update. The
wrapper receives the GHASH state after AAD and consumes only the message. -/
def VaesCipherSpec (ENC : Bool) (kernel : low.x86_64.aes_gcm_vaes.VaesKernel)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (table : low.x86_64.ghash.GhashTable)
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (inout : Slice U8) : Prop :=
  ∀ c : BitVec 128, ∃ current out,
    low.x86_64.aes_gcm_vaes.VaesKernel.cipher ENC kernel hk y0 ⟨table, c⟩ inout = ok (⟨table, current⟩, out) ∧
    bvs out.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
    toPoly current = ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (toPoly c)
      ((padBlocks (if ENC then out.val else inout.val)).map toPoly)

/-- Hash AAD before invoking the update and join the two parts of GHASH. -/
theorem cipher_spec_of_vaes (ENC : Bool) (kernel : low.x86_64.aes_gcm_vaes.VaesKernel)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (ghash : low.x86_64.ghash.Ghash)
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (aad inout : Slice U8)
    (hg : GhashOf (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) ghash.table)
    (hvaes : VaesCipherSpec ENC kernel hk alg kw ghash.table j0 y0 inout)
    (hroute : low.x86_64.aes_gcm.cipher ENC (.Hw hk) ghash y0 aad inout = do
      let g ← ghash.add aad
      low.x86_64.aes_gcm_vaes.VaesKernel.cipher ENC kernel hk y0 g inout) :
    CipherSpec ENC hk alg kw ghash j0 y0 aad inout := by
  obtain ⟨table, cur⟩ := ghash
  obtain ⟨pre, haad, hpre⟩ := hg cur aad.val
  obtain ⟨current, out, hrun, hout, hhash⟩ := hvaes pre
  refine ⟨⟨table, current⟩, out, ?_, rfl, hout, ?_⟩
  · rw [hroute, low.x86_64.ghash.Ghash.add, haad, bind_ok, hrun]
  · rw [hhash, hpre, List.map_append, ghashPoly_append]

/-- Compose any correct cipher branch with the length block and the final
GCTR block that masks the tag. -/
theorem tagged_from_of_cipher (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t) (table : low.x86_64.ghash.GhashTable)
    (hg : ClmulOf table t ∨ ∃ a, table = .Avx512 a ∧ a.vaes.lowPowers = t) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad inout : Slice U8) (hin : inout.length < 2 ^ 61)
    (hroute : CipherSpec ENC hk alg kw ⟨table, 0⟩ j0 y0 aad inout) :
    low.x86_64.aes_gcm.tagged_from ENC (.Hw hk) table y0 aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
      bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
        (bvs (if ENC then r.2.val else inout.val)))) alg kw ⦄ := by
  set hLE := aesEncrypt alg kw (mkfour 0 0 0 0)
  obtain ⟨g, out, h8, hgt, hout, hgh⟩ := hroute
  have hlen : out.length = inout.length := by
    have := congrArg List.length hout
    rw [List.length_map, length_gctrEncrypt, List.length_map] at this
    exact this
  have hc : (if ENC then out.val else inout.val).length = out.length := by
    cases ENC
    · exact hlen.symm
    · rfl
  have htable := clmul_eq hg
  unfold low.x86_64.aes_gcm.tagged_from
  simp only [htable, bind_ok, core.num.Usize.div_ceil, show ¬ (16#usize : Usize).val = 0 by decide,
    _root_.dite_false]
  split
  rename_i hm
  step as ⟨total, htotal⟩
  split
  · simp only [Slice.len_val] at htotal
    apply short_spec ENC hk alg kw hkey t ht j0 y0 hy aad inout <;> scalar_tac
  all_goals
    simp only [low.x86_64.ghash.Ghash.new, low.x86_64.ghash.zero, core.core_arch.x86.sse2._mm_setzero_si128,
      bind_ok, h8, uncurry_apply_pair]
    apply WP.spec_bind (add_lengths_spec g (polyLE hLE) (small_toPoly _)
      (by rw [hgt]; exact .inl ⟨t, htable, ht⟩) _ _
      (by rw [Slice.len_val, hlen]; exact hin))
    rintro g' ⟨-, hg'⟩
    simp only [hw_encrypt_block hk alg kw hkey, bind_ok, low.x86_64.ghash.Ghash.tag, byte_reverse_eq,
      core.core_arch.x86.sse2._mm_xor_si128, load_store, WP.spec_ok]
    refine ⟨hlen, hout, ?_⟩
    rw [store_bytes, gctr_block, ← hy, gcmHash_eq hLE aad.val _ g'.current ?_]
    rw [hg', hgh, toPoly_zero, Slice.len_val, Slice.len_val, hc]

private theorem cipher_spec_of_by8 (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t) (table : low.x86_64.ghash.GhashTable)
    (hg : ClmulOf table t) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad inout : Slice U8)
    (hroute : low.x86_64.aes_gcm.cipher ENC (.Hw hk) ⟨table, 0⟩ y0 aad inout =
      low.x86_64.aes_gcm.by8 ENC hk t ⟨table, 0⟩ y0 aad inout) :
    CipherSpec ENC hk alg kw ⟨table, 0⟩ j0 y0 aad inout := by
  unfold CipherSpec
  rw [hroute]
  exact by8_spec ENC hk alg kw hkey _ (small_toPoly _) t ht ⟨table, 0⟩ hg j0 y0 hy aad inout

/-- `tagged_from` with the counter block `j0`, on a table `by8` takes: GCTR
from the block after `j0`, and the tag GCTR from `j0` on `gcm_hash` of the AAD
and ciphertext. -/
theorem tagged_from_spec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t) (table : low.x86_64.ghash.GhashTable)
    (hg : By8Of table t) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad inout : Slice U8) (hin : inout.length < 2 ^ 61) :
    low.x86_64.aes_gcm.tagged_from ENC (.Hw hk) table y0 aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
      bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
        (bvs (if ENC then r.2.val else inout.val)))) alg kw ⦄ :=
  tagged_from_of_cipher ENC hk alg kw hkey t ht table (.inl hg.clmulOf) j0 y0 hy aad inout hin
    (cipher_spec_of_by8 ENC hk alg kw hkey t ht table hg.clmulOf j0 y0 hy aad inout
      (cipher_by8 ENC hk ⟨table, 0⟩ t hg y0 aad inout))

private theorem vaes_avx2_min :
    low.x86_64.aes_gcm.VAES_AVX2_MINIMUM_CIPHER_LEN = ok 256#usize := by
  have h : low.x86_64.aes_gcm.VAES_AVX2_MINIMUM_CIPHER_LEN ⦃ i => i.val = 256 ⦄ := by
    unfold low.x86_64.aes_gcm.VAES_AVX2_MINIMUM_CIPHER_LEN
    step*
  revert h
  generalize low.x86_64.aes_gcm.VAES_AVX2_MINIMUM_CIPHER_LEN = r
  intro h
  cases r <;> simp_all
  exact UScalar.eq_of_val_eq (by assumption)

/-- The AVX2 dispatcher uses its update wrapper from 256 bytes and by-8
below. Only the long branch needs the wrapper contract. -/
theorem cipher_avx2_dispatch (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (vaes : low.x86_64.aes_gcm_vaes.VaesKernel) (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (hl : vaes.lowPowers = t)
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0)
    (aad inout : Slice U8)
    (hvaes : 256#usize ≤ inout.len → VaesCipherSpec ENC vaes hk alg kw (.VaesAvx2 vaes vale) j0 y0 inout) :
    CipherSpec ENC hk alg kw ⟨.VaesAvx2 vaes vale, 0⟩ j0 y0 aad inout := by
  have hc : ClmulOf (.VaesAvx2 vaes vale) t := .inr (.inr ⟨vaes, vale, rfl, hl⟩)
  by_cases h : 256#usize ≤ inout.len
  · apply cipher_spec_of_vaes ENC vaes hk alg kw _ j0 y0 aad inout (hc.ghashOf (small_toPoly _) ht) (hvaes h)
    simp only [low.x86_64.aes_gcm.cipher, vaes_avx2_min, bind_ok, ite_eq_left h]
  · apply cipher_spec_of_by8 ENC hk alg kw hkey t ht _ hc j0 y0 hy aad inout
    simp only [low.x86_64.aes_gcm.cipher, vaes_avx2_min, bind_ok, ite_eq_right h,
      low.x86_64.aes_gcm_vaes.VaesKernel.low_powers, hl]

/-- The AVX2 tier's short-message path through `tagged_from` is Vale's GCTR
and GHASH, using the PCLMULQDQ table derived from the VAES key table. -/
theorem tagged_from_avx2_short_spec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (vaes : low.x86_64.aes_gcm_vaes.VaesKernel) (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (hl : vaes.lowPowers = t)
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0)
    (aad inout : Slice U8) (hshort : inout.len < 256#usize) :
    low.x86_64.aes_gcm.tagged_from ENC (.Hw hk) (.VaesAvx2 vaes vale) y0 aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
      bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
        (bvs (if ENC then r.2.val else inout.val)))) alg kw ⦄ := by
  have hin : inout.length < 2 ^ 61 := by
    have h : inout.len.val < 256 := hshort
    rw [Slice.len_val] at h
    omega
  have hc : ClmulOf (.VaesAvx2 vaes vale) t := .inr (.inr ⟨vaes, vale, rfl, hl⟩)
  apply tagged_from_of_cipher ENC hk alg kw hkey t ht _ (.inl hc) j0 y0 hy aad inout hin
  exact cipher_avx2_dispatch ENC hk alg kw hkey t ht vaes vale hl j0 y0 hy aad inout
    (fun h => (not_le_of_gt hshort h).elim)

/-! ## `tagged`, `seal`, and `open` -/

/-- The output of the selected GCTR and GHASH implementation at the nonce's counter. -/
abbrev TaggedFromSpec (enc : Bool) (key : low.x86_64.aes.AesKey) (alg : Algorithm) (kw : List (BitVec 32))
    (table : low.x86_64.ghash.GhashTable) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) : Prop :=
  let h := aesEncrypt alg kw (mkfour 0 0 0 0)
  let j0 := computeIvBE h (bvs nonce.val)
  ∀ y0 : Std.Array U8 16#usize, loadBytes y0.val = reverseBytesQuad32 j0 →
    low.x86_64.aes_gcm.tagged_from enc key table y0 aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
      bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash h (bvs aad.val)
        (bvs (if enc then r.2.val else inout.val)))) alg kw ⦄

/-- Compose a cipher and GHASH dispatch branch with nonce setup for sealing. -/
theorem tagged_seal_of (key : low.x86_64.aes.AesKey) (alg : Algorithm) (kw : List (BitVec 32))
    (table : low.x86_64.ghash.GhashTable) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hfrom : TaggedFromSpec true key alg kw table nonce aad inout) :
    low.x86_64.aes_gcm.tagged true key table nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  obtain ⟨y0, hcb, hy⟩ := counter_block_eq (aesEncrypt alg kw (mkfour 0 0 0 0)) nonce
  unfold low.x86_64.aes_gcm.tagged
  rw [hcb, bind_ok]
  apply WP.spec_mono (hfrom y0 hy)
  rintro r ⟨hl, ho, htag⟩
  refine ⟨hl, ?_⟩
  simp only [ite_true] at htag
  simp only [gcmEncrypt, seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]
  rw [← ho, ← htag]

/-- `tagged` sealing with a 96-bit nonce is Vale's `gcm_encrypt_LE`. -/
theorem tagged_seal_spec (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t) (table : low.x86_64.ghash.GhashTable)
    (hg : By8Of table t) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (hin : inout.length < 2 ^ 61) :
    low.x86_64.aes_gcm.tagged true (.Hw hk) table nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ :=
  tagged_seal_of (.Hw hk) alg kw table nonce aad inout fun y0 hy =>
    tagged_from_spec true hk alg kw hkey t ht table hg _ y0 hy aad inout hin

/-- Compose a cipher and GHASH dispatch branch with nonce setup for opening. -/
theorem tagged_open_of (key : low.x86_64.aes.AesKey) (alg : Algorithm) (kw : List (BitVec 32))
    (table : low.x86_64.ghash.GhashTable) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (hfrom : TaggedFromSpec false key alg kw table nonce aad inout) :
    low.x86_64.aes_gcm.tagged false key table nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ ∀ tag : List (BitVec 8),
        gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) tag =
          (bvs r.2.val, bvs r.1.val == tag) ⦄ := by
  obtain ⟨y0, hcb, hy⟩ := counter_block_eq (aesEncrypt alg kw (mkfour 0 0 0 0)) nonce
  unfold low.x86_64.aes_gcm.tagged
  rw [hcb, bind_ok]
  apply WP.spec_mono (hfrom y0 hy)
  rintro r ⟨hl, ho, htag⟩
  refine ⟨hl, fun tag => ?_⟩
  simp only [Bool.false_eq_true, ite_false] at htag
  simp only [gcmDecrypt, seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]
  rw [← ho, ← htag]

/-- `tagged` opening with a 96-bit nonce is Vale's `gcm_decrypt_LE`, its
tag the one the check compares. -/
theorem tagged_open_spec (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t) (table : low.x86_64.ghash.GhashTable)
    (hg : By8Of table t) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (hin : inout.length < 2 ^ 61) :
    low.x86_64.aes_gcm.tagged false (.Hw hk) table nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ ∀ tag : List (BitVec 8),
        gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) tag =
          (bvs r.2.val, bvs r.1.val == tag) ⦄ :=
  tagged_open_of (.Hw hk) alg kw table nonce aad inout fun y0 hy =>
    tagged_from_spec false hk alg kw hkey t ht table hg _ y0 hy aad inout hin

theorem vale_clmul (enc : Bool) (hk : low.x86_64.aes.HwKey) (t : low.x86_64.ghash.Clmul) (aad inout : Slice U8) :
    low.x86_64.aes_gcm.vale enc (.Hw hk) (.Clmul ⟨t⟩) aad inout ⦃ o => o = none ⦄ := by
  unfold low.x86_64.aes_gcm.vale
  cases hk <;> cases enc <;> step*

/-- On the AVX2 tier, only short AES-128 and AES-256 opens with AAD under
2^32 bytes run Vale's routine. -/
theorem vale_avx2_select (enc : Bool) (hk : low.x86_64.aes.HwKey)
    (vaes : low.x86_64.aes_gcm_vaes.VaesKernel) (kernel : low.x86_64.aes_gcm_avx.AvxKernel)
    (aad inout : Slice U8) :
    low.x86_64.aes_gcm.vale enc (.Hw hk) (.VaesAvx2 vaes kernel) aad inout ⦃ o =>
      o = match hk with
        | .Aes192 _ => none
        | _ => if enc = false ∧ aad.length < 2 ^ 32 ∧ inout.length < 256
               then some (hk, kernel)
               else none ⦄ := by
  have hal := Slice.len_val aad
  have hil := Slice.len_val inout
  unfold low.x86_64.aes_gcm.vale
  cases hk <;> cases enc <;> step*
  all_goals
    simp only [low.x86_64.aes_gcm.VAES_AVX2_VALE_OPEN_BELOW,
      low.x86_64.aes_gcm.VAES_AVX2_VALE_SEAL_BELOW] at *
    first
    | rw [ite_eq_left] <;> scalar_tac
    | rw [ite_eq_right] <;> scalar_tac
    | have ha : aad.length < 2 ^ 32 := by
        by_contra h
        rw [r_post1 (by rw [U32.max_eq]; omega)] at b_post
        simp_all
      rw [ite_eq_left (by scalar_tac)]

/-- A short AVX2 open selected for Vale authenticates and decrypts using the
same prepared-key contract as an open on Vale's tier. -/
theorem aes_gcm_decrypt_avx2_vale (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (kw : List (BitVec 32)) (hk : low.x86_64.aes.HwKey)
    (vaes : low.x86_64.aes_gcm_vaes.VaesKernel) (kernel : low.x86_64.aes_gcm_avx.AvxKernel)
    (hkey : KernelKeys alg hk kw kernel) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize) (haad : aad.length < 2 ^ 32) (hin : inout.length < 256) :
    mid.aes_gcm.AesGcm.decrypt ⟨.Hw hk, .VaesAvx2 vaes kernel⟩ nonce aad inout tag ⦃ r =>
      let out := gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
        (bvs tag.val)
      if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
      else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  apply aes_gcm_decrypt_vale_selected he alg kw _ nonce aad inout tag haad (by omega)
  apply WP.spec_mono (vale_avx2_select false hk vaes kernel aad inout)
  intro o ho
  cases hk with
  | Aes192 k => exact hkey.2.1.elim
  | Aes128 k | Aes256 k => exact ⟨_, kernel, ho.trans (ite_eq_left ⟨rfl, haad, hin⟩), hkey⟩

/-- `seal` and `open` run pyca/verified-garbage's AES-GCM only on the AVX-512
tier, so never on a by8 table. -/
theorem vg_by8 (key : low.x86_64.aes.AesKey) (g : low.x86_64.ghash.GhashTable)
    (t : low.x86_64.ghash.Clmul) (hg : By8Of g t) (len : Usize) :
    low.x86_64.aes_gcm.vg key g len ⦃ o => o = none ⦄ := by
  unfold low.x86_64.aes_gcm.vg
  rcases hg with rfl | ⟨a, rfl⟩ <;> cases key <;> step*

theorem bvs_beq (a b : List U8) : (bvs a == bvs b) = decide (a = b) := by
  have hinj : Function.Injective (fun x : U8 => x.bv) := by
    intro x y h; cases x; cases y; simp_all
  by_cases h : a = b
  · subst h; simp
  · have : bvs a ≠ bvs b := fun e => h (List.map_injective_iff.2 hinj e)
    simp [h, this]

/-! ## `AesGcm` on the by8 tier -/

/-- rind runs its own SSE AES-GCM on this CPU: its entry guards pass, and
its CPU-feature checks find AES-NI and PCLMULQDQ but no tier with AVX. None
reads an input. -/
def RunsClmulAesGcm : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ hw, low.x86_64.cpu.HaveAesHardware.check = ok (some hw)) ∧
  (∃ s, low.x86_64.cpu.HaveSsse3.check = ok s) ∧
  low.x86_64.cpu.HaveAvx512ForAesGcm.check = ok none ∧
  low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = ok none ∧
  low.x86_64.cpu.HaveAvxMovbeForAesGcm.check = ok none ∧
  low.entry.Entry.assert_held = ok ()

theorem RunsClmulAesGcm.aesNi (h : RunsClmulAesGcm) : RunsAesHw :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- An AES-GCM key on rind's SSE tier, for the AES key `kw` and `alg`: FIPS
197's round keys, and the GHASH key's powers. -/
def ReadyClmul (alg : Algorithm) (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) : Prop :=
  ∃ hk t, g.key = .Hw hk ∧ HwKeyIs alg kw hk ∧ g.gh = .Clmul ⟨t⟩ ∧
    TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t

/-- `AesGcm::new` on the SSE tier sets up FIPS 197's round keys and the
GHASH key's powers. -/
theorem aes_gcm_new_clmul_spec (h : RunsClmulAesGcm) (alg : Algorithm) (key : Slice U8)
    (hk : KeyLen alg key.length) :
    mid.aes_gcm.AesGcm.new key ⦃ g => ReadyClmul alg (seqNat8ToSeqNat32LE (bvs key.val)) g ⦄ := by
  have hni := h.aesNi
  obtain ⟨⟨e, he⟩, ⟨hw, hhw⟩, -, h512, hvaes, hmovbe, -⟩ := h
  set kw := seqNat8ToSeqNat32LE (bvs key.val)
  have hkey := expand_hw_key_spec hni alg key hk
  unfold mid.aes_gcm.AesGcm.new
  rw [he, bind_ok]
  apply WP.spec_bind hkey
  rintro _ ⟨hwk, rfl, hwk_is⟩
  obtain ⟨t, ht, htf⟩ := clmul_new_spec (core.num.U128.from_be_bytes
    (storeBytes (aesEncrypt alg kw (mkfour 0 0 0 0)))) hw
  simp only [encrypt_zero hwk alg kw hwk_is, bind_ok, lift, low.x86_64.ghash.GhashTable.new, hhw, h512,
    hvaes, hmovbe, ht, WP.spec_ok]
  refine ⟨hwk, t.powers, rfl, hwk_is, rfl, ?_⟩
  rw [from_be_bytes_store] at htf
  exact htf

/-- For the tagged seal branch, compose dispatch with the public length checks. -/
theorem aes_gcm_encrypt_tagged (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (alg : Algorithm) (kw : List (BitVec 32)) (key : low.x86_64.aes.AesKey) (gh : low.x86_64.ghash.GhashTable)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hv : low.x86_64.aes_gcm.vale true key gh aad inout ⦃ o => o = none ⦄)
    (hvg : low.x86_64.aes_gcm.vg key gh inout.len ⦃ o => o = none ⦄)
    (hfrom : aad.length < 2 ^ 61 → inout.length < 2 ^ 61 → TaggedFromSpec true key alg kw gh nonce aad inout) :
    mid.aes_gcm.AesGcm.encrypt ⟨key, gh⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes_gcm.AesGcm.encrypt low.x86_64.aes_gcm.seal
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hl : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hl, ite_true, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  · simp only [hl, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc]
    apply WP.spec_bind hv
    rintro _ rfl
    simp only [Std.bind_assoc]
    apply WP.spec_bind hvg
    rintro _ rfl
    apply WP.spec_bind (tagged_seal_of key alg kw gh nonce aad inout (hfrom (by omega) (by omega)))
    rintro ⟨tg, out⟩ ⟨hl', h⟩
    simp only [low.ct.public_slice, Array.to_slice_mut, uncurry_apply_pair,
      Array.from_slice_self, bind_ok, lift]
    step*

/-- `AesGcm::encrypt` on a by8 table where `seal` declines Vale's routine:
AAD of 2^61 bytes or more, or a message past 2^36 - 32 bytes, is refused, the
buffer and tag left as they were; otherwise the ciphertext in place and the
tag are AES-GCM's. -/
theorem aes_gcm_encrypt_by8 (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) (hk : low.x86_64.aes.HwKey) (t : low.x86_64.ghash.Clmul)
    (hkey : g.key = .Hw hk) (hhk : HwKeyIs alg kw hk) (hgt : By8Of g.gh t)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hv : low.x86_64.aes_gcm.vale true g.key g.gh aad inout ⦃ o => o = none ⦄) :
    mid.aes_gcm.AesGcm.encrypt g nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  obtain ⟨key, gh⟩ := g
  simp only at hkey hgt hv
  subst hkey
  apply aes_gcm_encrypt_tagged he alg kw (.Hw hk) gh nonce aad inout tag hv (vg_by8 _ _ _ hgt _)
  exact fun _ hin y0 hy => tagged_from_spec true hk alg kw hhk t ht gh hgt _ y0 hy aad inout hin

/-- For the tagged open branch, check the tag and clear the buffer on failure. -/
theorem aes_gcm_decrypt_tagged (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (alg : Algorithm) (kw : List (BitVec 32)) (key : low.x86_64.aes.AesKey) (gh : low.x86_64.ghash.GhashTable)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hv : low.x86_64.aes_gcm.vale false key gh aad inout ⦃ o => o = none ⦄)
    (hvg : low.x86_64.aes_gcm.vg key gh inout.len ⦃ o => o = none ⦄)
    (hfrom : aad.length < 2 ^ 61 → inout.length < 2 ^ 61 → TaggedFromSpec false key alg kw gh nonce aad inout) :
    mid.aes_gcm.AesGcm.decrypt ⟨key, gh⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes_gcm.AesGcm.decrypt low.x86_64.aes_gcm.open
  rw [he, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val, Slice.len_val]
  by_cases hl : 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length
  · simp only [hl, ite_true, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact (WP.spec_ok _).2 (by simp_all)
  simp only [hl, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc]
  apply WP.spec_bind hv
  rintro _ rfl
  simp only [Std.bind_assoc]
  apply WP.spec_bind hvg
  rintro _ rfl
  simp only [Std.bind_assoc]
  step with tagged_open_of key alg kw gh nonce aad inout (hfrom (by omega) (by omega)) as ⟨res, hl, h⟩
  obtain ⟨tg, out⟩ := res
  simp only at hl h
  rw [h (bvs tag.val)]
  dsimp only
  simp only [lift, bind_ok]
  step with ct_equal_spec hheld as ⟨b, hb⟩
  have hb' : (bvs tg.val == bvs tag.val) = b := by
    rw [hb, bvs_beq]; simp [Std.Array.to_slice, Slice.from_val]
  rw [hb']
  simp only [low.ct.into_public, bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    step*
  · simp only [ite_true]
    step*

/-- `AesGcm::decrypt` on a by8 table where `open` declines Vale's routine:
refused as `encrypt` is, the buffer left as it was; otherwise it succeeds
exactly when the tag is AES-GCM's, leaving the plaintext in place, and
otherwise fails, leaving zeros. -/
theorem aes_gcm_decrypt_by8 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) (hk : low.x86_64.aes.HwKey) (t : low.x86_64.ghash.Clmul)
    (hkey : g.key = .Hw hk) (hhk : HwKeyIs alg kw hk) (hgt : By8Of g.gh t)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hv : low.x86_64.aes_gcm.vale false g.key g.gh aad inout ⦃ o => o = none ⦄) :
    mid.aes_gcm.AesGcm.decrypt g nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨key, gh⟩ := g
  simp only at hkey hgt hv
  subst hkey
  apply aes_gcm_decrypt_tagged he hheld alg kw (.Hw hk) gh nonce aad inout tag hv (vg_by8 _ _ _ hgt _)
  exact fun _ hin y0 hy => tagged_from_spec false hk alg kw hhk t ht gh hgt _ y0 hy aad inout hin

/-- AVX2 sealing from by-8 and the long-message wrapper contract. -/
theorem aes_gcm_encrypt_avx2 (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (kw : List (BitVec 32)) (hk : low.x86_64.aes.HwKey) (t : low.x86_64.ghash.Clmul)
    (vaes : low.x86_64.aes_gcm_vaes.VaesKernel) (kernel : low.x86_64.aes_gcm_avx.AvxKernel)
    (hl : vaes.lowPowers = t) (hkey : HwKeyIs alg kw hk) (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hvaes : ∀ (j0 : Quad32) (y0 : Std.Array U8 16#usize),
      loadBytes y0.val = reverseBytesQuad32 j0 → 256#usize ≤ inout.len →
      VaesCipherSpec true vaes hk alg kw (.VaesAvx2 vaes kernel) j0 y0 inout) :
    mid.aes_gcm.AesGcm.encrypt ⟨.Hw hk, .VaesAvx2 vaes kernel⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  apply aes_gcm_encrypt_tagged he alg kw (.Hw hk) _ nonce aad inout tag
  · apply WP.spec_mono (vale_avx2_select true hk vaes kernel aad inout)
    cases hk <;> simp
  · exact (WP.spec_ok _).2 rfl
  · intro _ hmsg y0 hy
    apply tagged_from_of_cipher true hk alg kw hkey t ht _ (.inl (.inr (.inr ⟨vaes, kernel, rfl, hl⟩)))
      _ y0 hy aad inout hmsg
    exact cipher_avx2_dispatch true hk alg kw hkey t ht vaes kernel hl _ y0 hy aad inout (hvaes _ y0 hy)

/-- AVX2 opening through Vale, by-8, and the long-message wrapper contract. -/
theorem aes_gcm_decrypt_avx2 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (kw : List (BitVec 32)) (hk : low.x86_64.aes.HwKey) (t : low.x86_64.ghash.Clmul)
    (vaes : low.x86_64.aes_gcm_vaes.VaesKernel) (kernel : low.x86_64.aes_gcm_avx.AvxKernel)
    (hl : vaes.lowPowers = t) (hkey : HwKeyIs alg kw hk) (hvale : alg ≠ .AES_192 → KernelKeys alg hk kw kernel)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hvaes : ∀ (j0 : Quad32) (y0 : Std.Array U8 16#usize),
      loadBytes y0.val = reverseBytesQuad32 j0 → 256#usize ≤ inout.len →
      VaesCipherSpec false vaes hk alg kw (.VaesAvx2 vaes kernel) j0 y0 inout) :
    mid.aes_gcm.AesGcm.decrypt ⟨.Hw hk, .VaesAvx2 vaes kernel⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  by_cases hv : aad.length < 2 ^ 32 ∧ alg ≠ .AES_192 ∧ inout.length < 256
  · apply WP.spec_mono (aes_gcm_decrypt_avx2_vale he alg kw hk vaes kernel
      (hvale hv.2.1) nonce aad inout tag hv.1 hv.2.2)
    intro r hr
    rw [ite_eq_right (by omega)]
    exact hr
  · apply aes_gcm_decrypt_tagged he hheld alg kw (.Hw hk) _ nonce aad inout tag
    · apply WP.spec_mono (vale_avx2_select false hk vaes kernel aad inout)
      intro o ho
      cases hk with
      | Aes192 k => exact ho
      | Aes128 k | Aes256 k =>
        exact ho.trans (ite_eq_right (fun ⟨_, ha, hi⟩ => hv ⟨ha, by rw [hkey.1]; decide, hi⟩))
    · exact (WP.spec_ok _).2 rfl
    · intro _ hmsg y0 hy
      apply tagged_from_of_cipher false hk alg kw hkey t ht _ (.inl (.inr (.inr ⟨vaes, kernel, rfl, hl⟩)))
        _ y0 hy aad inout hmsg
      exact cipher_avx2_dispatch false hk alg kw hkey t ht vaes kernel hl _ y0 hy aad inout (hvaes _ y0 hy)

/-- On Vale's tier, `seal` and `open` decline its routines for AAD or
messages of 2^32 bytes or more, and `seal` for messages under 129 bytes. -/
theorem vale_avx_none (enc : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (hk : low.x86_64.aes.HwKey)
    (hhk : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul) (kernel : low.x86_64.aes_gcm_avx.AvxKernel)
    (aad inout : Slice U8)
    (hshort : ¬ (aad.length < 2 ^ 32 ∧ inout.length < 2 ^ 32 ∧ (enc = true → 129 ≤ inout.length))) :
    low.x86_64.aes_gcm.vale enc (.Hw hk) (.Avx ⟨t⟩ kernel) aad inout ⦃ o => o = none ⦄ := by
  have hal := Slice.len_val aad
  have hil := Slice.len_val inout
  unfold low.x86_64.aes_gcm.vale
  cases hk with
  | Aes192 k => cases enc <;> step*
  | Aes128 k | Aes256 k =>
    cases enc <;> step*
    all_goals
      exfalso; apply hshort
      refine ⟨?_, ?_, ?_⟩
      · by_contra hc
        rw [r_post1 (by rw [U32.max_eq]; omega)] at b_post
        simp_all
      · by_contra hc
        rw [r1_post1 (by rw [U32.max_eq]; omega)] at b1_post
        simp_all
      · intro _
        simp only [low.x86_64.aes_gcm.AVX_VALE_SEAL_FROM, ge_iff_le] at *
        scalar_tac

end rind.x86_64
