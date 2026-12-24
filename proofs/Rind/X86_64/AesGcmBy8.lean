module
public import Rind.X86_64.GhashDispatch
public import Rind.X86_64.AesGcm
public import Rind.GcmSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# rind's SSE AES-GCM, `by8`

`Rind.X86_64.AesGcmModel`'s `by8` is Vale's `gctr_encrypt_LE` and
`ghash_LE`, without their bound of 2^32 bytes: its counter is the block's
64-bit halves swapped, which `PADDD` steps as `inc32` does, its rounds are
FIPS 197's, and its GHASH is the table's, `Rind.X86_64.GhashDispatch`'s.
-/

local notation "P" => Polynomial (ZMod 2)

set_option maxRecDepth 20000

namespace rind.x86_64
open rind.x86_64.aes

/-! ## Bits of the vector operations -/

/-- `PSHUFB` by `BYTESWAP_EPI64` reverses each 64-bit half's bytes. -/
theorem shuffle_byteswap_epi64 (v : BitVec 128) :
    core.core_arch.x86.ssse3._mm_shuffle_epi8 v 0x08090a0b_0c0d0e0f_00010203_04050607#128 =
      ok (reverseBytesQuad32 (swap v)) := by
  simp only [core.core_arch.x86.ssse3._mm_shuffle_epi8]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofBytes _ hk, getLsbD_reverseBytesQuad32 _ hk, getLsbD_swap]
  simp only [getLsbD_byte _ _ (Nat.mod_lt _ (by omega : 8 > 0)), getLsbD_ite]
  interval_cases k <;> simp +decide [byte]

/-! ## The counter -/

/-- `PADDD` of `COUNTER_1` steps the swapped counter as `inc32`. -/
theorem add_counter (q : Quad32) :
    core.core_arch.x86.sse2._mm_add_epi32 (swap q) 0x1_00000000_00000000#128 = ok (swap (inc32 q 1)) := by
  simp only [core.core_arch.x86.sse2._mm_add_epi32]
  refine congrArg ok ?_
  conv_rhs => rw [← ofLanes32_lane32 (swap (inc32 q 1))]
  apply ofLanes32_ext
  intro i hi
  have c0 : lane32 0x1_00000000_00000000#128 0 = 0#32 := by decide
  have c1 : lane32 0x1_00000000_00000000#128 1 = 0#32 := by decide
  have c2 : lane32 0x1_00000000_00000000#128 2 = 1#32 := by decide
  have c3 : lane32 0x1_00000000_00000000#128 3 = 0#32 := by decide
  rw [lane32_swap _ hi, lane32_swap _ hi]
  interval_cases i
  · rw [c0, BitVec.add_zero]; exact (lane32_inc32 q 1 (by omega) (by omega)).symm
  · rw [c1, BitVec.add_zero]; exact (lane32_inc32 q 1 (by omega) (by omega)).symm
  · rw [c2, show (2 + 2) % 4 = 0 by rfl, lane32_inc32_zero]
  · rw [c3, BitVec.add_zero]; exact (lane32_inc32 q 1 (by omega) (by omega)).symm

theorem rev_swap_rev (q : Quad32) : reverseBytesQuad32 (swap (reverseBytesQuad32 q)) = swap q := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_reverseBytesQuad32 _ hk, getLsbD_swap, getLsbD_swap, getLsbD_reverseBytesQuad32 _ (by omega)]
  simp only [hk, decide_true, Bool.true_and, show 8 * (15 - k / 8) + k % 8 < 128 by omega]
  congr 1; omega

/-- The counter `by8` keeps for the block `q`: its 64-bit halves swapped. -/
theorem counter_new (j0 : Quad32) (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0) :
    low.x86_64.aes_gcm.Counter.new y0 = ok (swap (inc32 j0 1)) := by
  simp only [low.x86_64.aes_gcm.Counter.new, low.x86_64.aes_gcm.BYTESWAP_EPI64, low.x86_64.aes_gcm.COUNTER_1,
    bind_ok, hy, shuffle_byteswap_epi64, rev_swap_rev, add_counter]

theorem counter_next (q : Quad32) :
    low.x86_64.aes_gcm.Counter.next (swap q) = ok (reverseBytesQuad32 q, swap (inc32 q 1)) := by
  simp only [low.x86_64.aes_gcm.Counter.next, low.x86_64.aes_gcm.BYTESWAP_EPI64, low.x86_64.aes_gcm.COUNTER_1,
    bind_ok, shuffle_byteswap_epi64, swap_swap, add_counter]

/-! ## The rounds -/

/-- `HwKey::round_keys`' first key, middle keys, and last key encrypt as Vale's AES. -/
theorem encrypt_eq (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (h : HwKeyIs alg kw hk) (c : BitVec 128) :
    low.x86_64.aes_gcm.encrypt c hk.splitKeys.1 hk.splitKeys.2.1 hk.splitKeys.2.2 = ok (aesEncrypt alg kw c) := by
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hrk⟩ := h
    have hl := k.round_keys.property
    rw [aesEncrypt, ← hrk]
    simp only [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds]
    generalize k.round_keys.val = l at hl ⊢
    match l, hl with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10], _ =>
      simp [low.x86_64.aes_gcm.encrypt, aesenc_eq, aesenclast_eq, List.foldlM,
        core.core_arch.x86.sse2._mm_xor_si128, evalCipher, evalRounds, nr]
  | Aes192 k =>
    obtain ⟨rfl, hrk⟩ := h
    have hl := k.round_keys.property
    rw [aesEncrypt, ← hrk]
    simp only [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds]
    generalize k.round_keys.val = l at hl ⊢
    match l, hl with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12], _ =>
      simp [low.x86_64.aes_gcm.encrypt, aesenc_eq, aesenclast_eq, List.foldlM,
        core.core_arch.x86.sse2._mm_xor_si128, evalCipher, evalRounds, nr]
  | Aes256 k =>
    obtain ⟨rfl, hrk⟩ := h
    have hl := k.round_keys.property
    rw [aesEncrypt, ← hrk]
    simp only [low.x86_64.aes.HwKey.splitKeys, vgSchedule, vgCtrRounds]
    generalize k.round_keys.val = l at hl ⊢
    match l, hl with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14], _ =>
      simp [low.x86_64.aes_gcm.encrypt, aesenc_eq, aesenclast_eq, List.foldlM,
        core.core_arch.x86.sse2._mm_xor_si128, evalCipher, evalRounds, nr]

/-! ## CTR -/

section ctr
variable {f l : BitVec 128} {rks : List (BitVec 128)} {alg : Algorithm} {kw : List (BitVec 32)}
  (henc : ∀ c, low.x86_64.aes_gcm.encrypt c f rks l = ok (aesEncrypt alg kw c))
include henc

theorem ctr_block_eq (icb p : Quad32) (i : Nat) :
    low.x86_64.aes_gcm.ctr_block (swap (inc32 icb i)) f rks l p =
      ok (gctrEncryptBlock icb p alg kw i, swap (inc32 icb (i + 1))) := by
  simp only [low.x86_64.aes_gcm.ctr_block, counter_next, bind_ok, uncurry_apply_pair, henc,
    core.core_arch.x86.sse2._mm_xor_si128, inc32_inc32, gctrEncryptBlock, BitVec.xor_comm]

theorem ctr_blocks_eq (icb : Quad32) : ∀ (ps : List Quad32) (i : Nat),
    low.x86_64.aes_gcm.ctr_blocks f rks l ps (swap (inc32 icb i)) =
      ok (gctrEncryptRecursive icb alg kw ps i, swap (inc32 icb (i + ps.length)))
  | [], i => by simp [low.x86_64.aes_gcm.ctr_blocks, gctrEncryptRecursive]
  | p :: ps, i => by
    simp only [low.x86_64.aes_gcm.ctr_blocks, ctr_block_eq henc, bind_ok, uncurry_apply_pair,
      ctr_blocks_eq icb ps (i + 1), gctrEncryptRecursive, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

end ctr

/-! ## The loop over 128-byte chunks -/

/-- The 16-byte blocks of 128-byte chunks, as vectors. -/
def blocksAll (chunks : List (List U8)) : List Quad32 :=
  chunks.flatMap fun c => (chunksOf 16 c).map loadBytes

theorem length_blocksAll : ∀ (chunks : List (List U8)), (∀ c ∈ chunks, c.length = 128) →
    (blocksAll chunks).length = 8 * chunks.length
  | [], _ => rfl
  | c :: cs, h => by
    rw [blocksAll, List.flatMap_cons, ← blocksAll, List.length_append, List.length_map, chunksOf_length,
      h c (by simp), length_blocksAll cs (fun c hc => h c (by simp [hc])), List.length_cons]
    omega

section loop
variable {f l : BitVec 128} {rks : List (BitVec 128)} {alg : Algorithm} {kw : List (BitVec 32)}
  (henc : ∀ c, low.x86_64.aes_gcm.encrypt c f rks l = ok (aesEncrypt alg kw c))
include henc

theorem by8_loop_eq (icb : Quad32) :
    ∀ (chunks : List (List U8)), (∀ c ∈ chunks, c.length = 128) → ∀ i : Nat,
      low.x86_64.aes_gcm.by8_loop f rks l chunks (swap (inc32 icb i)) =
        ok (swap (inc32 icb (i + 8 * chunks.length)),
          (gctrEncryptRecursive icb alg kw (blocksAll chunks) i).flatMap low.x86_64.aes_gcm.bytes)
  | [], _, i => by simp [low.x86_64.aes_gcm.by8_loop, blocksAll, gctrEncryptRecursive]
  | c :: cs, hc, i => by
    have hp : ((chunksOf 16 c).map loadBytes).length = 8 := by
      rw [List.length_map, chunksOf_length, hc c (by simp)]
    have hb : blocksAll (c :: cs) = (chunksOf 16 c).map loadBytes ++ blocksAll cs := by
      rw [blocksAll, List.flatMap_cons, ← blocksAll]
    rw [low.x86_64.aes_gcm.by8_loop]
    simp only [ctr_blocks_eq henc, bind_ok, uncurry_apply_pair, hp,
      by8_loop_eq icb cs (fun c h => hc c (by simp [h])) (i + 8)]
    rw [hb, gctr_append, hp, List.flatMap_append, List.length_cons,
      show i + 8 + 8 * cs.length = i + 8 * (cs.length + 1) by ring]

end loop

/-! ## Bytes and blocks -/

theorem length_bytes (q : BitVec 128) : (low.x86_64.aes_gcm.bytes q).length = 16 := by
  simp [low.x86_64.aes_gcm.bytes, storeBytes, leQuad32ToBytes]

theorem bytes_bv (q : BitVec 128) : (low.x86_64.aes_gcm.bytes q).map (·.bv) = leQuad32ToBytes q := by
  simp only [low.x86_64.aes_gcm.bytes, storeBytes, Std.Array.from_val, List.map_map]
  conv_rhs => rw [← List.map_id (leQuad32ToBytes q)]
  rfl

theorem flatMap_bytes_bv (qs : List (BitVec 128)) :
    (qs.flatMap low.x86_64.aes_gcm.bytes).map (·.bv) = leSeqQuad32ToBytes qs := by
  rw [leSeqQuad32ToBytes, List.map_flatMap]
  simp only [bytes_bv]

theorem length_flatMap_bytes (qs : List (BitVec 128)) :
    (qs.flatMap low.x86_64.aes_gcm.bytes).length = 16 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.flatMap_cons, List.length_append, length_bytes, ih, List.length_cons]; ring

theorem chunksOf_flatMap_bytes : ∀ (qs : List (BitVec 128)),
    chunksOf 16 (qs.flatMap low.x86_64.aes_gcm.bytes) = qs.map low.x86_64.aes_gcm.bytes
  | [] => rfl
  | q :: qs => by
    rw [List.flatMap_cons, chunksOf_append (by omega) 1 _ _ (by rw [length_bytes]),
      chunksOf_self _ (by omega) (length_bytes q), chunksOf_flatMap_bytes qs, List.map_cons, List.singleton_append]

theorem chunksRest_flatMap_bytes (qs : List (BitVec 128)) :
    chunksRest 16 (qs.flatMap low.x86_64.aes_gcm.bytes) = [] :=
  List.eq_nil_of_length_eq_zero (by rw [chunksRest_length, length_flatMap_bytes]; omega)

theorem padBlocks_flatMap_bytes (qs : List (BitVec 128)) :
    padBlocks (qs.flatMap low.x86_64.aes_gcm.bytes) = qs.map reverseBytesQuad32 := by
  rw [padBlocks, chunksOf_flatMap_bytes, chunksRest_flatMap_bytes, ite_eq_left rfl, List.append_nil, List.map_map]
  refine List.map_congr_left (fun q _ => ?_)
  simp only [Function.comp, blockBE, low.x86_64.aes_gcm.bytes, load_store]

theorem blocks_split (b : List U8) :
    (chunksOf 16 b).map loadBytes =
      blocksAll (chunksOf 128 b) ++ (chunksOf 16 (chunksRest 128 b)).map loadBytes := by
  rw [(chunks_128 b).1, List.map_append, List.map_flatMap, blocksAll]

/-! ## GCTR on the whole input -/

/-- `by8`'s output, the whole blocks then the last partial one, is Vale's GCTR. -/
theorem by8_out (icb : Quad32) (alg : Algorithm) (kw : List (BitVec 32)) (b : List U8) :
    ((gctrEncryptRecursive icb alg kw (blocksAll (chunksOf 128 b)) 0).flatMap low.x86_64.aes_gcm.bytes ++
      ((gctrEncryptRecursive icb alg kw ((chunksOf 16 (chunksRest 128 b)).map loadBytes)
          (0 + 8 * (chunksOf 128 b).length)).flatMap low.x86_64.aes_gcm.bytes ++
        if (chunksRest 16 (chunksRest 128 b)).isEmpty = true then []
        else List.take (chunksRest 16 (chunksRest 128 b)).length (low.x86_64.aes_gcm.bytes
          (gctrEncryptBlock icb (low.x86_64.ghash.loadPadded (chunksRest 16 (chunksRest 128 b))) alg kw
            (0 + 8 * (chunksOf 128 b).length +
              ((chunksOf 16 (chunksRest 128 b)).map loadBytes).length))))).map (·.bv) =
      gctrEncrypt icb (b.map (·.bv)) alg kw := by
  have hch : ∀ c ∈ chunksOf 128 b, c.length = 128 := fun c h => chunksOf_length_mem h
  have hB := length_blocksAll _ hch
  have hall : (chunksOf 16 b).map loadBytes =
      blocksAll (chunksOf 128 b) ++ (chunksOf 16 (chunksRest 128 b)).map loadBytes := blocks_split b
  have hidx : 0 + 8 * (chunksOf 128 b).length + ((chunksOf 16 (chunksRest 128 b)).map loadBytes).length =
      b.length / 16 := by
    rw [← hB, Nat.zero_add, ← List.length_append, ← hall, List.length_map, chunksOf_length]
  rw [← (chunks_128 b).2, hidx, show 0 + 8 * (chunksOf 128 b).length = 0 + (blocksAll (chunksOf 128 b)).length by
    rw [hB], ← List.append_assoc, ← List.flatMap_append, ← gctr_append, ← hall]
  have hr := chunksRest_length 16 b
  simp only [gctrEncrypt, List.length_map]
  by_cases h0 : b.length % 16 = 0
  · have ht : chunksRest 16 b = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [ht, List.isEmpty_nil, ite_true, h0, List.append_nil, flatMap_bytes_bv, leBytesToSeqQuad32_load]
  · have ht : (chunksRest 16 b).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]; intro h; rw [h] at hr; simp at hr; omega
    have hk : b.length - b.length % 16 = 16 * (b.length / 16) := by omega
    have hd : b.drop (16 * (b.length / 16)) = chunksRest 16 b := rfl
    have hpad : padTo128Bits ((chunksRest 16 b).map (·.bv)) =
        (chunksRest 16 b).map (·.bv) ++ List.replicate (16 - b.length % 16) 0 := by
      rw [padTo128Bits, List.length_map, hr, Nat.mod_mod, ite_eq_right h0]
    have hlp : low.x86_64.ghash.loadPadded (chunksRest 16 b) =
        leBytesToQuad32 ((chunksRest 16 b).map (·.bv) ++ List.replicate (16 - b.length % 16) 0) := by
      rw [low.x86_64.ghash.loadPadded, loadBytes, List.map_append, List.map_replicate, hr]
      rfl
    simp only [ht, Bool.false_eq_true, ite_false, h0, List.map_append, flatMap_bytes_bv,
      hk, ← List.map_take, ← List.map_drop, hd, leBytesToSeqQuad32_load, hpad, hlp, hr,
      show 16 * (b.length / 16) / 16 = b.length / 16 by omega]
    rw [List.map_take, bytes_bv, ← hk, chunksOf_take16]

/-! ## `by8` -/

/-- `by8`, for any table: Vale's GCTR from the counter after `j0`, and GHASH
over the AAD's and the ciphertext's padded blocks. -/
theorem by8_spec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) {H : P} (ghash : low.x86_64.ghash.Ghash) (hg : Hashes H ghash.table) (j0 : Quad32)
    (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad inout : Slice U8)
    (haad : aad.length < 2 ^ 63) (hin : inout.length < 2 ^ 63) :
    low.x86_64.aes_gcm.by8 ENC hk ghash y0 aad inout ⦃ r => r.1.table = ghash.table ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
      r.1.poly = ghashPoly H ghash.poly
        ((padBlocks aad.val ++ padBlocks (if ENC then r.2.val else inout.val)).map toPoly) ⦄ := by
  obtain ⟨⟨f, rks, l⟩, hrk⟩ : ∃ r, hk.splitKeys = r := ⟨_, rfl⟩
  have henc : ∀ c, low.x86_64.aes_gcm.encrypt c f rks l = ok (aesEncrypt alg kw c) := by
    intro c; have := encrypt_eq hk alg kw hkey c; rw [hrk] at this; exact this
  have hcn : low.x86_64.aes_gcm.Counter.new y0 = ok (swap (inc32 (inc32 j0 1) 0)) := by
    rw [inc32_zero]; exact counter_new j0 y0 hy
  have hout := by8_out (inc32 j0 1) alg kw inout.val
  have hlen := (List.length_map fun x : U8 => x.bv).symm.trans (congrArg List.length hout)
  rw [length_gctrEncrypt, List.length_map fun x : U8 => x.bv] at hlen
  unfold low.x86_64.aes_gcm.by8
  apply WP.spec_bind (hg.add ghash rfl aad haad)
  rintro g1 ⟨t1, h1⟩
  have before : (if ENC then ok g1 else low.x86_64.ghash.Ghash.add g1 inout) ⦃ g2 => g2.table = ghash.table ∧
      g2.poly = ghashPoly H g1.poly (if ENC then [] else (padBlocks inout.val).map toPoly) ⦄ := by
    cases ENC
    · exact hg.add g1 t1 inout hin
    · exact (WP.spec_ok _).2 ⟨t1, (ghashPoly_nil _ _).symm⟩
  apply WP.spec_bind before
  rintro g2 ⟨t2, h2⟩
  simp only [bind_ok, uncurry_apply_pair, readKeys_eq, hrk, hcn,
    by8_loop_eq henc _ _ fun c h => chunksOf_length_mem h, ctr_blocks_eq henc, ctr_block_eq henc, ite_ok]
  rw [dite_eq_left (by rw [hlen]; exact inout.property)]
  cases ENC
  · rw [ite_eq_right (by decide), bind_ok]
    refine (WP.spec_ok _).2 ⟨t2, by rw [Slice.from_val]; exact hout, ?_⟩
    rw [h2, h1, List.map_append, ghashPoly_append]
    rfl
  · apply WP.spec_bind (hg.add g2 t2 _ (by rw [Slice.length, Slice.from_val, hlen]; exact hin))
    rintro g3 ⟨t3, h3⟩
    refine (WP.spec_ok _).2 ⟨t3, by rw [Slice.from_val]; exact hout, ?_⟩
    rw [h3, h2, h1, List.map_append, ghashPoly_append]
    rfl

end rind.x86_64
