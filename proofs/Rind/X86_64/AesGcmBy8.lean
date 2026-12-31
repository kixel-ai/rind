module
public import Rind.Slice
public import Rind.GcmSlices
public import Rind.X86_64.AesCtrBridge
public import Rind.X86_64.Blockwise
public import Rind.X86_64.GhashDispatch
public import Rind.X86_64.AesGcm
public import Rind.GcmSpec
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# rind's SSE AES-GCM, `by8`

`by8`, Aeneas's translation, is Vale's `gctr_encrypt_LE` and `ghash_LE`,
without their bound of 2^32 bytes: its counter mode is `apply_by8`'s, which
`Rind.X86_64.AesCtrBridge` proves, and its GHASH is the table's,
`Rind.X86_64.GhashDispatch`'s. The byte lemmas here serve the short path and
the AVX-512 kernels too.
-/

local notation "P" => Polynomial (ZMod 2)

set_option maxRecDepth 20000

namespace rind.x86_64
open rind.x86_64.aes

theorem bvs_getElem_local (l : List U8) (i : Nat) (hi : i < l.length) :
    (bvs l)[i]! = (l[i]!).bv := by
  rw [getElem!_pos _ i (by simp [bvs]; exact hi), getElem!_pos l i hi, List.getElem_map]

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

theorem rev_swap_rev (q : Quad32) : reverseBytesQuad32 (swap (reverseBytesQuad32 q)) = swap q := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_reverseBytesQuad32 _ hk, getLsbD_swap, getLsbD_swap, getLsbD_reverseBytesQuad32 _ (by omega)]
  simp only [hk, decide_true, Bool.true_and, show 8 * (15 - k / 8) + k % 8 < 128 by omega]
  congr 1; omega

/-! ## The rounds -/

/-- `HwKey.splitKeys`' first key, middle keys, and last key encrypt as Vale's AES. -/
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

/-! ## Bytes and blocks -/

/-- The 16-byte blocks of longer chunks, as vectors. -/
def blocksAll (chunks : List (List U8)) : List Quad32 :=
  chunks.flatMap fun c => (chunksOf 16 c).map loadBytes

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

theorem u8_ext {a b : U8} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl

/-- Byte `k` of `Y`, zero past its end. -/
def yb (Y : List U8) (k : Nat) : BitVec 8 := (Y[k]?.map (·.bv)).getD 0

theorem byte_loadBytes (Y : List U8) {i : Nat} (hi : i < 16) : byte (loadBytes Y) i = yb Y i := by
  rw [loadBytes, byte_leBytesToQuad32 _ hi]
  simp only [yb, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  rfl

theorem yb_append (A B : List U8) (k : Nat) :
    yb (A ++ B) k = if k < A.length then yb A k else yb B (k - A.length) := by
  unfold yb
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega)]

theorem yb_take (A : List U8) (n k : Nat) : yb (A.take n) k = if k < n then yb A k else 0 := by
  unfold yb
  rw [List.getElem?_take]
  split <;> rfl

theorem yb_replicate (n k : Nat) : yb (List.replicate n 0#u8) k = 0 := by
  unfold yb
  by_cases h : k < n
  · rw [List.getElem?_replicate_of_lt h]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- GHASH's padded blocks of `X`, as 16-byte slices of `X` zero-extended. -/
theorem padBlocks_range (X : List U8) (N : Nat) (hN : 16 ≤ N) :
    padBlocks X = (List.range ((X.length + 15) / 16)).map fun b =>
      blockBE (((X ++ List.replicate N 0#u8).drop (16 * b)).take 16) := by
  have hw : ∀ b ∈ List.range (X.length / 16), blockBE ((X.drop (16 * b)).take 16) =
      blockBE (((X ++ List.replicate N 0#u8).drop (16 * b)).take 16) := fun b hb => by
    have := List.mem_range.1 hb
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  rw [padBlocks, chunksOf, List.map_map]
  by_cases h : X.length % 16 = 0
  · have : chunksRest 16 X = [] := List.eq_nil_of_length_eq_zero (by rw [chunksRest_length]; exact h)
    rw [this, ite_eq_left rfl, List.append_nil, show (X.length + 15) / 16 = X.length / 16 by omega]
    exact List.map_congr_left hw
  · have hne : chunksRest 16 X ≠ [] := fun he => by
      have := congrArg List.length he; rw [chunksRest_length] at this; simp at this; omega
    rw [ite_eq_right hne, show (X.length + 15) / 16 = X.length / 16 + 1 by omega, List.range_succ, List.map_append,
      List.map_singleton]
    refine congrArg₂ (· ++ ·) (List.map_congr_left hw) ?_
    rw [tailBlock, chunksRest]
    congr 2
    congr 1
    apply List.ext_getElem?; intro k
    by_cases hk : k < X.length - 16 * (X.length / 16)
    · have h1 : 16 * (X.length / 16) + k < X.length := by omega
      simp [List.getElem?_take, List.getElem?_drop, List.getElem?_append, hk, h1, show k < 16 by omega]
    · by_cases hk' : k < 16
      · have h1 : ¬ 16 * (X.length / 16) + k < X.length := by omega
        have h2 : 16 * (X.length / 16) + k - X.length < N := by omega
        have h3 : k - (X.length - 16 * (X.length / 16)) < 16 - (X.length - 16 * (X.length / 16)) := by omega
        simp [List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.getElem?_replicate, hk, hk', h1,
          h2, h3]
      · have h3 : ¬ k - (X.length - 16 * (X.length / 16)) < 16 - (X.length - 16 * (X.length / 16)) := by omega
        simp [List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.getElem?_replicate, hk, hk', h3]

/-! ## `by8` -/

theorem length_flatMap_arrays_local {T : Type} {N : Usize} (l : List (Std.Array T N)) :
    (l.flatMap (·.val)).length = N.val * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, a.property, List.length_cons, Nat.mul_succ]
    omega

theorem flatMap_chunk_local {T : Type} {N : Usize} (l : List (Std.Array T N)) :
    ∀ i (hi : i < l.length), ((l.flatMap (·.val)).drop (i * N.val)).take N.val = (l[i]).val := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    have ha : a.val.length = N.val := a.property
    cases i with
    | zero => simp [List.take_left' ha]
    | succ i =>
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
        List.drop_left' ha, List.getElem_cons_succ]
      exact ih i (by simpa using hi)

theorem as_flattened_mut_back_spec {T : Type} {N : Usize} (s : Slice (Std.Array T N))
    (h : N.val * s.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut s ⦃ t back =>
      t.val = s.val.flatMap (·.val) ∧
      ∀ (l : List (Std.Array T N)) (t' : Slice T), l.length = s.length →
        t'.val = l.flatMap (·.val) → (back t').val = l ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  have hl : (s.val.flatMap (·.val)).length ≤ Usize.max := by
    rw [length_flatMap_arrays_local]; exact h
  simp only [hl, ↓reduceDIte, WP.spec_ok, WP.uncurry'_pair, Slice.from_val, true_and]
  intro l t' hls ht
  apply List.ext_getElem (by simp [hls, Slice.length])
  intro i h1 h2
  rw [List.getElem_mapIdx]
  apply Std.Array.ext
  rw [Std.Array.from_slice_val _ _ (by
    simp only [Slice.from_val, List.length_take, List.length_drop, ht, length_flatMap_arrays_local]
    have : i < l.length := h2
    have : (i + 1) * N.val ≤ l.length * N.val := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm]
    omega)]
  rw [Slice.from_val, ht, flatMap_chunk_local l i h2]

theorem flat_map_chunks128 (s : Slice (Std.Array U8 128#usize)) (t' : Slice U8)
    (ht : t'.length = 128 * s.length) :
    (List.mapIdx (fun i a => a.from_slice
      (Slice.from (List.take 128#usize.val (List.drop (i * 128#usize.val) t'.val)) (by
        rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq]))) s.val).flatMap (·.val) = t'.val := by
  apply List.ext_getElem (by simp [List.length_mapIdx, ht, Slice.length, Nat.mul_comm])
  intro i h1 h2
  have hi128 : i < 128 * s.length := by
    simpa [length_flatMap_arrays_local, Nat.mul_comm] using h1
  rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2]
  let L : List (Std.Array U8 128#usize) := List.mapIdx (fun i a => a.from_slice
      (Slice.from (List.take 128#usize.val (List.drop (i * 128#usize.val) t'.val)) (by
        rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq]))) s.val
  change (L.flatMap (·.val))[i]! = t'.val[i]!
  have hL : L.length = s.length := by simp [L]
  have hfm := getElem!_flatMapN (by decide : 0 < (128#usize : Usize).val) L
    (by rw [hL]; exact hi128)
  rw [hfm]
  have hq : i / 128 < s.length := by omega
  simp [L, List.getElem!_eq_getElem?_getD, hq, h2, ht]
  have hdrop : i / 128 * 128 < t'.length := by omega
  have htake : 128 ≤ t'.length - i / 128 * 128 := by omega
  rw [Std.Array.from_slice_val _ _ (by simpa using htake)]
  simp [List.getElem!_eq_getElem?_getD, h2, ht, List.getElem?_take, List.getElem?_drop, hdrop, htake]
  have hm : i % 128 < 128 := Nat.mod_lt _ (by decide)
  simp [hm, show i / 128 * 128 + i % 128 = i by omega]

/-- `div_ceil` by a block's length. -/
theorem div_ceil_16 (x : Usize) :
    ∃ y : Usize, core.num.Usize.div_ceil x 16#usize = ok y ∧ y.val = (x.val + 15) / 16 := by
  rw [div_ceil_eq, dite_eq_right (show ¬ (16#usize : Usize).val = 0 by decide)]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.ofNatCore_val_eq]
  rfl

/-! ## The tail -/

/-- `xor` is bytewise. -/
theorem xor_spec (a b : Std.Array U8 16#usize) :
    low.x86_64.aes_gcm.xor a b ⦃ r => ∀ i < 16, r.val[i]!.bv = a.val[i]!.bv ^^^ b.val[i]!.bv ⦄ := by
  unfold low.x86_64.aes_gcm.xor low.x86_64.aes_gcm.xor_loop
  apply WP.spec_mono (rind.Loop.range_loop (σ := Std.Array U8 16#usize) 16 (fun k out => ∀ i < 16, out.val[i]!.bv =
      if i < k then a.val[i]!.bv ^^^ b.val[i]!.bv else a.val[i]!.bv) _ ?_ _ _ rfl (by decide) ?_)
  · intro r hr i hi
    rw [hr i hi, ite_eq_left hi]
  · intro it out he hs inv
    unfold low.x86_64.aes_gcm.xor_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      simp only [lift, bind_ok]
      step with Std.Array.update_spec as ⟨out', hout'⟩
      refine ⟨by rw [hen]; exact he, hst, by omega, fun i hi => ?_⟩
      have hi0 : it.start.val < out.val.length := by simp; omega
      rw [hout', Std.Array.set_val_eq, getElem!_set _ _ _ hi0, hst]
      by_cases e : it.start.val = i
      · subst e
        have hx : x = b.val[it.start.val]! := by rw [hx, getElem!_pos]
        have hy : y = out.val[it.start.val]! := by rw [hy, getElem!_pos]
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        have hy : y.bv = a.val[it.start.val]!.bv := by rw [hy, inv _ hi, ite_eq_right (by omega)]
        exact congrArg₂ (· ^^^ ·) hy (congrArg UScalar.bv hx)
      · rw [ite_eq_right e, inv i hi]
        by_cases h : i < it.start.val
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro i hi
      rw [inv i hi, ite_eq_left (by omega), ite_eq_left hi]
  · intro i _
    rw [ite_eq_right (by simp)]

/-- `b` is block `q` of `X`, padded with zeros. -/
def Slot (X : List U8) (q : Nat) (b : Std.Array U8 16#usize) : Prop :=
  ∀ i < 16, b.val[i]!.bv = yb X (16 * q + i)

theorem yb_of_lt {X : List U8} {k : Nat} (h : k < X.length) : yb X k = X[k]!.bv := by
  rw [yb, List.getElem?_eq_getElem h, getElem!_pos X k h]; rfl

theorem yb_of_ge {X : List U8} {k : Nat} (h : X.length ≤ k) : yb X k = 0 := by
  rw [yb, List.getElem?_eq_none h]; rfl

/-- `load_partial` pads the last block. -/
theorem load_partial_slot (X : List U8) (q : Nat) (tail : Slice U8) (hq : q = X.length / 16)
    (ht : tail.val = X.drop (16 * q)) : low.x86_64.ghash.load_partial tail ⦃ b => Slot X q b ⦄ := by
  have hl : tail.length = X.length - 16 * q := by
    change tail.val.length = _
    rw [ht, List.length_drop]
  apply WP.spec_mono (load_partial_spec tail (by omega))
  intro b hb i hi
  have hbl : b.val.length = 16 := b.property
  have at_i := congrArg (·[i]!) hb
  rw [bvs, rind.modes.getElem!_bvs _ (by omega)] at at_i
  rw [at_i]
  by_cases h : i < tail.val.length
  · have hx : 16 * q + i < X.length := by change i < tail.length at h; omega
    rw [getElem!_append_of_lt _ _ (by simpa using h), bvs, rind.modes.getElem!_bvs _ h, ht, yb_of_lt hx]
    simp [List.getElem!_eq_getElem?_getD]
  · have hx : X.length ≤ 16 * q + i := by change ¬ i < tail.length at h; omega
    have hr : i - tail.val.length < 16 - tail.length := by change ¬ i < tail.length at h; change _ - tail.length < _; omega
    rw [getElem!_append_of_ge _ _ (by simpa using h), yb_of_ge hx, bvs_length,
      getElem!_pos _ _ (by simpa using hr), List.getElem_replicate]
    rfl

/-- `xor_blocks`'s loop XORs each whole block with its block of keystream. -/
theorem xor_blocks_loop_spec (ks blocks : Slice (Std.Array U8 16#usize)) (room : blocks.val.length ≤ ks.val.length) :
    low.x86_64.aes_ctr.xor_blocks_loop { start := 0#usize, «end» := Slice.len blocks } ks blocks ⦃ r =>
      r.val.length = blocks.val.length ∧ ∀ q < blocks.val.length, ∀ i < 16,
        (r.val[q]!).val[i]!.bv = (blocks.val[q]!).val[i]!.bv ^^^ (ks.val[q]!).val[i]!.bv ⦄ := by
  unfold low.x86_64.aes_ctr.xor_blocks_loop
  apply WP.spec_mono (rind.Loop.range_loop (σ := Slice (Std.Array U8 16#usize)) blocks.val.length
    (fun k r => r.val.length = blocks.val.length ∧
      (∀ q < k, ∀ i < 16, (r.val[q]!).val[i]!.bv = (blocks.val[q]!).val[i]!.bv ^^^ (ks.val[q]!).val[i]!.bv) ∧
      ∀ q, k ≤ q → r.val[q]! = blocks.val[q]!) _ ?_ _ _ (by simp) (by simp) ?_)
  · rintro r ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro it bs he hs ⟨hl, h2, h3⟩
    unfold low.x86_64.aes_ctr.xor_blocks_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      have hi0 : it.start.val < bs.val.length := by omega
      step as ⟨input, hinput⟩
      step as ⟨k, hk⟩
      step with xor_spec as ⟨output, houtput⟩
      step with Slice.update_spec as ⟨bs', hbs'⟩
      have hin : input = blocks.val[it.start.val]! := by rw [← h3 _ (Nat.le_refl _), hinput, getElem!_pos]
      have hk : k = ks.val[it.start.val]! := by rw [hk, getElem!_pos]
      have hb (q : Nat) : bs'.val[q]! = if it.start.val = q then output else bs.val[q]! := by
        rw [hbs', Slice.set_val_eq, getElem!_set _ _ _ hi0]
      refine ⟨by rw [hen]; exact he, hst, by omega, by rw [hbs', Slice.set_val_eq, List.length_set, hl], ?_, ?_⟩
      · intro q hq i hi
        rw [hb]
        split_ifs with e
        · subst e; rw [houtput i hi, hin, hk]
        · exact h2 q (by omega) i hi
      · intro q hq
        rw [hb, ite_eq_right (by omega), h3 q (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have e : it.start.val = blocks.val.length := by omega
      rw [e] at h2 h3
      exact ⟨hl, h2, h3⟩
  · exact ⟨rfl, fun q hq => absurd hq (by simp), fun _ _ => rfl⟩

/-- `xor_blocks` XORs the bytes that its keystream's blocks hold. -/
theorem xor_blocks_spec (f : Nat → BitVec 8) (data : Slice U8) (ks : Slice (Std.Array U8 16#usize))
    (room : (data.val.length + 15) / 16 ≤ ks.val.length)
    (stream : ∀ q < (data.val.length + 15) / 16, ∀ i < 16, (ks.val[q]!).val[i]!.bv = f (16 * q + i)) :
    low.x86_64.aes_ctr.xor_blocks data ks ⦃ r =>
      r.val.length = data.val.length ∧ ∀ i < data.val.length, r.val[i]!.bv = data.val[i]!.bv ^^^ f i ⦄ := by
  have h16 : (16#usize : Usize).val = 16 := rfl
  unfold low.x86_64.aes_ctr.xor_blocks
  step with rind.modes.as_chunks_mut_spec 16#usize (by decide) data as ⟨blocks, tail, back, hcl, hci, htl, hback⟩
  have hcl : blocks.val.length = data.val.length / 16 := hcl
  have htl' : tail.val.length = data.val.length - data.val.length / 16 * 16 := by rw [htl, List.length_drop]
  step with xor_blocks_loop_spec ks blocks (by omega) as ⟨blocks1, hbl, hb⟩
  have finish (tail1 : Slice U8) (hl1 : tail1.val.length = tail.val.length)
      (ht1 : ∀ i < tail.val.length, tail1.val[i]!.bv = tail.val[i]!.bv ^^^ f (16 * blocks.val.length + i)) :
      (back (blocks1, tail1)).val.length = data.val.length ∧
        ∀ i < data.val.length, (back (blocks1, tail1)).val[i]!.bv = data.val[i]!.bv ^^^ f i :=
    chunks_assemble (N := 16#usize) (by decide) f data blocks blocks1 tail tail1 hcl hci htl hbl
      (fun q hq i hi => by
        change q < blocks.val.length at hq
        rw [hb q hq i hi, stream q (by omega) i hi]; rfl) hl1 ht1 (back (blocks1, tail1)).val
      (hback _ _ (by
        have := data.property
        rw [List.length_append, length_flatMapN, h16, hbl, hl1]
        omega))
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases none : tail.length = 0
  · have none' : tail.val.length = 0 := none
    rw [ite_eq_left (by simpa using none), WP.spec_ok]
    exact finish tail rfl fun i hi => by omega
  · have some : tail.val.length ≠ 0 := none
    have short : tail.length < 16 := by change tail.val.length < 16; omega
    rw [ite_eq_right (by simpa using none)]
    step with load_partial_slot tail.val 0 tail (by change tail.val.length < 16 at short; omega) (by simp)
      as ⟨last, hlast⟩
    have inside : blocks.val.length < ks.val.length := by omega
    step with Slice.index_usize_spec ks (Slice.len blocks) inside as ⟨k, hk⟩
    have hk : k = ks.val[blocks.val.length]! := by rw [hk, getElem!_pos] <;> rfl
    step with xor_spec as ⟨c, hc⟩
    step with store_partial_spec tail c short as ⟨tail1, hl1, ht1⟩
    have hl1' : tail1.val.length = tail.val.length := hl1
    refine finish tail1 hl1' fun i hi => ?_
    have hcl' : c.val.length = 16 := c.property
    have at_i := congrArg (·[i]!) ht1
    simp only [bvs] at at_i
    rw [rind.modes.getElem!_bvs _ (by omega)] at at_i
    have pad : last.val[i]!.bv = tail.val[i]!.bv := by
      rw [hlast i (by omega), Nat.mul_zero, Nat.zero_add, yb_of_lt hi]
    rw [at_i, ← stream _ (by omega) i (by omega), ← hk, ← pad, ← hc i (by omega), ← rind.modes.getElem!_bvs _ (by omega)]
    simp [List.getElem!_eq_getElem?_getD, Slice.length, hi]

/-- `xor_tail` XORs the keystream that starts at the counter it is given. -/
theorem xor_tail_spec (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (n : Std.Array U8 12#usize) (c : U32) (tail : Slice U8)
    (hshort : tail.length < 128) :
    low.x86_64.aes_ctr.xor_tail hk n c tail ⦃ r =>
      r.val.length = tail.val.length ∧ ∀ i < tail.val.length,
        r.val[i]!.bv = tail.val[i]!.bv ^^^ ksByte alg kw (gcmCounter n c) i ⦄ := by
  have hshort : tail.val.length < 128 := hshort
  unfold low.x86_64.aes_ctr.xor_tail
  step with aes_ctr_counter_block_spec n c as ⟨y, hy⟩
  simp only [lift, bind_ok]
  by_cases few : tail.val.length ≤ 80
  · rw [ite_eq_left (by scalar_tac)]
    obtain ⟨m, em, hm⟩ := div_ceil_16 (Slice.len tail)
    rw [Slice.len_val] at hm
    have hm : m.val = (tail.val.length + 15) / 16 := hm
    simp only [em, bind_ok]
    step with aesCtr.xor_first_spec hkey _ y hy _ _ as ⟨ks, hks⟩
    have hs : (Array.to_slice ks).val = ks.val := Std.Array.val_to_slice ks
    have h5 : ks.val.length = 5 := ks.property
    apply xor_blocks_spec
    · rw [hs, h5]; omega
    · intro q hq i hi
      have hl : (ks.val[q]!).val.length = 16 := (ks.val[q]!).property
      have zero : loadBytes ((Std.Array.repeat 5#usize (Std.Array.repeat 16#usize 0#u8)).val[q]!).val = 0#128 := by
        rw [getElem!_pos _ q (by simp; omega)]
        simp only [Std.Array.repeat_val, List.getElem_replicate]
        decide
      rw [hs, ← yb_of_lt (by omega), ← byte_loadBytes _ hi, hks q (by omega) (by omega), zero, BitVec.zero_xor,
        ksByte, show (16 * q + i) / 16 = q by omega, show (16 * q + i) % 16 = i by omega]
  · rw [ite_eq_right (by scalar_tac)]
    obtain ⟨keys, run, -, -⟩ := aesCtr.all_round_keys_eq hkey
    simp only [run, bind_ok]
    step with aesCtr.xor_ctr8_spec hkey _ y hy _ run as ⟨ks, hks⟩
    have hs : (Array.to_slice ks).val = ks.val := Std.Array.val_to_slice ks
    have hl : ks.val.length = 128 := ks.property
    step with rind.as_chunks_spec 16#usize (by decide) (Array.to_slice ks) as ⟨blocks, rest, hflat, hrest⟩
    have none : rest.val = [] := by
      apply List.eq_nil_of_length_eq_zero
      have : rest.val.length = (Array.to_slice ks).val.length % 16 := hrest
      rw [this, hs, hl]
    rw [none, List.append_nil, hs] at hflat
    have h8 : blocks.val.length = 8 := by
      have := congrArg List.length hflat
      rw [length_flatMapN, hl] at this
      have : 16 * blocks.val.length = 128 := this
      omega
    apply xor_blocks_spec
    · omega
    · intro q hq i hi
      have := rind.modes.getElem!_flatMap16 blocks.val (j := 16 * q + i) (by omega)
      rw [hflat, show (16 * q + i) / 16 = q by omega, show (16 * q + i) % 16 = i by omega] at this
      have zero : ((Std.Array.repeat 128#usize 0#u8).val[16 * q + i]!).bv = 0#8 := by
        rw [getElem!_pos _ _ (by simp; omega)]
        simp only [Std.Array.repeat_val, List.getElem_replicate]
        rfl
      rw [← this, hks _ (by omega)]
      exact (congrArg (fun b : BitVec 8 => b ^^^ ksByte alg kw (gcmCounter n c) (16 * q + i)) zero)
        |>.trans BitVec.zero_xor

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
  unfold low.x86_64.aes_gcm.by8
  apply WP.spec_bind (hg.add ghash rfl aad haad)
  rintro g1 ⟨t1, h1⟩
  have before : (if ENC then ok (g1.table, g1.current) else do
      let g2 ← low.x86_64.ghash.Ghash.add g1 inout
      ok (g2.table, g2.current)) ⦃ g => g.1 = ghash.table ∧ low.x86_64.ghash.Ghash.poly ⟨g.1, g.2⟩ =
        ghashPoly H g1.poly (if ENC then [] else (padBlocks inout.val).map toPoly) ⦄ := by
    cases ENC
    · apply WP.spec_bind (hg.add g1 t1 inout hin)
      rintro g2 ⟨t2, h2⟩
      exact (WP.spec_ok _).2 ⟨t2, h2⟩
    · exact (WP.spec_ok _).2 ⟨t1, (ghashPoly_nil _ _).symm⟩
  apply WP.spec_bind before
  rintro ⟨gt, cur⟩ ⟨t2, h2⟩
  simp only [uncurry_apply_pair, lift, bind_ok] at t2 h2 ⊢
  have hyl : y0.val.length = 16 := by simp
  have hs : (Array.to_slice y0).val = y0.val := Std.Array.val_to_slice y0
  step as ⟨nonce, ctr, hnl, hcl, hn, hc⟩
  rw [hs] at hn hc
  obtain ⟨n1, en, hn1⟩ := try_from_len 12#usize nonce hnl
  rw [en]
  simp only [core.result.Result.unwrap, bind_ok]
  step with rind.spec.try_from_copy_ok 4#usize core.marker.CopyU8 ctr
    (by change ctr.val.length = 4; rw [hc, List.length_drop, hyl]) as ⟨r1, a1, hr1, ha1⟩
  subst hr1
  simp only [core.result.Result.unwrap, bind_ok]
  step with rind.modes.as_chunks_mut_spec 128#usize
      (by rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq]) inout
    as ⟨chunks, tail, chunks_back, hcl, hci, htl, hchunks_back⟩
  have h128 : (128#usize : Usize).val = 128 := rfl
  have hcl' : chunks.val.length = inout.val.length / 128 := by
    simpa [Slice.length] using hcl
  have hflat_bound : 128 * chunks.val.length ≤ Usize.max := by
    calc
      128 * chunks.val.length = 128 * (inout.val.length / 128) := by rw [hcl']
      _ ≤ inout.val.length := Nat.mul_div_le _ _
      _ ≤ Usize.max := inout.property
  step with as_flattened_mut_back_spec chunks hflat_bound
    as ⟨flat, flat_back, hflat, hflat_back⟩
  have hflat_len : flat.val.length = 128 * chunks.val.length := by
    rw [hflat, length_flatMap_arrays_local, h128, Nat.mul_comm]
  let ctr : U32 := core.num.U32.wrapping_add (core.num.U32.from_be_bytes a1) 1#u32
  dsimp [ctr]
  apply WP.spec_bind (apply_by8_spec hkey n1 ctr flat)
  intro flat1 hctr
  have hflat1_len : flat1.val.length = flat.val.length := by
    have h := congrArg List.length hctr
    rw [bvs_length, length_gctrEncrypt, bvs_length] at h
    exact h
  have hflat1_len' : flat1.val.length = 128 * chunks.val.length := hflat1_len.trans hflat_len
  let Lout : List (Std.Array U8 128#usize) := List.mapIdx (fun i a => a.from_slice
      (Slice.from (List.take 128#usize.val (List.drop (i * 128#usize.val) flat1.val)) (by
        rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq]))) chunks.val
  have hLout : Lout.flatMap (·.val) = flat1.val := by
    have hh := flat_map_chunks128 chunks (Slice.from flat1.val flat1.property)
      (by simpa [Slice.length] using hflat1_len')
    simpa [Lout, Slice.from_val] using hh
  have hchunks1 : (flat_back (Slice.from flat1.val flat1.property)).val = Lout := by
    apply hflat_back
    · simp [Lout]
    · simpa [Slice.from_val] using hLout.symm
  let chunks1 : Slice (Std.Array U8 128#usize) := flat_back (Slice.from flat1.val flat1.property)
  have hchunks1_len : chunks1.val.length = chunks.val.length := by
    rw [show chunks1.val = Lout from hchunks1]
    simp [Lout]
  have hflat_byte (j : Nat) (hj : j < flat1.val.length) :
      flat1.val[j]!.bv = flat.val[j]!.bv ^^^ ksByte alg kw (gcmCounter n1 ctr) j := by
    have hb := congrArg (fun l => l[j]!) hctr
    have hjflat : j < flat.val.length := by rw [← hflat1_len]; exact hj
    have hjbvs : j < (bvs flat.val).length := by rw [bvs_length]; exact hjflat
    rw [gctr_getElem! _ _ _ _ hjbvs] at hb
    rw [bvs_getElem_local flat1.val j hj, bvs_getElem_local flat.val j hjflat] at hb
    exact hb
  have hchunk_input (q : Nat) (hq : q < chunks.val.length) (i : Nat) (hi : i < 128) :
      chunks.val[q]!.val[i]!.bv = inout.val[128 * q + i]!.bv := by
    have hc := hci q hq
    rw [← getElem!_pos chunks.val q hq] at hc
    rw [hc]
    simp [List.getElem!_eq_getElem?_getD, hi, Nat.mul_comm q]
  have hchunk_output (q : Nat) (hq : q < chunks.val.length) (i : Nat) (hi : i < 128) :
      chunks1.val[q]!.val[i]!.bv = chunks.val[q]!.val[i]!.bv ^^^
        ksByte alg kw (gcmCounter n1 ctr) (128 * q + i) := by
    rw [show chunks1.val = Lout from hchunks1]
    have hq' : q < Lout.length := by simp [Lout, hq]
    have hf := getElem!_flatMapN (by decide : 0 < (128#usize : Usize).val) Lout
      (show 128 * q + i < 128 * Lout.length by omega)
    have hf' : (Lout.flatMap (·.val))[128 * q + i]!.bv =
        Lout[q]!.val[i]!.bv := by
      simpa [show (128 * q + i) / 128 = q by omega,
        show (128 * q + i) % 128 = i by omega] using congrArg (fun a => a.bv) hf
    rw [← hf']
    rw [hLout]
    rw [hflat_byte (128 * q + i) (by rw [hflat1_len']; omega)]
    have hbound : 128 * q + i < 128 * chunks.val.length := by omega
    have hcflat := getElem!_flatMapN (by decide : 0 < (128#usize : Usize).val)
      chunks.val hbound
    have hcflat' : (chunks.val.flatMap (·.val))[128 * q + i]!.bv =
        chunks.val[q]!.val[i]!.bv := by
      simpa [show (128 * q + i) / 128 = q by omega,
        show (128 * q + i) % 128 = i by omega] using congrArg (fun a => a.bv) hcflat
    rw [← hcflat']
    rw [hflat]
  have hctr_global : gcmCounter n1 ctr = inc32 j0 1 := by
    rw [gcmCounter_add, gcmCounter_split y0 j0 hy n1 (hn1.trans hn) a1 (ha1.trans hc)]
    rfl
  have hchunk_output' (q : Nat) (hq : q < chunks.val.length) (i : Nat) (hi : i < 128) :
      chunks1.val[q]!.val[i]!.bv = chunks.val[q]!.val[i]!.bv ^^^
        ksByte alg kw (inc32 j0 1) (128 * q + i) := by
    rw [hchunk_output q hq i hi, hctr_global]
  have assembled (tail1 : Slice U8) (ht1l : tail1.length = tail.length)
      (ht1 : ∀ i < tail.length, tail1.val[i]!.bv =
        tail.val[i]!.bv ^^^ ksByte alg kw (inc32 j0 1) (128 * chunks.val.length + i)) :
      (chunks_back (chunks1, tail1)).length = inout.length ∧
      bvs (chunks_back (chunks1, tail1)).val =
        gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw := by
    have hfit : (chunks1.val.flatMap (·.val) ++ tail1.val).length ≤ Usize.max := by
      have ht1l' : tail1.val.length = tail.length := by simpa using ht1l
      rw [List.length_append, length_flatMap_arrays_local, h128, hchunks1_len, ht1l']
      have htlen : tail.val.length = inout.val.length - 128 * chunks.val.length := by
        rw [htl, List.length_drop, hcl']
        simp [Nat.mul_comm]
      change 128 * chunks.val.length + tail.val.length ≤ Usize.max
      rw [htlen]
      change 128 * chunks.val.length + (inout.val.length - 128 * chunks.val.length) ≤ Usize.max
      have hmul : 128 * chunks.val.length ≤ inout.val.length := by
        rw [hcl']
        exact Nat.mul_div_le _ _
      rw [Nat.add_sub_of_le hmul]
      exact inout.property
    have hb := hchunks_back chunks1 tail1 hfit
    obtain ⟨hl, hr⟩ := chunks_assemble (N := 128#usize) (by decide)
      (ksByte alg kw (inc32 j0 1)) inout chunks chunks1 tail tail1
      hcl hci htl hchunks1_len hchunk_output' ht1l ht1 _ hb
    refine ⟨hl, ?_⟩
    apply eq_gctr _ _ _ _ _ (by simpa using hl)
    intro j hj
    have hjin : j < inout.val.length := by simpa [bvs] using hj
    have hjout : j < (chunks_back (chunks1, tail1)).val.length := by
      rw [hl]
      exact hjin
    rw [bvs_getElem_local _ _ hjout, bvs_getElem_local _ _ hjin, hr j hjin]
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases none : tail.length = 0
  · rw [ite_eq_left (by simpa using none)]
    simp only [bind_ok]
    have hout := assembled tail rfl (fun i hi => by omega)
    have hout' : (chunks_back (flat_back flat1, tail)).length = inout.length ∧
        bvs (chunks_back (flat_back flat1, tail)).val =
          gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw := by
      simpa [chunks1] using hout
    cases ENC
    · simp only [Bool.false_eq_true, ite_false, WP.spec_ok] at h2 ⊢
      change (ok (({ table := gt, current := cur } : low.x86_64.ghash.Ghash),
        chunks_back (flat_back flat1, tail))) ⦃r => _⦄
      simp only [WP.spec_ok]
      refine ⟨t2, hout'.2, ?_⟩
      rw [h2, h1, List.map_append, ghashPoly_append]
    · simp only [ite_true] at h2 ⊢
      change (do
        let ghash2 ← ({ table := gt, current := cur } : low.x86_64.ghash.Ghash).add
          (chunks_back (flat_back flat1, tail))
        ok (ghash2, chunks_back (flat_back flat1, tail))) ⦃r => _⦄
      apply WP.spec_bind (hg.add ⟨gt, cur⟩ t2 (chunks_back (flat_back flat1, tail)) (by
        rw [hout'.1]
        exact hin))
      rintro g3 ⟨t3, h3⟩
      refine (WP.spec_ok _).2 ⟨t3, hout'.2, ?_⟩
      rw [h3, h2, h1, ghashPoly_nil, List.map_append, ghashPoly_append]
  · rw [ite_eq_right (by simpa using none)]
    have htail_short : tail.length < 128 := by
      change tail.val.length < 128
      rw [htl, List.length_drop]
      change inout.val.length - (inout.val.length / 128) * 128 < 128
      omega
    step with xor_tail_spec hk alg kw hkey n1
      (core.num.U32.wrapping_add ctr (core.num.U32.wrapping_mul
        (UScalar.cast UScalarTy.U32 (flat_back flat1).len) 8#u32)) tail
      htail_short as ⟨tail1, htail1_len, htail1_bytes⟩
    have htail_counter : gcmCounter n1
        (core.num.U32.wrapping_add ctr (core.num.U32.wrapping_mul
          (UScalar.cast UScalarTy.U32 (flat_back flat1).len) 8#u32)) =
        inc32 (gcmCounter n1 ctr) (8 * chunks.val.length) := by
      have hback_val : (flat_back flat1).val = Lout := by
        simpa using hchunks1
      have hback_len : (flat_back flat1).length = chunks.length := by
        change (flat_back flat1).val.length = chunks.val.length
        rw [hback_val]
        simp [Lout]
      have hchunks_len : chunks.length = chunks.val.length := rfl
      rw [hchunks_len] at hback_len
      rw [gcmCounter_add, core.num.U32.wrapping_mul_val_eq, UScalar.cast_val_eq,
        Slice.len_val, hback_len, inc32_eq, inc32_eq]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, UScalar.size, UScalarTy.numBits,
        show (8#u32).val = 8 from rfl]
      omega
    have htail1_bytes' : ∀ i < tail.length, tail1.val[i]!.bv =
        tail.val[i]!.bv ^^^ ksByte alg kw (inc32 j0 1) (128 * chunks.val.length + i) := by
      intro i hi
      rw [htail1_bytes i hi, htail_counter, ksByte_inc, hctr_global]
      rw [show 16 * (8 * chunks.val.length) + i = 128 * chunks.val.length + i by ring]
    have hout := assembled tail1 htail1_len htail1_bytes'
    have hout' : (chunks_back (flat_back flat1, tail1)).length = inout.length ∧
        bvs (chunks_back (flat_back flat1, tail1)).val =
          gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw := by
      simpa [chunks1] using hout
    cases ENC
    · simp only [Bool.false_eq_true, ite_false, WP.spec_ok] at h2 ⊢
      refine ⟨t2, hout'.2, ?_⟩
      rw [h2, h1, List.map_append, ghashPoly_append]
    · simp only [ite_true] at h2 ⊢
      change (do
        let ghash2 ← ({ table := gt, current := cur } : low.x86_64.ghash.Ghash).add
          (chunks_back (flat_back flat1, tail1))
        ok (ghash2, chunks_back (flat_back flat1, tail1))) ⦃r => _⦄
      apply WP.spec_bind (hg.add ⟨gt, cur⟩ t2 (chunks_back (flat_back flat1, tail1)) (by
        rw [hout'.1]
        exact hin))
      rintro g3 ⟨t3, h3⟩
      refine (WP.spec_ok _).2 ⟨t3, hout'.2, ?_⟩
      rw [h3, h2, h1, ghashPoly_nil, List.map_append, ghashPoly_append]
end rind.x86_64
