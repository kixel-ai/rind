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

theorem chunksRest_flatMap_bytes (qs : List (BitVec 128)) :
    chunksRest 16 (qs.flatMap low.x86_64.aes_gcm.bytes) = [] :=
  List.eq_nil_of_length_eq_zero (by rw [chunksRest_length, length_flatMap_bytes]; omega)

theorem padBlocks_flatMap_bytes (qs : List (BitVec 128)) :
    padBlocks (qs.flatMap low.x86_64.aes_gcm.bytes) = qs.map reverseBytesQuad32 := by
  rw [padBlocks, chunksOf_flatMap_bytes, chunksRest_flatMap_bytes, ite_eq_left rfl, List.append_nil, List.map_map]
  refine List.map_congr_left (fun q _ => ?_)
  simp only [Function.comp, blockBE, low.x86_64.aes_gcm.bytes, load_store]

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

theorem usize_saturating_sub_val_local (x y : Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  have hx := x.hBounds
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  simp only [UScalar.val] at hx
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

theorem flat_map_chunks16 (s : Slice (Std.Array U8 16#usize)) (t' : Slice U8)
    (ht : t'.length = 16 * s.length) :
    (List.mapIdx (fun i a => a.from_slice
      (Slice.from (List.take 16#usize.val (List.drop (i * 16#usize.val) t'.val)) (by
        rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq]))) s.val).flatMap (·.val) = t'.val := by
  apply List.ext_getElem (by simp [List.length_mapIdx, ht, Slice.length, Nat.mul_comm])
  intro i h1 h2
  have hi16 : i < 16 * s.length := by
    simpa [length_flatMap_arrays_local, Nat.mul_comm] using h1
  rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2]
  let L : List (Std.Array U8 16#usize) := List.mapIdx (fun i a => a.from_slice
      (Slice.from (List.take 16#usize.val (List.drop (i * 16#usize.val) t'.val)) (by
        rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq]))) s.val
  change (L.flatMap (·.val))[i]! = t'.val[i]!
  have hL : L.length = s.length := by simp [L]
  have hfm := rind.modes.getElem!_flatMap16 L (by rw [hL]; exact hi16)
  rw [hfm]
  have hq : i / 16 < s.length := by omega
  simp [L, List.getElem!_eq_getElem?_getD, hq, h2, ht]
  have hdrop : i / 16 * 16 < t'.length := by omega
  have htake : 16 ≤ t'.length - i / 16 * 16 := by omega
  rw [Std.Array.from_slice_val _ _ (by simpa using htake)]
  simp [List.getElem!_eq_getElem?_getD, h2, ht, List.getElem?_take, List.getElem?_drop, hdrop, htake]
  have hm : i % 16 < 16 := Nat.mod_lt _ (by omega)
  simp [hm, show i / 16 * 16 + i % 16 = i by omega]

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

theorem xor_tail_spec (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (n : Std.Array U8 12#usize) (c : U32) (tail : Slice U8)
    (hshort : tail.length < 128) :
    low.x86_64.aes_ctr.xor_tail hk n c tail ⦃ r =>
      r.val.length = tail.val.length ∧ ∀ i < tail.val.length,
        r.val[i]!.bv = tail.val[i]!.bv ^^^ ksByte alg kw (gcmCounter n c) i ⦄ := by
  unfold low.x86_64.aes_ctr.xor_tail
  simp only [Slice.len_val, lift, bind_ok, core.cmp.impls.OrdUsize.min_val]
  simp only [Array.to_slice_mut]
  step with as_flattened_mut_back_spec ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).to_slice) (by rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq]) as ⟨s1, hs1, hlen1, hfback⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := core.cmp.impls.OrdUsize.min tail.len 80#usize } s1
      (by change _ ≤ s1.val.length; rw [hlen1]; simp)
      as ⟨s2, back2, hs2, hs2l, hback2⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := core.cmp.impls.OrdUsize.min tail.len 80#usize } tail
      (by simp [Slice.length]) as ⟨s3, hs3, hs3l⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3
      (by rw [hs2l, hs3l]) as ⟨s4, hs4⟩
  step with aes_ctr_counter_block_spec n c as ⟨a1, ha1⟩
  step with aesCtr.xor_first5_spec hkey _ _ ha1 _ as ⟨data2, hdata2⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := core.cmp.impls.OrdUsize.min tail.len 80#usize } tail
      (by simp [Slice.length]) as ⟨s7, back7, hs7, hs7l, hback7⟩
  simp only [core.slice.SliceArray.as_flattened]
  have h80 : 80 ≤ Usize.max := by
    rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq]
  simp [h80]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := core.cmp.impls.OrdUsize.min tail.len 80#usize }
      (Slice.from (List.flatMap (fun x => x.val) data2.val) (by simpa using h80))
      (by simp [Slice.length]) as ⟨s10, hs10, hs10l⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s10
      (by rw [hs7l, hs10l]) as ⟨s11, hs11⟩
  have xor5_byte (base : U32) (target : List U8)
      (data src : Std.Array (Std.Array U8 16#usize) 5#usize)
      (hd : ∀ q < 5, loadBytes (getElem! (data.val : List (Std.Array U8 16#usize)) q).val =
        loadBytes (getElem! (src.val : List (Std.Array U8 16#usize)) q).val ^^^ aesEncrypt alg kw
          (reverseBytesQuad32 (inc32 (gcmCounter n base) q)))
      (hsrc : ∀ k < 80, (getElem! (src.val : List (Std.Array U8 16#usize)) (k / 16)).val[k % 16]!.bv = target[k]!.bv) :
      ∀ k < 80, ((data.val : List (Std.Array U8 16#usize)).flatMap
        (fun x : Std.Array U8 16#usize => x.val))[k]!.bv =
        target[k]!.bv ^^^ ksByte alg kw (gcmCounter n base) k := by
    intro k hk
    have hq : k / 16 < 5 := by omega
    have hd' := hd (k / 16) hq
    have hb := congrArg (fun q : BitVec 128 => byte q (k % 16)) hd'
    rw [byte_xor, byte_loadBytes _ (by omega), byte_loadBytes _ (by omega)] at hb
    have yb_get (A : List U8) (j : Nat) (hj : j < A.length) :
        yb A j = A[j]!.bv := by
      rw [yb, List.getElem?_eq_getElem hj, getElem!_pos A j hj]
      rfl
    have hdata : yb ((getElem! (data.val : List (Std.Array U8 16#usize)) (k / 16)).val) (k % 16) =
        (getElem! (data.val : List (Std.Array U8 16#usize)) (k / 16)).val[k % 16]!.bv := by
      apply yb_get
      have hlen := (getElem! (data.val : List (Std.Array U8 16#usize)) (k / 16)).property
      rw [hlen]
      exact Nat.mod_lt _ (by norm_num)
    have hsrc' : yb ((getElem! (src.val : List (Std.Array U8 16#usize)) (k / 16)).val) (k % 16) = target[k]!.bv := by
      rw [yb_get _ _ (by
        rw [(getElem! (src.val : List (Std.Array U8 16#usize)) (k / 16)).property]
        exact Nat.mod_lt _ (by norm_num)), hsrc k hk]
    rw [hdata, hsrc'] at hb
    have hdl : data.val.length = 5 := data.property
    rw [rind.modes.getElem!_flatMap16 _ (by rw [hdl]; omega)]
    rw [hb]
    simpa only [ksByte] using hb <;> omega
  by_cases htail : tail.val.length ≤ 80
  · have hfirst : (core.cmp.impls.OrdUsize.min tail.len 80#usize).val = tail.val.length := by
      rw [core.cmp.impls.OrdUsize.min_val]
      change Nat.min tail.val.length 80 = tail.val.length
      exact Nat.min_eq_left htail
    have hbacklen : (back7 s11).length = tail.length := by
      change (back7 s11).val.length = tail.val.length
      rw [hback7, List.length_setSlice!]
    change (back7 s11).val.length = tail.val.length at hbacklen
    have hnot : ¬ 80 < tail.val.length := by omega
    simp [hfirst, hbacklen, htail, hnot]
    intro i hi
    have hq : i / 16 < 5 := by omega
    have hflatback : (hs1 (back2 s4)).val.flatMap (·.val) = (back2 s4).val := by
      have hback2len : (back2 s4).length = 80 := by
        change (back2 s4).val.length = 80
        rw [hback2, List.length_setSlice!, hlen1]
        simp
      have hcanon := flat_map_chunks16
        ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).to_slice) (back2 s4)
        (by rw [hback2len]; simp)
      let L : List (Std.Array U8 16#usize) := List.mapIdx (fun i a => a.from_slice
          (Slice.from (List.take 16#usize.val (List.drop (i * 16#usize.val) (back2 s4).val)) (by
            rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq])))
          ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).to_slice.val)
      have hback := hfback L (back2 s4) (by simp [L]) hcanon.symm
      rw [hback]
      exact hcanon
    have hdata := hdata2 (i / 16) (by omega)
    have hsl : (hs1 (back2 s4)).val.length = 5 := by
      have hh := congrArg List.length hflatback
      rw [length_flatMap_arrays_local] at hh
      have hbl : (back2 s4).val.length = 80 := by
        rw [hback2, List.length_setSlice!, hlen1]
        simp
      rw [hbl] at hh
      simp [length_flatMap_arrays_local] at hh
      have hh' : 16 * (hs1 (back2 s4)).val.length = 16 * 5 := by simpa using hh
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) hh'
    have hfrom : ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice (hs1 (back2 s4))).val =
        (hs1 (back2 s4)).val := by
      apply Std.Array.from_slice_val
      change (hs1 (back2 s4)).val.length = 5
      exact hsl
    rw [hs11, hback7 s10]
    rw [← List.getElem!_eq_getElem?_getD]
    have hslen : s10.val.length = tail.val.length := by
      simpa [hs10, List.slice, hfirst] using htail
    have hi10 : i < s10.val.length := by
      rw [hslen]
      exact hi
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simpa using hi10,
      hi⟩,
      Nat.sub_zero]
    rw [hs10]
    rw [hfirst]
    simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, hi]
    rw [← List.getElem!_eq_getElem?_getD]
    have hflatlen : (List.flatMap (fun x => x.val) data2.val).length = 80 := by
      rw [length_flatMap_arrays_local]
      simp [data2.property]
    have hfi : i < (List.flatMap (fun x => x.val) data2.val).length := by
      rw [hflatlen]
      omega
    have hfi' : i < 16 * data2.val.length := by
      simpa [length_flatMap_arrays_local] using hfi
    rw [rind.modes.getElem!_flatMap16 _ hfi']
    have hsrcflat : ((hs1 (back2 s4)).val.flatMap
        (fun x : Std.Array U8 16#usize => x.val))[i]!.bv = (tail.val[i]!).bv := by
      rw [hflatback, hback2, hs4, hs3]
      rw [hfirst]
      have hmin : Nat.min tail.val.length 80 = tail.val.length := Nat.min_eq_left htail
      have hs1len : s1.val.length = 80 := by
        rw [hlen1]
        simp [length_flatMap_arrays_local]
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega,
        by simp [List.slice, hmin, hi], by rw [hs1len]; omega⟩, Nat.sub_zero]
      simp [List.getElem!_eq_getElem?_getD, hi]
    have hsrcblock :
        ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice
          (hs1 (back2 s4))).val[i / 16]!.val[i % 16]!.bv = (tail.val[i]!).bv := by
      rw [hfrom]
      have hfm := rind.modes.getElem!_flatMap16 (hs1 (back2 s4)).val
        (by rw [hsl]; omega : i < 16 * (hs1 (back2 s4)).val.length)
      rw [← hfm]
      exact hsrcflat
    have hbyte := congrArg (fun q : BitVec 128 => byte q (i % 16)) hdata
    rw [byte_xor] at hbyte
    rw [byte_loadBytes _ (by omega), byte_loadBytes _ (by omega)] at hbyte
    have yb_get (A : List U8) (k : Nat) (hk : k < A.length) : yb A k = A[k]!.bv := by
      rw [yb, List.getElem?_eq_getElem hk, getElem!_pos A k hk]
      rfl
    have hya : yb (data2.val[i / 16]!.val) (i % 16) =
        (data2.val[i / 16]!.val[i % 16]!).bv := by
      apply yb_get
      change i % 16 < data2.val[i / 16]!.val.length
      rw [data2.val[i / 16]!.property]
      change i % 16 < 16
      omega
    have hyb : yb (((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice
        (hs1 (back2 s4))).val[i / 16]!.val) (i % 16) =
        (((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice
          (hs1 (back2 s4))).val[i / 16]!.val[i % 16]!).bv := by
      apply yb_get
      change i % 16 < ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice
        (hs1 (back2 s4))).val[i / 16]!.val.length
      rw [((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice
        (hs1 (back2 s4))).val[i / 16]!.property]
      change i % 16 < 16
      omega
    rw [hya, hyb] at hbyte
    rw [hsrcblock] at hbyte
    have htailbang : (tail.val[i]!).bv = (tail.val[i]).bv := by
      rw [getElem!_pos _ i hi]
    rw [htailbang] at hbyte
    simpa only [ksByte] using hbyte <;> omega
  · have hfirst : (core.cmp.impls.OrdUsize.min tail.len 80#usize).val = 80 := by
      rw [core.cmp.impls.OrdUsize.min_val]
      change Nat.min tail.val.length 80 = 80
      exact Nat.min_eq_right (by omega)
    have hnot : 80 < tail.val.length := by omega
    have hbacklen : (back7 s11).length = tail.length := by
      change (back7 s11).val.length = tail.val.length
      rw [hback7, List.length_setSlice!]
    change (back7 s11).val.length = tail.val.length at hbacklen
    have hcond : (core.cmp.impls.OrdUsize.min tail.len 80#usize).val < (back7 s11).length := by
      change (core.cmp.impls.OrdUsize.min tail.len 80#usize).val < (back7 s11).val.length
      rw [hfirst, hbacklen]
      exact hnot
    have hcond2 : (tail.val.length < (back7 s11).val.length ∨
        80 < (back7 s11).val.length) := by
      right
      change 80 < (back7 s11).val.length
      simpa only [hbacklen] using hnot
    rw [if_pos hcond2]
    let rest : Usize := core.num.Usize.saturating_sub (back7 s11).len
      (core.cmp.impls.OrdUsize.min tail.len 80#usize)
    have rest_post : rest.val = (back7 s11).val.length -
        (core.cmp.impls.OrdUsize.min tail.len 80#usize).val := by
      rw [show rest = core.num.Usize.saturating_sub (back7 s11).len
        (core.cmp.impls.OrdUsize.min tail.len 80#usize) by rfl]
      rw [usize_saturating_sub_val_local]
      change (back7 s11).val.length -
        (core.cmp.impls.OrdUsize.min tail.len 80#usize).val = _
      rfl
    have rest_post1 : rest.val ≤ (back7 s11).val.length := by
      rw [rest_post]
      omega
    have hrest : rest.val = tail.val.length - 80 := by
      rw [rest_post]
      change (back7 s11).val.length - (core.cmp.impls.OrdUsize.min tail.len 80#usize).val =
        tail.val.length - 80
      rw [hbacklen, hfirst]
    step with as_flattened_mut_back_spec
      ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).to_slice)
      (by rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq])
      as ⟨s12, hs12, hlen12, hfback12⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := rest } s12
      (by
        have ht : tail.val.length < 128 := by simpa [Slice.length] using hshort
        change rest.val ≤ s12.val.length
        rw [hlen12, hrest]
        simp
        omega)
      as ⟨s13, back13, hs13, hs13l, hback13⟩
    step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      { start := core.cmp.impls.OrdUsize.min tail.len 80#usize } (back7 s11)
      (by exact Nat.le_of_lt hcond)
      as ⟨s14, hs14, hs14l⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s13 s14
      (by rw [hs13l, hs14l]; change rest.val = (back7 s11).val.length -
          (core.cmp.impls.OrdUsize.min tail.len 80#usize).val; exact rest_post) as ⟨s15, hs15⟩
    step with aes_ctr_counter_block_spec n (core.num.U32.wrapping_add c 5#u32) as ⟨a3, ha3⟩
    step with aesCtr.xor_first5_spec hkey _ _ ha3 _ as ⟨data5, hdata5⟩
    step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      { start := core.cmp.impls.OrdUsize.min tail.len 80#usize } (back7 s11)
      (by exact Nat.le_of_lt hcond)
      as ⟨s19, back19, hs19, hs19l, hback19⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := rest }
      (Slice.from (List.flatMap (fun x => x.val) data5.val) (by simpa using h80))
      (by
        have hrest80 : rest.val ≤ 80 := by
          rw [hrest]
          have ht : tail.val.length < 128 := by simpa [Slice.length] using hshort
          omega
        simp [Slice.length, Slice.from_val, data5.property, hrest, hrest80]
        omega) as ⟨s22, hs22, hs22l⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s19 s22
      (by rw [hs19l, hs22l]; exact rest_post.symm) as ⟨s23, hs23⟩
    have hback2len : (back2 s4).val.length = 80 := by
      change (back2 s4).val.length = 80
      rw [hback2, List.length_setSlice!, hlen1]
      simp
    have hback2len' : (back2 s4).length = 80 := by simpa using hback2len
    have hcanon1 := flat_map_chunks16
      ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).to_slice) (back2 s4)
      (by rw [hback2len']; rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq])
    let L1 : List (Std.Array U8 16#usize) := List.mapIdx (fun i a => a.from_slice
        (Slice.from (List.take 16#usize.val (List.drop (i * 16#usize.val) (back2 s4).val)) (by
          rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq])))
        ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).to_slice.val)
    have hflat1 : (hs1 (back2 s4)).val.flatMap (·.val) = (back2 s4).val := by
      have hb := hfback L1 (back2 s4) (by simp [L1]) hcanon1.symm
      rw [hb]
      exact hcanon1
    have hsl1 : (hs1 (back2 s4)).val.length = 5 := by
      have hh := congrArg List.length hflat1
      rw [length_flatMap_arrays_local] at hh
      rw [hback2len] at hh
      have hh' : 16 * (hs1 (back2 s4)).val.length = 16 * 5 := by simpa using hh
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) hh'
    have hfrom1 : ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice
        (hs1 (back2 s4))).val = (hs1 (back2 s4)).val := by
      apply Std.Array.from_slice_val
      exact hsl1
    have hs1len : s1.val.length = 80 := by
      rw [hlen1, length_flatMap_arrays_local]
      simp
    have hsrc1 : ∀ k < 80, ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice
        (hs1 (back2 s4))).val[k / 16]!.val[k % 16]!.bv = tail.val[k]!.bv := by
      intro k hk
      rw [hfrom1]
      have hfm := rind.modes.getElem!_flatMap16 (hs1 (back2 s4)).val
        (by rw [hsl1]; omega : k < 16 * (hs1 (back2 s4)).val.length)
      rw [← hfm, hflat1, hback2, hs4, hs3, hfirst]
      have hs3len : (List.slice 0 80 tail.val).length = 80 := by
        simp [List.slice]
        exact Nat.le_of_lt hnot
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hs3len]; omega,
        by rw [hs1len]; omega⟩, Nat.sub_zero]
      simp [List.getElem!_eq_getElem?_getD, hk]
    have hfirst_data := xor5_byte c tail.val data2
      ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice (hs1 (back2 s4)))
      hdata2 hsrc1
    have hs10len : s10.length = 80 := by rw [hs10l, hfirst]
    have hs10len' : s10.val.length = 80 := by simpa using hs10len
    have hfirst_byte : ∀ k < 80, (back7 s11).val[k]!.bv =
        tail.val[k]!.bv ^^^ ksByte alg kw (gcmCounter n c) k := by
      intro k hk
      rw [hs11, hback7 s10]
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hs10len']; omega, by omega⟩,
        Nat.sub_zero]
      rw [hs10, hfirst]
      simpa [List.slice, List.getElem!_eq_getElem?_getD, hk] using hfirst_data k hk
    have hback13len : (back13 s15).val.length = 80 := by
      rw [hback13, List.length_setSlice!, hlen12]
      simp
    have hback13len' : (back13 s15).length = 80 := by simpa using hback13len
    have hcanon2 := flat_map_chunks16
      ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).to_slice) (back13 s15)
      (by rw [hback13len']; rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq])
    let L2 : List (Std.Array U8 16#usize) := List.mapIdx (fun i a => a.from_slice
        (Slice.from (List.take 16#usize.val (List.drop (i * 16#usize.val) (back13 s15).val)) (by
          rcases Usize.bounds_eq with e | e <;> simp [e, U32.max_eq, U64.max_eq])))
        ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).to_slice.val)
    have hflat2 : (hs12 (back13 s15)).val.flatMap (·.val) = (back13 s15).val := by
      have hb := hfback12 L2 (back13 s15) (by simp [L2]) hcanon2.symm
      rw [hb]
      exact hcanon2
    have hsl2 : (hs12 (back13 s15)).val.length = 5 := by
      have hh := congrArg List.length hflat2
      rw [length_flatMap_arrays_local] at hh
      rw [hback13len] at hh
      have hh' : 16 * (hs12 (back13 s15)).val.length = 16 * 5 := by simpa using hh
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) hh'
    have hfrom2 : ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice
        (hs12 (back13 s15))).val = (hs12 (back13 s15)).val := by
      apply Std.Array.from_slice_val
      exact hsl2
    have hsrc2 : ∀ k < 80, ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice
        (hs12 (back13 s15))).val[k / 16]!.val[k % 16]!.bv = (back13 s15).val[k]!.bv := by
      intro k hk
      rw [hfrom2]
      have hfm := rind.modes.getElem!_flatMap16 (hs12 (back13 s15)).val
        (by rw [hsl2]; omega : k < 16 * (hs12 (back13 s15)).val.length)
      rw [← hfm, hflat2]
    have hsecond_data := xor5_byte (core.num.U32.wrapping_add c 5#u32)
      (back13 s15).val data5
      ((Array.repeat 5#usize (Array.repeat 16#usize 0#u8)).from_slice (hs12 (back13 s15)))
      hdata5 hsrc2
    have hrestlen : s23.val.length = tail.val.length - 80 := by
      change s23.val.length = tail.val.length - 80
      change s23.length = tail.length - 80
      rw [hs23, hs22l, hrest]
    have hsecond_byte : ∀ k < rest.val, s23.val[k]!.bv =
        tail.val[80 + k]!.bv ^^^ ksByte alg kw (gcmCounter n c) (80 + k) := by
      intro k hk
      have hrest80 : rest.val < 80 := by
        rw [hrest]
        have ht : tail.val.length < 128 := by simpa [Slice.length] using hshort
        omega
      rw [hs23, hs22]
      have hd := hsecond_data k (by omega)
      have hdata5len : (data5.val.flatMap (·.val)).length = 80 := by
        rw [length_flatMap_arrays_local]
        simp
      rw [Slice.from_val, List.getElem!_slice _ _ _ _
        ⟨by rw [hdata5len]; change rest.val ≤ 80; omega,
          by simpa using hk⟩, Nat.zero_add]
      rw [hd]
      rw [hback13, hs15, hs14]
      simp [List.getElem!_eq_getElem?_getD, hfirst, hbacklen, hk]
      rw [gcmCounter_add, ksByte_inc]
      have hidx : 16 * (5#u32 : U32).val + k = 80 + k := by norm_num
      rw [hidx]
      rw [← List.getElem!_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD]
      have hdrop_len : (List.drop 80 (back7 s11).val).length = rest.val := by
        rw [List.length_drop, hbacklen]
        exact hrest.symm
      have hs12len : s12.val.length = 80 := by
        rw [hlen12, length_flatMap_arrays_local]
        simp
      rw [List.getElem!_setSlice!_middle _ _ _ _
        ⟨by omega, by omega, by rw [hs12len]; omega⟩, Nat.sub_zero]
      simp [List.getElem!_eq_getElem?_getD, hbacklen, hrest, hdrop_len, hk]
      rw [← List.getElem!_eq_getElem?_getD, ← List.getElem!_eq_getElem?_getD]
      rw [hback7, List.getElem!_setSlice!_suffix _ _ _ _ (by
        simp only [Nat.zero_add]
        rw [hs11, hs10len']
        omega)]
    have hs23len : s23.length = tail.length - 80 := by simpa using hrestlen
    have hs23len' : s23.val.length = tail.val.length - 80 := by simpa using hrestlen
    constructor
    · change (back19 s23).val.length = tail.val.length
      rw [hback19, List.length_setSlice!]
      exact hbacklen
    · intro i hi
      rw [hback19, hfirst]
      rw [← List.getElem!_eq_getElem?_getD]
      by_cases hsmall : i < 80
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hfirst_byte i hsmall
      · have houtidx : ((back7 s11).val.setSlice! 80 s23.val)[i]! = s23.val[i - 80]! := by
          rw [List.getElem!_setSlice!_middle (back7 s11).val s23.val 80 i
            ⟨by omega, by rw [hs23len']; omega, by rw [hbacklen]; exact hi⟩]
        rw [houtidx]
        have hk : i - 80 < rest.val := by rw [hrest, hbacklen, hfirst] at * <;> omega
        rw [hsecond_byte (i - 80) hk]
        rw [show 80 + (i - 80) = i by omega]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]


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
