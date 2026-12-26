module
public import Rind.Slice
public import Rind.GcmSlices
public import Rind.X86_64.AesCtrBridge
public import Rind.X86_64.GhashDispatch
public import Rind.X86_64.AesGcm
public import Rind.GcmSpec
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
  apply WP.spec_bind (apply_by8_spec hkey n1 _ inout)
  intro out hout
  rw [gcmCounter_add, gcmCounter_split y0 j0 hy n1 (hn1.trans hn) a1 (ha1.trans hc),
    show (1#u32 : U32).val = 1 from rfl] at hout
  have hlen : out.length = inout.length := by
    have := congrArg List.length hout
    rw [bvs_length, length_gctrEncrypt, bvs_length] at this
    exact this
  cases ENC
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok] at h2 ⊢
    refine ⟨t2, hout, ?_⟩
    rw [h2, h1, List.map_append, ghashPoly_append]
  · simp only [ite_true] at h2 ⊢
    apply WP.spec_bind (hg.add ⟨gt, cur⟩ t2 out (by omega))
    rintro g3 ⟨t3, h3⟩
    refine (WP.spec_ok _).2 ⟨t3, hout, ?_⟩
    rw [h3, h2, h1, ghashPoly_nil, List.map_append, ghashPoly_append]

end rind.x86_64
