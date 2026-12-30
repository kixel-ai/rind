module
public import Rind.X86_64.AesGcmAvx512
public import Rind.X86_64.AesKw
public import Rind.X86_64.VaesKey
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.x86_64
open rind.x86_64.aes

open low.x86_64.aes_gcm_vaes

private theorem tail_spec (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (icb : Quad32) (rest : List U8) (hr : rest.length ≤ 16) :
    ∃ out, VaesKernel.tail hk (reverseBytesQuad32 icb) rest = ok out ∧
      bvs out = gctrEncrypt icb (bvs rest) alg kw := by
  let mask := aesEncrypt alg kw (reverseBytesQuad32 icb)
  let bytes := low.x86_64.aes_gcm.bytes mask
  let out := rest.zipWith (fun (b k : U8) => (⟨b.bv ^^^ k.bv⟩ : U8)) bytes
  have hbytes : bytes.length = 16 := (storeBytes mask).property
  have hl : out.length = rest.length := by simp [out, hbytes, Nat.min_eq_left hr]
  refine ⟨out, ?_, ?_⟩
  · unfold VaesKernel.tail
    obtain ⟨⟨first, rounds, last⟩, eq⟩ : ∃ ks, hk.splitKeys = ks := ⟨_, rfl⟩
    have enc := encrypt_eq hk alg kw hkey (reverseBytesQuad32 icb)
    rw [eq] at enc
    simp only [readKeys_eq, eq, uncurry_apply_pair, enc, bind_ok]
    rfl
  · apply eq_gctr
    · simpa [bvs] using hl
    · intro j hj
      have hrest : j < rest.length := by simpa [bvs] using hj
      have h16 : j < 16 := by omega
      have hmask : (bvs bytes)[j]! = byte mask j := by
        rw [show bvs bytes = leQuad32ToBytes mask by exact bytes_bv _, leQuad32ToBytes_getElem! _ h16]
      have hmb : bytes[j].bv = byte mask j := by
        rw [getElem!_pos _ _ (by simp [bvs, hbytes, h16]), List.getElem_map] at hmask
        exact hmask
      simp only [ksByte, show j / 16 = 0 by omega, show j % 16 = j by omega, inc32_zero]
      rw [getElem!_pos (bvs out) j (by simpa [bvs, hl] using hrest), getElem!_pos (bvs rest) j hj]
      simp only [bvs, List.getElem_map, out, List.getElem_zipWith]
      change rest[j].bv ^^^ bytes[j].bv = rest[j].bv ^^^ byte mask j
      rw [hmb]

/-- Contract of the naked call, in the representation passed by the Rust
wrapper. The counter block stays in place across the call. -/
def VaesBulkSpec (ENC : Bool) (kernel : VaesKernel) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (j0 : Quad32) (inout : Slice U8) : Prop :=
  let bulk := inout.val.take (kernel.bulkLen inout.length)
  ∀ c : Quad32, bulk ≠ [] → ∃ cur head,
    kernel.update ENC hk (reverseBytesQuad32 (inc32 j0 1)) (reverseBytesQuad32 c) bulk =
      ok (reverseBytesQuad32 (inc32 j0 1), reverseBytesQuad32 cur, head) ∧
    bvs head = gctrEncrypt (inc32 j0 1) (bvs bulk) alg kw ∧
    toPoly cur = ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (toPoly c)
      ((padBlocks (if ENC then head else bulk)).map toPoly)

/-- The Rust wrapper preserves GCTR and GHASH across the AVX2 whole-block
split, including empty input. AVX-512 hashes and ciphers the whole buffer
inside the naked update. -/
theorem vaes_cipher_of_bulk (ENC : Bool) (kernel : VaesKernel)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (table : low.x86_64.ghash.GhashTable) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (inout : Slice U8)
    (hbulk : VaesBulkSpec ENC kernel hk alg kw j0 inout)
    (hadd : Hashes (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) table) :
    VaesCipherSpec ENC kernel hk alg kw table j0 y0 inout := by
  intro g hg small
  let c := blockBE g.current.val
  let n := kernel.bulkLen inout.length
  let bulk := inout.val.take n
  let rest := inout.val.drop n
  let icb := inc32 j0 1
  let ctr := reverseBytesQuad32 icb
  let H := polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))
  have htake : bulk ++ rest = inout.val := List.take_append_drop _ _
  have hlen : bulk.length + rest.length = inout.length := by rw [← List.length_append, htake]
  have hrest : rest.length < 16 := by
    simp only [rest, List.length_drop, n, VaesKernel.bulkLen]
    cases kernel.width <;> simp
    omega
  have halign : rest ≠ [] → bulk.length % 16 = 0 := by
    intro hr
    cases hw : kernel.width
    · have hn : n = 16 * (inout.length / 16) := by simp [n, VaesKernel.bulkLen, hw]
      have hle : n ≤ inout.val.length := by rw [hn]; change 16 * (inout.length / 16) ≤ inout.length; omega
      rw [show bulk.length = min n inout.val.length from List.length_take, Nat.min_eq_left hle, hn]
      omega
    · have hn : n = inout.length := by simp [n, VaesKernel.bulkLen, hw]
      exact (hr (List.drop_eq_nil_iff.mpr hn.ge)).elim
  have hctr : addToCounter (loadBytes y0.val) 1 = ctr := by
    rw [addToCounter, hy, reverseBytesQuad32_involutive]
  have step : ∃ cur head,
      (if bulk.isEmpty then ok (ctr, reverseBytesQuad32 c, []) else
        kernel.update ENC hk ctr (reverseBytesQuad32 c) bulk) =
        ok (ctr, reverseBytesQuad32 cur, head) ∧
      bvs head = gctrEncrypt icb (bvs bulk) alg kw ∧
      toPoly cur = ghashPoly H (toPoly c) ((padBlocks (if ENC then head else bulk)).map toPoly) := by
    by_cases h : bulk = []
    · refine ⟨c, [], ?_, ?_, ?_⟩
      · simp [h]
      · simp [h, bvs, gctrEncrypt, leSeqQuad32ToBytes, gctrEncryptRecursive,
          leBytesToSeqQuad32_eq, chunksOf_of_lt]
      · simp [h, padBlocks_nil, ghashPoly_nil]
    · have he : bulk.isEmpty = false := List.isEmpty_eq_false_iff.mpr h
      simpa only [he, Bool.false_eq_true, ite_false] using hbulk c h
  obtain ⟨cur, head, hb, hhead, hhash⟩ := step
  have hhl : head.length = bulk.length := by
    simpa only [bvs, List.length_map, length_gctrEncrypt] using congrArg List.length hhead
  have headHash : (if ENC then head else bulk).length = bulk.length := by cases ENC <;> simp [hhl]
  have hbody : VaesKernel.cipher ENC kernel hk y0 g inout = (do
      let ctr := addToCounter (loadBytes y0.val) 1
      let updated : Result (BitVec 128 × BitVec 128 × List U8) :=
        if bulk.isEmpty then ok (ctr, loadBytes g.current.val, []) else
          kernel.update ENC hk ctr (loadBytes g.current.val) bulk
      let (ivec, xi, head) ← updated
      let g : low.x86_64.ghash.Ghash := ⟨g.table, storeBytes xi⟩
      let finished : Result (low.x86_64.ghash.Ghash × List U8) := if rest.isEmpty then ok (g, head) else do
        let suffix ← VaesKernel.tail hk (addToCounter ivec (bulk.length / 16)) rest
        let next ← g.addBytes (if ENC then suffix else rest)
        ok (next, head ++ suffix)
      let (final, out) ← finished
      if h : out.length ≤ Usize.max then ok (final, Slice.from out h) else fail .panic) := rfl
  rw [hbody]
  dsimp only
  rw [hctr, ← rev_blockBE g.current.val, hb, bind_ok]
  simp only [uncurry_apply_pair]
  have state : low.x86_64.ghash.Ghash.poly ⟨g.table, storeBytes (reverseBytesQuad32 cur)⟩ = toPoly cur := by
    rw [low.x86_64.ghash.Ghash.poly, blockBE_store, reverseBytesQuad32_involutive]
  by_cases hempty : rest = []
  · rw [hempty, List.append_nil] at htake
    have hbound : head.length ≤ Usize.max := by
      rw [hhl, htake]; exact inout.property
    simp only [hempty, List.isEmpty_nil, ite_true, bind_ok, uncurry_apply_pair, dite_eq_left hbound, WP.spec_ok]
    refine ⟨hg, ?_, ?_⟩
    · rw [Slice.from_val, ← htake]; exact hhead
    · rw [Slice.from_val, ← htake, state]; exact hhash
  · have hne : rest.isEmpty = false := List.isEmpty_eq_false_iff.mpr hempty
    have ht : addToCounter ctr (bulk.length / 16) = reverseBytesQuad32 (inc32 icb (bulk.length / 16)) := by
      simp only [addToCounter, ctr, reverseBytesQuad32_involutive]
    obtain ⟨restOut, hr, hro⟩ := tail_spec hk alg kw hkey (inc32 icb (bulk.length / 16)) rest (by omega)
    have hrl : restOut.length = rest.length := by
      simpa only [bvs, List.length_map, length_gctrEncrypt] using congrArg List.length hro
    have hbound : (head ++ restOut).length ≤ Usize.max := by
      rw [List.length_append, hhl, hrl, hlen]
      exact inout.property
    have tailHash : (if ENC then restOut else rest).length = rest.length := by cases ENC <;> simp [hrl]
    have fits := inout.property
    simp only [Slice.length] at hlen small
    simp only [hne, Bool.false_eq_true, ite_false, ht, hr, bind_ok, Std.bind_assoc]
    apply WP.spec_bind (hadd.addBytes ⟨g.table, storeBytes (reverseBytesQuad32 cur)⟩ hg
      (if ENC then restOut else rest) (by omega) (by omega))
    rintro next ⟨hnt, hcur⟩
    simp only [bind_ok, uncurry_apply_pair, dite_eq_left hbound, WP.spec_ok]
    refine ⟨hnt, ?_, ?_⟩
    · rw [Slice.from_val]
      have hmap : (bulk.map fun b : U8 => b.bv).length = bulk.length := List.length_map _
      simp only [bvs, List.map_append] at hhead hro ⊢
      rw [hhead, hro, ← hmap,
        ← gctr_at_block_boundary _ _ _ _ _ (by simpa using halign hempty), ← List.map_append, htake]
    · rw [Slice.from_val]
      change next.poly = ghashPoly H (toPoly c)
        ((padBlocks (if ENC then head ++ restOut else inout.val)).map toPoly)
      rw [hcur, state, hhash, ← ghashPoly_append, ← List.map_append,
        ← padBlocks_append _ _ (by rw [headHash]; exact halign hempty)]
      congr 3
      cases ENC
      · exact htake
      · rfl

end rind.x86_64
