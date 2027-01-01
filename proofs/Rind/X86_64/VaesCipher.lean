module
public import Rind.AesModesBytes
public import Rind.X86_64.AesGcmClmul
public import Rind.X86_64.VaesKey
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# `VaesKernel::cipher` around the update kernels

`cipher` gives a kernel the whole blocks (AVX2) or the whole buffer (AVX-512),
with the counter after J0 and the GHASH accumulator, then ciphers and hashes
what an AVX2 kernel leaves of a last block. `vaes_cipher_of_bulk` proves that
GCTR and GHASH from `VaesBulkSpec`, the kernel call's own contract, which
`Rind.X86_64.VaesUpdate` proves.
-/

namespace rind.x86_64
open rind.x86_64.aes

open low.x86_64.aes_gcm_vaes

private theorem from_be_bytes128 (a : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).val = ofBe (bvs a.val) := by
  unfold core.num.U128.from_be_bytes
  simp only [UScalar.val, BitVec.toNat_cast]
  exact toNat_fromBEBytes _

private theorem from_be_bytes32 (a : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = ofBe (bvs a.val) := by
  unfold core.num.U32.from_be_bytes
  simp only [UScalar.val, BitVec.toNat_cast]
  exact toNat_fromBEBytes _

private theorem bvs_append (a b : List U8) : bvs (a ++ b) = bvs a ++ bvs b := List.map_append

private theorem inc32_mod (q : Quad32) (n : Nat) : inc32 q (n % 2 ^ 32) = inc32 q n := by
  unfold inc32
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp

/-- A block's last four bytes, read as a big-endian word, are its low 32 bits. -/
private theorem counter_word (b : Std.Array U8 16#usize) (w : Std.Array U8 4#usize) (h : b.val.drop 12 = w.val) :
    (core.num.U32.from_be_bytes w).bv = (blockBE b.val).extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  have whole : (blockBE b.val).toNat = ofBe (bvs b.val) := by
    rw [← from_be_blockBE b]
    exact from_be_bytes128 b
  have split : bvs b.val = bvs (b.val.take 12) ++ bvs w.val := by
    rw [← h, ← bvs_append, List.take_append_drop]
  have small := ofBe_lt (bvs w.val)
  have left : (core.num.U32.from_be_bytes w).bv.toNat = ofBe (bvs w.val) := from_be_bytes32 w
  have four : (bvs w.val).length = 4 := by simp [bvs]
  rw [four] at small
  rw [left, BitVec.extractLsb'_toNat, whole, split, ofBe_append, four, Nat.shiftRight_zero,
    show (256 ^ 4 : Nat) = 2 ^ 32 by norm_num, Nat.mul_add_mod_of_lt (by simpa using small)]

private theorem replace_low (q : BitVec 128) (low : BitVec 32) :
    q >>> 32 <<< 32 ||| low.setWidth 128 = q.extractLsb' 32 96 ++ low := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show i - 32 < 96 by omega, show 32 + (i - 32) = i by omega,
      BitVec.getLsbD_of_ge low i (by omega)]

private theorem word_ofNat (n : U32) : n.bv = BitVec.ofNat 32 n.val := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt n.bv.isLt).symm

/-- `add_to_counter` adds to a block's big-endian counter, modulo `2 ^ 32`. -/
theorem add_to_counter_spec (b : Std.Array U8 16#usize) (n : U32) :
    add_to_counter b n ⦃ r => blockBE r.val = inc32 (blockBE b.val) n.val ⦄ := by
  have size : b.val.length = 16 := by simp
  unfold add_to_counter
  step as ⟨b15, h15⟩
  step as ⟨b14, h14⟩
  step as ⟨b13, h13⟩
  step as ⟨b12, h12⟩
  have last := counter_word b (Std.Array.make 4#usize [b12, b13, b14, b15]) (by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have : i < 4 := by simpa using h2
    interval_cases i <;> simp [*])
  generalize Std.Array.make 4#usize [b12, b13, b14, b15] = w at last ⊢
  clear h12 h13 h14 h15
  simp only [lift, bind_ok]
  step as ⟨high, hhigh, _⟩
  step as ⟨rest, hrest, _⟩
  simp only [one_store_eq, WP.spec_ok, blockBE_to_be]
  have top : rest.bv = blockBE b.val >>> 32 <<< 32 := by
    apply BitVec.eq_of_toNat_eq
    have whole : (core.num.U128.from_be_bytes b).val = (blockBE b.val).toNat :=
      congrArg BitVec.toNat (from_be_blockBE b)
    have size : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, ← whole, ← hhigh, ← size]
    exact hrest
  have low : (core.num.U32.wrapping_add (core.num.U32.from_be_bytes w) n).bv =
      (blockBE b.val).extractLsb' 0 32 + BitVec.ofNat 32 n.val := by
    rw [core.num.U32.wrapping_add_bv_eq, last, word_ofNat n]
  refine Eq.trans ?_ (replace_low (blockBE b.val) _)
  exact congrArg₂ (· ||| ·) top (congrArg (BitVec.setWidth 128) low)

/-- The bytes of a message that `kernel` ciphers itself: whole blocks with
AVX2, every byte with AVX-512. -/
def low.x86_64.aes_gcm_vaes.VaesKernel.bulkLen (kernel : VaesKernel) (len : Nat) : Nat :=
  match kernel.width with
  | .Avx2 _ => 16 * (len / 16)
  | .Avx512 _ => len

/-- The update kernel that `cipher` calls. -/
def low.x86_64.aes_gcm_vaes.VaesKernel.update (ENC : Bool) (kernel : VaesKernel)
    (hk : low.x86_64.aes.HwKey) (bulk : Slice U8) (state : State) : Result (Slice U8 × State) :=
  match kernel.width with
  | .Avx2 _ => if ENC then update_enc_avx2 bulk hk state kernel.htable else update_dec_avx2 bulk hk state kernel.htable
  | .Avx512 _ =>
    if ENC then update_enc_avx512 bulk hk state kernel.htable else update_dec_avx512 bulk hk state kernel.htable

/-- The two blocks the kernels keep their state in, as memory holds them. -/
def vaesUpdate.stateOf (counter xi : BitVec 128) : State :=
  Std.Array.make 2#usize [storeBytes counter, storeBytes xi]

open vaesUpdate (stateOf)

/-- Contract of the kernel's call: it ciphers what it takes from the counter
after J0, hashes the ciphertext, and leaves the counter block in place. -/
def VaesBulkSpec (ENC : Bool) (kernel : VaesKernel) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (j0 : Quad32) (inout : Slice U8) : Prop :=
  ∀ (c : Quad32) (bulk : Slice U8), bulk.val = inout.val.take (kernel.bulkLen inout.length) → bulk.val ≠ [] →
    kernel.update ENC hk bulk (stateOf (reverseBytesQuad32 (inc32 j0 1)) (reverseBytesQuad32 c)) ⦃ r =>
      ∃ cur, r.2 = stateOf (reverseBytesQuad32 (inc32 j0 1)) (reverseBytesQuad32 cur) ∧
        bvs r.1.val = gctrEncrypt (inc32 j0 1) (bvs bulk.val) alg kw ∧
        toPoly cur = ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (toPoly c)
          ((padBlocks (if ENC then r.1.val else bulk.val)).map toPoly) ⦄

/-- A partial block XORed with the keystream's first bytes, as `cipher` does it. -/
private theorem partial_spec (rest : Slice U8) (short : rest.length < 16) (alg : Algorithm) (kw : List (BitVec 32))
    (icb : Quad32) (ks : Std.Array U8 16#usize) (hks : loadBytes ks.val = aesEncrypt alg kw (reverseBytesQuad32 icb)) :
    (do
      let a ← low.x86_64.ghash.load_partial rest
      low.x86_64.ghash.store_partial rest
        (core.num.U128.to_le_bytes (core.num.U128.from_le_bytes a ^^^ core.num.U128.from_le_bytes ks))) ⦃ out =>
      bvs out.val = gctrEncrypt icb (bvs rest.val) alg kw ⦄ := by
  apply WP.spec_bind (load_partial_bits rest short)
  intro a ha
  apply WP.spec_mono (store_partial_bits rest _ short)
  rintro out ⟨len, bits⟩
  have xored : (core.num.U128.from_le_bytes a ^^^ core.num.U128.from_le_bytes ks).bv =
      loadBytes a.val ^^^ aesEncrypt alg kw (reverseBytesQuad32 icb) := by
    rw [← hks, ← from_le_bytes_bv, ← from_le_bytes_bv]
    rfl
  rw [to_le_bytes_eq, load_store] at bits
  have bits (i : Nat) (hi : i < rest.length) (j : Nat) (hj : j < 8) := (bits i hi j hj).trans
    (congrArg (BitVec.getLsbD · (8 * i + j)) xored)
  simp only [Slice.length] at len short bits
  refine eq_gctr _ _ _ _ _ (by simp [bvs, len]) fun j hj => ?_
  have hj : j < rest.val.length := by simpa [bvs] using hj
  have get (l : List U8) : (bvs l)[j]! = (l[j]!).bv := by
    simp only [bvs, List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases l[j]? <;> rfl
  rw [get, get, ksByte, show j / 16 = 0 by omega, show j % 16 = j by omega, inc32_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [bits j hj k hk, BitVec.getLsbD_xor, ha _ (by omega), BitVec.getLsbD_xor, getLsbD_byte _ _ hk, bit,
    show (8 * j + k) / 8 = j by omega, show (8 * j + k) % 8 = k by omega]

/-- `cipher` is GCTR and GHASH over the whole message, given its kernel's contract. -/
theorem vaes_cipher_of_bulk (ENC : Bool) (kernel : VaesKernel)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (table : low.x86_64.ghash.GhashTable) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (inout : Slice U8)
    (hbulk : VaesBulkSpec ENC kernel hk alg kw j0 inout)
    (hadd : Hashes (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) table) :
    VaesCipherSpec ENC kernel hk alg kw table j0 y0 inout := by
  intro g hg small
  obtain ⟨tb, cur⟩ := g
  simp only at hg
  subst hg
  have j0BE : blockBE y0.val = j0 := by rw [blockBE, hy, reverseBytesQuad32_involutive]
  have load (b : Std.Array U8 16#usize) (q : Quad32) (h : blockBE b.val = q) : b = storeBytes (reverseBytesQuad32 q) := by
    rw [← h, rev_blockBE]
    exact (store_decode b).symm
  have fits : kernel.bulkLen inout.length ≤ inout.length := by
    unfold VaesKernel.bulkLen
    split <;> omega
  have select : ∃ n : Usize, n.val = kernel.bulkLen inout.length ∧
      (match kernel.width with
        | .Avx2 _ => do
          let i1 ← lift (~~~15#usize)
          let bulk ← lift (Slice.len inout &&& i1)
          ok (kernel.width, bulk)
        | .Avx512 _ => ok (kernel.width, Slice.len inout)) = ok (kernel.width, n) := by
    unfold VaesKernel.bulkLen
    cases kernel.width with
    | Avx2 t => exact ⟨_, by rw [and_not15_val, Slice.len_val], by simp only [lift, bind_ok]⟩
    | Avx512 t => exact ⟨_, Slice.len_val _, rfl⟩
  obtain ⟨n, hn, select⟩ := select
  unfold VaesKernel.cipher
  apply WP.spec_bind (Pₘ := fun r => r = (kernel.width, n))
  · exact (congrArg (fun m => m ⦃ r => r = (kernel.width, n) ⦄) select).mpr ((WP.spec_ok _).2 rfl)
  rintro _ rfl
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (core.slice.Slice.split_at_mut.spec inout n (by rw [hn]; exact fits))
  rintro ⟨⟨bulk, rest⟩, back⟩ ⟨bulkLen, restLen, bulkIs, restIs, back_spec⟩
  simp only at bulkLen restLen bulkIs restIs back_spec ⊢
  rw [hn] at bulkIs restIs bulkLen restLen back_spec
  have short : rest.length < 16 := by
    rw [restLen, VaesKernel.bulkLen]
    split <;> omega
  have align : rest.val ≠ [] → bulk.length % 16 = 0 := by
    intro some
    have pos : 0 < rest.length := List.length_pos_iff.mpr some
    rw [restLen] at pos
    rw [bulkLen]
    unfold VaesKernel.bulkLen at pos ⊢
    revert pos
    split <;> omega
  have whole : inout.val = bulk.val ++ rest.val := by rw [bulkIs, restIs, List.take_append_drop]
  apply WP.spec_bind (add_to_counter_spec y0 1#u32)
  intro a ha
  rw [j0BE, show (1#u32).val = 1 from rfl] at ha
  have empty_eq (s : Slice U8) : core.slice.Slice.is_empty s = ok (decide (s.val = [])) := by
    simp [core.slice.Slice.is_empty, Slice.length]
  rw [empty_eq, bind_ok]
  apply WP.spec_bind (Pₘ := fun r => r.2.1.length = bulk.length ∧
    r.2.2.val[0]! = a ∧ bvs r.2.1.val = gctrEncrypt (inc32 j0 1) (bvs bulk.val) alg kw ∧
    toPoly (blockBE r.1.val) = ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (toPoly (blockBE cur.val))
      ((padBlocks (if ENC then r.2.1.val else bulk.val)).map toPoly))
  · by_cases none : bulk.val = []
    · simp only [none, decide_true, ↓reduceIte, WP.spec_ok]
      refine ⟨trivial, by simp, ?_, ?_⟩
      · simp [none, bvs, gctrEncrypt, leSeqQuad32ToBytes, gctrEncryptRecursive, leBytesToSeqQuad32_eq, chunksOf_of_lt]
      · simp [none, padBlocks_nil, ghashPoly_nil]
    · have state : (Std.Array.make 2#usize [a, cur] : State) =
          stateOf (reverseBytesQuad32 (inc32 j0 1)) (reverseBytesQuad32 (blockBE cur.val)) := by
        rw [stateOf, ← load a _ ha, ← load cur _ rfl]
      have run := hbulk (blockBE cur.val) bulk bulkIs none
      simp only [VaesKernel.update] at run
      simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte, state]
      apply WP.spec_bind run
      rintro ⟨out, st⟩ ⟨c, rfl, hout, hhash⟩
      simp only at hout hhash ⊢
      have len : out.length = bulk.length := by
        simpa only [bvs, List.length_map, length_gctrEncrypt] using congrArg List.length hout
      step as ⟨x, hx⟩
      have hx : x = storeBytes (reverseBytesQuad32 c) := by simpa [stateOf] using hx
      refine ⟨len, by simp [stateOf, ← load a _ ha], hout, ?_⟩
      rw [hx, blockBE_store, reverseBytesQuad32_involutive]
      exact hhash
  rintro ⟨xi, out, st⟩ ⟨outLen, hst, hout, hhash⟩
  simp only at outLen hst hout hhash
  simp only [uncurry_apply_pair, empty_eq, bind_ok]
  by_cases none : rest.val = []
  · simp only [none, decide_true, ↓reduceIte, WP.spec_ok]
    have joined := (back_spec out rest (by rw [outLen, bulkLen]) restLen).1
    rw [none, List.append_nil] at joined whole
    refine ⟨trivial, ?_, ?_⟩
    · rw [joined, whole]; exact hout
    · rw [joined, whole]; exact hhash
  have align := align none
  simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨ivec, hivec⟩
  have hivec : ivec = a := by rw [← hst, hivec]; simp
  subst hivec
  step as ⟨i, hi⟩
  simp only [lift, bind_ok]
  apply WP.spec_bind (add_to_counter_spec ivec _)
  intro ctr hctr
  have hctr : blockBE ctr.val = inc32 (inc32 j0 1) (bulk.length / 16) := by
    rw [hctr, ha, UScalar.cast_val_eq, hi, Slice.len_val, outLen]
    exact inc32_mod _ _
  rw [hwkey_encrypt_block hk alg kw hkey, bind_ok]
  have pad := partial_spec rest short alg kw (inc32 (inc32 j0 1) (bulk.length / 16))
    (storeBytes (aesEncrypt alg kw (loadBytes ctr.val))) (by rw [load_store, ← rev_blockBE, hctr])
  have text (p : Slice U8) (h : bvs p.val = gctrEncrypt (inc32 (inc32 j0 1) (bulk.length / 16)) (bvs rest.val) alg kw) :
      p.length = rest.length ∧ (back (out, p)).val = out.val ++ p.val ∧
      bvs (back (out, p)).val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw := by
    have len : p.length = rest.length := by
      simpa only [bvs, List.length_map, length_gctrEncrypt] using congrArg List.length h
    have joined := (back_spec out p (by rw [outLen, bulkLen]) (by rw [len, restLen])).1
    refine ⟨len, joined, ?_⟩
    have size : (bvs bulk.val).length = bulk.length := List.length_map _
    rw [joined, whole, bvs_append, bvs_append, hout, h,
      gctr_at_block_boundary _ _ _ _ _ (by rw [size]; exact align), size]
  have join (x y : List U8) (hx : x.length = bulk.length) :
      ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0)))
        (ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (toPoly (blockBE cur.val)) ((padBlocks x).map toPoly))
        ((padBlocks y).map toPoly) =
      ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (toPoly (blockBE cur.val))
        ((padBlocks (x ++ y)).map toPoly) := by
    rw [← ghashPoly_append, ← List.map_append, ← padBlocks_append _ _ (by rw [hx]; exact align)]
  cases ENC
  · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc] at hhash ⊢
    apply WP.spec_bind (hadd.add ⟨tb, xi⟩ rfl rest (by omega))
    rintro ⟨tb', acc⟩ ⟨ht, hacc⟩
    simp only at ht
    subst ht
    suffices h : (do
        let p ← (do
          let a ← low.x86_64.ghash.load_partial rest
          low.x86_64.ghash.store_partial rest (core.num.U128.to_le_bytes (core.num.U128.from_le_bytes a ^^^
            core.num.U128.from_le_bytes (storeBytes (aesEncrypt alg kw (loadBytes ctr.val))))))
        ok ((⟨tb', acc⟩ : low.x86_64.ghash.Ghash), back (out, p))) ⦃ _ ⦄ by
      simpa only [Std.bind_assoc, bind_ok, uncurry_apply_pair] using h
    apply WP.spec_bind pad
    intro p hp
    obtain ⟨-, -, cipher⟩ := text p hp
    refine (WP.spec_ok _).2 ⟨rfl, cipher, ?_⟩
    rw [hacc, low.x86_64.ghash.Ghash.poly, hhash, join _ _ rfl, ← whole]
    rfl
  · simp only [↓reduceIte] at hhash ⊢
    suffices h : (do
        let p ← (do
          let a ← low.x86_64.ghash.load_partial rest
          low.x86_64.ghash.store_partial rest (core.num.U128.to_le_bytes (core.num.U128.from_le_bytes a ^^^
            core.num.U128.from_le_bytes (storeBytes (aesEncrypt alg kw (loadBytes ctr.val))))))
        let g ← low.x86_64.ghash.Ghash.add ⟨tb, xi⟩ p
        ok (g, back (out, p))) ⦃ _ ⦄ by
      simpa only [Std.bind_assoc, bind_ok, uncurry_apply_pair] using h
    apply WP.spec_bind pad
    intro p hp
    obtain ⟨len, joined, cipher⟩ := text p hp
    apply WP.spec_bind (hadd.add ⟨tb, xi⟩ rfl p (by omega))
    rintro g' ⟨ht, hacc⟩
    refine (WP.spec_ok _).2 ⟨ht, cipher, ?_⟩
    rw [hacc, low.x86_64.ghash.Ghash.poly, hhash, join _ _ outLen, ← joined]
    rfl

end rind.x86_64
