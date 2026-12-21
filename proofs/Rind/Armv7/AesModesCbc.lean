module
public import Rind.Armv7.AesModes
public import Rind.Armv7.AesNohwCbc
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# ARMv7 AES-CBC on every tier

The backend CBC dispatcher on whole blocks, over the crypto extension, NEON,
and the bitsliced Rust whose iterator loops Rind.Armv7.AesNohwCbc proves in
the Armv7.Cbc translation family, which translates the CBC path with those
loops modelled.
-/

namespace rind.armv7
open rind.armv7.aes rind.armv7.cbc

open low.arm.aes (AesKey AesDecKey)

private theorem bytes_of_load (b : Std.Array U8 16#usize) :
    leQuad32ToBytes (loadBytes b.val) = bvs b.val := by
  exact leQuad32ToBytes_leBytesToQuad32 _ (by simp)


/-- `xor16` XORs two blocks. -/
theorem xor16_spec (a b : Std.Array U8 16#usize) :
    rind.armv7.cbc.low.arm.vpaes_armv7.xor16 a b ⦃ r => loadBytes r.val = loadBytes a.val ^^^ loadBytes b.val ⦄ := by
  unfold rind.armv7.cbc.low.arm.vpaes_armv7.xor16
  simp only [lift, bind_ok, WP.spec_ok]
  have hx : U128.bv (core.num.U128.from_be_bytes a ^^^ core.num.U128.from_be_bytes b) =
      U128.bv (core.num.U128.from_be_bytes a) ^^^ U128.bv (core.num.U128.from_be_bytes b) := rfl
  rw [← blockQ_load, blockQ_to_be, hx, from_be_blockBE, from_be_blockBE, blockBE_blockQ,
    blockBE_blockQ, ← rind.s2n.rev_xor, reverseBytesQuad32_involutive, blockQ_load, blockQ_load]

/-- CBC's ciphertext block `j` of the blocks `bs` under the block cipher `E`,
chained from `V`. -/
def cbcOut (E : Quad32 → Quad32) (V : Quad32) (bs : List (Std.Array U8 16#usize)) : Nat → Quad32
  | 0 => E (loadBytes bs[0]!.val ^^^ V)
  | j + 1 => E (loadBytes bs[j + 1]!.val ^^^ cbcOut E V bs j)

/-- Both CBC loops return an iterator whose back function writes the
processed prefix and preserves the untouched suffix. The chain is the
previous output on encryption and the previous input on decryption. -/
def CbcInv (out prev : Nat → Quad32) (a : Slice (Std.Array U8 16#usize))
    (it : core.slice.iter.IterMut (Std.Array U8 16#usize))
    (back : core.slice.iter.IterMut (Std.Array U8 16#usize) → core.slice.iter.IterMut (Std.Array U8 16#usize))
    (chain : Std.Array U8 16#usize) : Prop :=
  it.slice = a ∧ it.i ≤ a.length ∧
  loadBytes chain.val = prev it.i ∧
  ∀ it' : core.slice.iter.IterMut (Std.Array U8 16#usize), it'.slice.length = a.length →
    (back it').slice.length = a.length ∧
    (∀ j < it.i, loadBytes (back it').slice.val[j]!.val = out j) ∧
    (∀ j, it.i ≤ j → j < a.length → (back it').slice.val[j]! = it'.slice.val[j]!)

theorem neon_cbc_encrypt_loop_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonKey)
    (hk : NeonKeyed alg kw k) (V : Quad32) (a : Slice (Std.Array U8 16#usize))
    (it : core.slice.iter.IterMut (Std.Array U8 16#usize))
    (back : core.slice.iter.IterMut (Std.Array U8 16#usize) → core.slice.iter.IterMut (Std.Array U8 16#usize))
    (chain : Std.Array U8 16#usize) (hinv : CbcInv (cbcOut (aesEncrypt alg kw) V a.val)
      (fun i => if i = 0 then V else cbcOut (aesEncrypt alg kw) V a.val (i - 1)) a it back chain) :
    rind.armv7.cbc.low.arm.vpaes_armv7.NeonKey.cbc_encrypt_loop it back k chain ⦃ res =>
      res.slice.length = a.length ∧
        ∀ j < a.length, loadBytes res.slice.val[j]!.val = cbcOut (aesEncrypt alg kw) V a.val j ⦄ := by
  unfold rind.armv7.cbc.low.arm.vpaes_armv7.NeonKey.cbc_encrypt_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => CbcInv (cbcOut (aesEncrypt alg kw) V a.val)
      (fun i => if i = 0 then V else cbcOut (aesEncrypt alg kw) V a.val (i - 1)) a p.1 p.2.1 p.2.2) _ _ _ ?_ hinv
  rintro ⟨it, back, chain⟩ ⟨hs, hi, hch, hb⟩
  dsimp only at hs hi hch hb
  unfold rind.armv7.cbc.low.arm.vpaes_armv7.NeonKey.cbc_encrypt_loop.body
  apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
  rintro ⟨o, it1, next_back⟩ ⟨hsl, hnone, ho⟩
  simp only [uncurry]
  cases o with
  | none =>
    obtain ⟨hle, -⟩ := ho
    obtain ⟨h1, h2, -⟩ := hb it1 (by rw [hsl, hs])
    simp only [WP.spec_ok, hnone]
    exact ⟨h1, fun j hj => h2 j (by rw [hs] at hle; omega)⟩
  | some x =>
    obtain ⟨hlt, rfl, hi1, hback⟩ := ho
    subst hs
    apply WP.spec_bind (xor16_spec _ chain)
    intro y hy
    apply WP.spec_bind (neon_encrypt_block_vale alg kw k hk y)
    intro c hc
    simp only [WP.spec_ok, hback]
    have hcj : loadBytes c.val = cbcOut (aesEncrypt alg kw) V it.slice.val it.i := by
      rw [hc, hy, hch]
      rcases hi0 : it.i with _ | i
      · simp [cbcOut]
      · simp [cbcOut]
    refine ⟨⟨hsl, by omega, by rw [hi1]; simpa using hcj, fun it' hl => ?_⟩, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hb { slice := it'.slice.setAtNat it.i c, i := it'.i } (by simp [hl])
    have hset := fun j => Slice.getElem!_Nat_setAtNat it'.slice it.i j c (by simpa [hl] using hlt)
    refine ⟨h1, fun j hj => ?_, fun j hj hj' => ?_⟩
    · by_cases hji : j = it.i
      · subst hji
        rw [h3 _ le_rfl hlt, hset, ite_eq_left rfl, hcj]
      · exact h2 j (by omega)
    · rw [h3 j (by omega) hj', hset, ite_eq_right (by omega)]

/-- `NeonKey::cbc_encrypt` under a key keyed with `kw` is SP 800-38A's CBC
encryption under Vale's AES, block by block. -/
theorem neon_cbc_encrypt_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonKey)
    (hk : NeonKeyed alg kw k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    rind.armv7.cbc.low.arm.vpaes_armv7.NeonKey.cbc_encrypt k iv blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesEncrypt alg kw (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i - 1]!.val) ⦄ := by
  unfold rind.armv7.cbc.low.arm.vpaes_armv7.NeonKey.cbc_encrypt
  simp only [core.slice.Slice.iter_mut, bind_ok]
  apply WP.spec_bind (neon_cbc_encrypt_loop_spec alg kw k hk (loadBytes iv.val) blocks _ _ iv
    ⟨rfl, by simp, by simp, fun it' hl => ⟨hl, fun j hj => absurd hj (by simp), fun j _ _ => rfl⟩⟩)
  rintro res ⟨hl, hv⟩
  simp only [WP.spec_ok]
  refine ⟨hl, fun i hi => ?_⟩
  rw [hv i hi]
  rcases i with _ | i
  · simp [cbcOut]
  · simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false, hv i (by omega), cbcOut]

/-- Backend CBC encryption implements SP 800-38A on whole blocks, in place,
on every tier. -/
theorem aes_cbc_encrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey)
    (hk : ModeKeyIs alg key k) (iv : Std.Array U8 16#usize)
    (blocks : Slice (Std.Array U8 16#usize)) (hn : 16 * blocks.length ≤ Usize.max / 2) :
    rind.armv7.cbc.low.arm.aes_cbc.encrypt k iv blocks ⦃ r => r.val.flatMap (fun b => bvs b.val) =
      cbcEncrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  simp only [show ∀ l : List (Std.Array U8 16#usize), l.flatMap (fun b => bvs b.val) = bvs (l.flatMap (·.val)) from
    fun l => by simp [bvs, List.map_flatMap]]
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩ | ⟨p, rfl, h⟩
  · rw [← bytes_of_load iv]
    simp only [rind.armv7.cbc.low.arm.aes_cbc.encrypt]
    apply WP.spec_mono (aes_hw_cbc_encrypt_spec hw iv blocks (hw_length alg _ hw h))
    rintro r ⟨hl, hr⟩
    have he : ∀ b, aesv8Encrypt (hwRoundKeys hw) b = aesEncrypt alg (seqNat8ToSeqNat32LE key) b := by
      intro b
      rw [aesv8Encrypt_eq alg _ (by rw [h, length_keyToRoundKeys]), h, aesEncrypt]
    exact cbc_encrypt_chain alg key _ he blocks.val r.val (loadBytes iv.val) hl hr
  · rw [← bytes_of_load iv]
    simp only [rind.armv7.cbc.low.arm.aes_cbc.encrypt]
    apply WP.spec_mono (neon_cbc_encrypt_vale alg _ nk h iv blocks)
    rintro r ⟨hl, hr⟩
    exact cbc_encrypt_chain alg key _ (fun _ => rfl) blocks.val r.val (loadBytes iv.val) hl hr
  · simp only [rind.armv7.cbc.low.arm.aes_cbc.encrypt]
    exact portable_cbc_encrypt_spec h iv blocks

/-! ## NEON's CBC decryption -/

/-- One plaintext block, chained from the original ciphertext. -/
def cbcPlain (D : Quad32 → Quad32) (V : Quad32) (bs : List (Std.Array U8 16#usize)) (i : Nat) : Quad32 :=
  D (loadBytes bs[i]!.val) ^^^ cbcPrev V bs i

theorem neon_cbc_decrypt_loop_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonDecKey)
    (hk : NeonDecKeyed alg kw k) (V : Quad32) (a : Slice (Std.Array U8 16#usize))
    (it : core.slice.iter.IterMut (Std.Array U8 16#usize))
    (back : core.slice.iter.IterMut (Std.Array U8 16#usize) → core.slice.iter.IterMut (Std.Array U8 16#usize))
    (chain : Std.Array U8 16#usize) (hinv : CbcInv (cbcPlain (aesDecrypt alg kw) V a.val) (cbcPrev V a.val) a it back chain) :
    rind.armv7.cbc.low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt_loop it back k chain ⦃ res =>
      res.slice.length = a.length ∧
        ∀ j < a.length, loadBytes res.slice.val[j]!.val = cbcPlain (aesDecrypt alg kw) V a.val j ⦄ := by
  unfold rind.armv7.cbc.low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => CbcInv (cbcPlain (aesDecrypt alg kw) V a.val) (cbcPrev V a.val) a p.1 p.2.1 p.2.2) _ _ _ ?_ hinv
  rintro ⟨it, back, chain⟩ ⟨hs, hi, hch, hb⟩
  dsimp only at hs hi hch hb
  unfold rind.armv7.cbc.low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt_loop.body
  apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
  rintro ⟨o, it1, next_back⟩ ⟨hsl, hnone, ho⟩
  simp only [uncurry]
  cases o with
  | none =>
    obtain ⟨hle, -⟩ := ho
    obtain ⟨h1, h2, -⟩ := hb it1 (by rw [hsl, hs])
    simp only [WP.spec_ok, hnone]
    exact ⟨h1, fun j hj => h2 j (by rw [hs] at hle; omega)⟩
  | some x =>
    obtain ⟨hlt, rfl, hi1, hback⟩ := ho
    subst hs
    apply WP.spec_bind (neon_decrypt_block_vale alg kw k hk _)
    intro y hy
    apply WP.spec_bind (xor16_spec y chain)
    intro c hc
    simp only [WP.spec_ok, hback]
    have hcj : loadBytes c.val = cbcPlain (aesDecrypt alg kw) V it.slice.val it.i := by
      rw [hc, hy, hch, cbcPlain]
    refine ⟨⟨hsl, by omega, by rw [hi1]; simp [cbcPrev], fun it' hl => ?_⟩, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hb { slice := it'.slice.setAtNat it.i c, i := it'.i } (by simp [hl])
    have hset := fun j => Slice.getElem!_Nat_setAtNat it'.slice it.i j c (by simpa [hl] using hlt)
    refine ⟨h1, fun j hj => ?_, fun j hj hj' => ?_⟩
    · by_cases hji : j = it.i
      · subst hji
        rw [h3 _ le_rfl hlt, hset, ite_eq_left rfl, hcj]
      · exact h2 j (by omega)
    · rw [h3 j (by omega) hj', hset, ite_eq_right (by omega)]

/-- The returned IV joins the bitsliced prefix to the single-block tail.
When the prefix is empty the loop starts from the caller's IV. -/
theorem neon_cbc_decrypt_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonDecKey)
    (hk : NeonDecKeyed alg kw k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
 :
    rind.armv7.cbc.low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt k iv blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        cbcPlain (aesDecrypt alg kw) (loadBytes iv.val) blocks.val i ⦄ := by
  unfold rind.armv7.cbc.low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt
  dsimp only
  apply WP.spec_bind (bsaes_blocks_spec _)
  rintro m ⟨hmn, hm8, ht⟩
  rw [Slice.len_val] at hmn
  apply WP.spec_bind (core.slice.Slice.split_at_mut.spec blocks m hmn)
  rintro ⟨⟨bulk, rest⟩, back⟩ ⟨hbl, hrl, hbv, hrv, hback⟩
  dsimp only at hbl hrl hbv hrv hback ⊢
  apply WP.spec_bind (core.slice.Slice.is_empty_spec bulk)
  rintro b hb
  refine WP.spec_bind (Pₘ := fun r => r.1.length = bulk.length ∧
    loadBytes r.2.val = cbcPrev (loadBytes iv.val) bulk.val bulk.length ∧
    ∀ i < bulk.length, loadBytes r.1.val[i]!.val =
      cbcPlain (aesDecrypt alg kw) (loadBytes iv.val) bulk.val i) ?_ ?_
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnz : bulk.length ≠ 0 := by rw [Ne, ← hb]; simp
      apply WP.spec_bind (neon_cbc_decrypt_bsaes_vale alg kw k hk iv bulk (by omega) (by rw [hbl]; exact ht))
      rintro ⟨chain, bulk1⟩ ⟨hl, hc, hp⟩
      simp only [uncurry, WP.spec_ok]
      exact ⟨hl, by simpa only [cbcPrev, ite_eq_right hnz] using hc, hp⟩
    · simp only [↓reduceIte, WP.spec_ok]
      have he : bulk.length = 0 := by rw [← hb]
      exact ⟨trivial, by simp [cbcPrev, he], fun i hi => by omega⟩
  rintro ⟨bulk1, chain⟩ ⟨hb1, hch, hp⟩
  dsimp only at hb1 hch hp
  simp only [core.slice.Slice.iter_mut, bind_ok]
  apply WP.spec_bind (neon_cbc_decrypt_loop_spec alg kw k hk (loadBytes chain.val) rest _ _ chain
    ⟨rfl, by simp, by simp [cbcPrev], fun it' hl => ⟨hl, fun j hj => absurd hj (by simp), fun j _ _ => rfl⟩⟩)
  rintro res ⟨hl, hv⟩
  obtain ⟨hout, hlen⟩ := hback bulk1 res.slice (by rw [hb1, hbl]) (by rw [hl, hrl])
  simp only [WP.spec_ok]
  refine ⟨hlen, fun i hi => ?_⟩
  have hlen1 : bulk1.val.length = m.val := hb1.trans hbl
  rw [hout]
  by_cases him : i < m.val
  · rw [getElem!_append_of_lt _ _ (by omega), hp i (by omega), hbv, cbcPlain, cbcPlain,
      getElem!_take_lt _ him]
    by_cases h0 : i = 0
    · simp [cbcPrev, h0]
    · simp only [cbcPrev, ite_eq_right h0, getElem!_take_lt _ (show i - 1 < m.val by omega)]
  · rw [getElem!_append_of_ge _ _ (by omega), hlen1, hv (i - m.val) (by omega), hrv,
      cbcPlain, cbcPlain, List.getElem!_drop, show m.val + (i - m.val) = i by omega]
    by_cases he : i = m.val
    · subst i
      rw [Nat.sub_self, cbcPrev, ite_eq_left rfl, hch, hbl, hbv]
      by_cases hm : m.val = 0
      · simp [cbcPrev, hm]
      · simp only [cbcPrev, ite_eq_right hm, getElem!_take_lt _ (show m.val - 1 < m.val by omega)]
    · simp only [cbcPrev, ite_eq_right (show i - m.val ≠ 0 by omega), ite_eq_right (show i ≠ 0 by omega),
        List.getElem!_drop, show m.val + (i - m.val - 1) = i - 1 by omega]

/-- Backend CBC decryption implements SP 800-38A on whole blocks, in place,
on every tier. -/
theorem aes_cbc_decrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : AesDecKey)
    (hk : ModeDecKeyIs alg key k) (iv : Std.Array U8 16#usize)
    (blocks : Slice (Std.Array U8 16#usize)) (hn : 16 * blocks.length ≤ Usize.max / 2) :
    rind.armv7.cbc.low.arm.aes_cbc.decrypt k iv blocks ⦃ r => r.val.flatMap (fun b => bvs b.val) =
      cbcDecrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  simp only [show ∀ l : List (Std.Array U8 16#usize), l.flatMap (fun b => bvs b.val) = bvs (l.flatMap (·.val)) from
    fun l => by simp [bvs, List.map_flatMap]]
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩ | ⟨p, rfl, h⟩
  · rw [← bytes_of_load iv]
    simp only [rind.armv7.cbc.low.arm.aes_cbc.decrypt]
    apply WP.spec_mono (aes_hw_cbc_decrypt_spec hw iv blocks (hw_dec_rounds alg _ hw h))
    rintro r ⟨hl, hr⟩
    have hd : ∀ b, aesv8Decrypt (hwDecRoundKeys hw) b = aesDecrypt alg (seqNat8ToSeqNat32LE key) b := by
      intro b
      rw [aesv8Decrypt_eq alg _ (hw_dec_length alg _ hw h), h, aesDecrypt]
    exact cbc_decrypt_chain alg key _ hd blocks.val r.val (loadBytes iv.val) hl hr
  · rw [← bytes_of_load iv]
    simp only [rind.armv7.cbc.low.arm.aes_cbc.decrypt]
    apply WP.spec_mono (neon_cbc_decrypt_vale alg _ nk h iv blocks)
    rintro r ⟨hl, hr⟩
    exact cbc_decrypt_chain alg key _ (fun _ => rfl) blocks.val r.val (loadBytes iv.val) hl hr
  · simp only [rind.armv7.cbc.low.arm.aes_cbc.decrypt]
    exact portable_cbc_decrypt_spec h iv blocks

end rind.armv7
