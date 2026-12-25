module
public import Rind.Slice
public import Rind.X86_64.AesGcmBy8
public import Rind.GcmCounter
public import Rind.X86_64.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# rind's SSE AES-GCM, `tagged`

`aes_gcm::tagged` on a table of a CPU with PCLMULQDQ is Vale's
`gcm_encrypt_LE` and `gcm_decrypt_LE` for a 96-bit nonce, without their bound
of 2^32 bytes: its counter block is `compute_iv_BE`'s, its length block
`gcm_hash`'s, and its tag GCTR on the hash under that counter block.
-/

local notation "P" => Polynomial (ZMod 2)

namespace rind.x86_64
open rind.x86_64.aes

/-! ## The counter block and the tag -/

theorem counter_block_eq (hLE : Quad32) (nonce : Std.Array U8 12#usize) :
    ∃ y0, low.x86_64.aes_gcm.counter_block nonce = ok y0 ∧
      loadBytes y0.val = reverseBytesQuad32 (computeIvBE hLE (nonce.val.map (·.bv))) := by
  have h := aesCtr.counter_block_spec nonce 1#u32
  rw [low.x86_64.aes_gcm.counter_block]
  revert h
  cases low.x86_64.aes_ctr.counter_block nonce 1#u32 with
  | ok y0 =>
    intro h
    refine ⟨y0, rfl, ((WP.spec_ok _).1 h).trans ?_⟩
    rw [rind.modes.initial_nonce_counter hLE _ (by simp), reverseBytesQuad32_involutive]
    rfl
  | fail e => intro h; simp at h
  | div => intro h; simp at h

/-! ## The short path's loops -/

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
        rw [ite_eq_left rfl, ite_eq_left (by omega), UScalar.bv_xor, hy, hx, inv _ hi, ite_eq_right (by omega)]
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

/-- Blocks that are each a padded block of `X` are the ones GHASH takes. -/
theorem padBlocks_slots (X : List U8) (bs : List (Std.Array U8 16#usize)) (hl : bs.length = (X.length + 15) / 16)
    (h : ∀ q < bs.length, Slot X q bs[q]!) : bs.map (fun b => blockBE b.val) = padBlocks X := by
  rw [padBlocks_range X 16 (Nat.le_refl 16)]
  apply List.ext_getElem (by simp [hl])
  intro q h1 h2
  have hq : q < bs.length := by simpa using h1
  rw [List.getElem_map, List.getElem_map, List.getElem_range, blockBE, blockBE]
  refine congrArg reverseBytesQuad32 (eq_of_byte_eq fun i hi => ?_)
  rw [byte_loadBytes _ hi, byte_loadBytes _ hi]
  have hb := h q hq i hi
  rw [getElem!_pos bs q hq] at hb
  rw [yb_of_lt (by simpa using hi), hb]
  simp only [yb, List.getElem?_take, List.getElem?_drop, hi, ite_true]
  by_cases hx : 16 * q + i < X.length
  · rw [List.getElem?_append_left hx]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_append_right (by omega),
      List.getElem?_replicate_of_lt (by omega)]
    rfl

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
  simp only at at_i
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

/-- `pack` writes the padded blocks of `bytes`, and nothing after them. -/
theorem pack_spec (out : Slice (Std.Array U8 16#usize)) (bytes : Slice U8)
    (room : (bytes.val.length + 15) / 16 ≤ out.val.length) :
    low.x86_64.aes_gcm.pack out bytes ⦃ r => r.val.length = out.val.length ∧
      (∀ q < (bytes.val.length + 15) / 16, Slot bytes.val q r.val[q]!) ∧
      ∀ q, (bytes.val.length + 15) / 16 ≤ q → r.val[q]! = out.val[q]! ⦄ := by
  unfold low.x86_64.aes_gcm.pack
  apply WP.spec_bind (as_chunks16_spec bytes)
  rintro ⟨blocks, tail⟩ ⟨hbs', ht⟩
  simp only [uncurry_apply_pair, chunksRest] at hbs' ht ⊢
  have hbl : blocks.val.length = bytes.val.length / 16 := by
    have := congrArg List.length hbs'
    rwa [List.length_map, chunksOf_length] at this
  have hbs (q : Nat) (hq : q < blocks.val.length) :
      (blocks.val[q]!).val = (bytes.val.drop (16 * q)).take 16 := by
    have h := List.getElem_of_eq hbs' (i := q) (by simpa using hq)
    rw [List.getElem_map] at h
    rw [getElem!_pos blocks.val q hq, h]
    simp [chunksOf]
  have whole (q : Nat) (hq : q < blocks.val.length) : Slot bytes.val q blocks.val[q]! := by
    intro i hi
    have := congrArg (·[i]!) (hbs q hq)
    simp only at this
    rw [this, yb_of_lt (by omega)]
    simp [List.getElem!_eq_getElem?_getD, hi]
  have copied : low.x86_64.aes_gcm.pack_loop { start := 0#usize, «end» := Slice.len blocks } out blocks ⦃ r =>
      r.val.length = out.val.length ∧ ∀ q, r.val[q]! = if q < blocks.val.length then blocks.val[q]! else out.val[q]! ⦄ := by
    unfold low.x86_64.aes_gcm.pack_loop
    apply rind.Loop.range_loop (σ := Slice (Std.Array U8 16#usize)) blocks.val.length (fun k r =>
      r.val.length = out.val.length ∧ ∀ q, r.val[q]! = if q < k then blocks.val[q]! else out.val[q]!)
    · intro it r he hs inv
      obtain ⟨hl, inv⟩ := inv
      unfold low.x86_64.aes_gcm.pack_loop.body
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
        subst ho
        have hi0 : it.start.val < r.val.length := by omega
        step as ⟨x, hx⟩
        step with Slice.update_spec as ⟨r', hr'⟩
        refine ⟨by rw [hen]; exact he, hst, by omega, by rw [hr', Slice.set_val_eq, List.length_set, hl], fun q => ?_⟩
        rw [hr', Slice.set_val_eq, getElem!_set _ _ _ hi0, hst]
        by_cases e : it.start.val = q
        · subst e
          rw [ite_eq_left rfl, ite_eq_left (by omega), hx, getElem!_pos]
        · rw [ite_eq_right e, inv q]
          by_cases h : q < it.start.val
          · rw [ite_eq_left h, ite_eq_left (by omega)]
          · rw [ite_eq_right h, ite_eq_right (by omega)]
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        exact ⟨hl, by rw [show blocks.val.length = it.start.val by omega]; exact inv⟩
    · simp
    · simp
    · exact ⟨rfl, fun q => (ite_eq_right (by simp)).symm⟩
  apply WP.spec_bind copied
  rintro out1 ⟨hl1, h1⟩
  have htl : tail.val.length = bytes.val.length - 16 * (bytes.val.length / 16) := by rw [ht, List.length_drop]
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases none : tail.length = 0
  · have none' : tail.val.length = 0 := none
    rw [ite_eq_left (by simpa using none), WP.spec_ok]
    have e : (bytes.val.length + 15) / 16 = blocks.val.length := by omega
    rw [e]
    exact ⟨hl1, fun q hq => by rw [h1, ite_eq_left hq]; exact whole q hq,
      fun q hq => by rw [h1, ite_eq_right (by omega)]⟩
  · have some : tail.val.length ≠ 0 := none
    rw [ite_eq_right (by simpa using none)]
    apply WP.spec_bind (load_partial_slot bytes.val blocks.val.length tail hbl (by rw [ht, hbl]))
    intro b hb
    have hi0 : blocks.val.length < out1.val.length := by omega
    step with Slice.update_spec out1 (Slice.len blocks) b (by simpa [Slice.length] using hi0) as ⟨r, hr⟩
    have hr' (q : Nat) : r.val[q]! = if blocks.val.length = q then b else out1.val[q]! := by
      rw [hr, Slice.set_val_eq, Slice.len_val, show blocks.length = blocks.val.length from rfl, getElem!_set _ _ _ hi0]
    refine ⟨by rw [hr, Slice.set_val_eq, List.length_set, hl1], fun q hq => ?_, fun q hq => ?_⟩
    · rw [hr']
      split_ifs with e
      · rw [← e]; exact hb
      · rw [h1, ite_eq_left (by omega)]; exact whole q (by omega)
    · rw [hr', ite_eq_right (by omega), h1, ite_eq_right (by omega)]

/-- `short`'s loop over the whole blocks: each is XORed with its block of
keystream, and the ciphertext is copied past the AAD's `a` blocks. -/
theorem short_loop_spec (ENC : Bool) (a : Usize) (auth : Std.Array (Std.Array U8 16#usize) 9#usize)
    (keystream : Std.Array (Std.Array U8 16#usize) 5#usize) (blocks : Slice (Std.Array U8 16#usize))
    (four : blocks.val.length ≤ 4) (room : a.val + blocks.val.length ≤ 8) :
    low.x86_64.aes_gcm.short_loop ENC { start := 0#usize, «end» := Slice.len blocks } a auth keystream blocks ⦃ r =>
      r.2.val.length = blocks.val.length ∧
      (∀ q < blocks.val.length, ∀ i < 16, (r.2.val[q]!).val[i]!.bv =
        (blocks.val[q]!).val[i]!.bv ^^^ (keystream.val[1 + q]!).val[i]!.bv) ∧
      (∀ q < blocks.val.length, r.1.val[a.val + q]! = if ENC then r.2.val[q]! else blocks.val[q]!) ∧
      ∀ p, (p < a.val ∨ a.val + blocks.val.length ≤ p) → r.1.val[p]! = auth.val[p]! ⦄ := by
  unfold low.x86_64.aes_gcm.short_loop
  apply WP.spec_mono (rind.Loop.range_loop
    (σ := Std.Array (Std.Array U8 16#usize) 9#usize × Slice (Std.Array U8 16#usize)) blocks.val.length
    (fun k r => r.2.val.length = blocks.val.length ∧
      (∀ q < k, ∀ i < 16, (r.2.val[q]!).val[i]!.bv =
        (blocks.val[q]!).val[i]!.bv ^^^ (keystream.val[1 + q]!).val[i]!.bv) ∧
      (∀ q, k ≤ q → r.2.val[q]! = blocks.val[q]!) ∧
      (∀ q < k, r.1.val[a.val + q]! = if ENC then r.2.val[q]! else blocks.val[q]!) ∧
      ∀ p, (p < a.val ∨ a.val + k ≤ p) → r.1.val[p]! = auth.val[p]!) _ ?_ _ _ (by simp) (by simp) ?_)
  · rintro r ⟨h1, h2, -, h4, h5⟩
    exact ⟨h1, h2, h4, h5⟩
  · rintro it ⟨au, bs⟩ he hs ⟨hl, h2, h3, h4, h5⟩
    simp only at hl h2 h3 h4 h5 ⊢
    unfold low.x86_64.aes_gcm.short_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      have hi0 : it.start.val < bs.val.length := by omega
      step as ⟨input, hinput⟩
      step as ⟨i1, hi1⟩
      step as ⟨ks, hks⟩
      step with xor_spec as ⟨output, houtput⟩
      step with Slice.update_spec as ⟨bs', hbs'⟩
      have pick : (if ENC then ok output else ok input) = ok (if ENC then output else input) := by cases ENC <;> rfl
      rw [pick]
      simp only [bind_ok]
      step as ⟨i2, hi2⟩
      have hj0 : i2.val < au.val.length := by simp; omega
      step with Std.Array.update_spec as ⟨au', hau'⟩
      have hin : input = blocks.val[it.start.val]! := by
        rw [← h3 _ (Nat.le_refl _), hinput, getElem!_pos]
      have hk : ks = keystream.val[1 + it.start.val]! := by
        have e : i1.val = 1 + it.start.val := by simpa using hi1
        rw [hks, ← getElem!_pos, e]
      have hb (q : Nat) : bs'.val[q]! = if it.start.val = q then output else bs.val[q]! := by
        rw [hbs', Slice.set_val_eq, getElem!_set _ _ _ hi0]
      have ha (p : Nat) : au'.val[p]! = if a.val + it.start.val = p then (if ENC then output else input) else au.val[p]! := by
        rw [hau', Std.Array.set_val_eq, getElem!_set _ _ _ hj0, hi2]
      refine ⟨by rw [hen]; exact he, hst, by omega, by rw [hbs', Slice.set_val_eq, List.length_set, hl], ?_, ?_, ?_, ?_⟩
      · intro q hq i hi
        rw [hb]
        split_ifs with e
        · subst e; rw [houtput i hi, hin, hk]
        · exact h2 q (by omega) i hi
      · intro q hq
        rw [hb, ite_eq_right (by omega), h3 q (by omega)]
      · intro q hq
        rw [ha, hb]
        by_cases e : it.start.val = q
        · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, hin]
        · rw [ite_eq_right (by omega), ite_eq_right e, h4 q (by omega)]
      · intro p hp
        rw [ha, ite_eq_right (by omega), h5 p (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      have e : it.start.val = blocks.val.length := by omega
      rw [e] at h2 h3 h4 h5
      exact ⟨hl, h2, h3, h4, h5⟩
  · exact ⟨rfl, fun q hq => absurd hq (by simp), fun _ _ => rfl, fun q hq => absurd hq (by simp), fun _ _ => rfl⟩

/-! ## One GHASH reduction over a short record -/

private theorem div_ceil_16 (x : Usize) :
    ∃ y : Usize, core.num.Usize.div_ceil x 16#usize = ok y ∧ y.val = (x.val + 15) / 16 := by
  unfold core.num.Usize.div_ceil
  rw [dite_eq_right (show ¬ (16#usize : Usize).val = 0 by decide)]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.ofNatCore_val_eq]
  rfl

private theorem length_bits (x : Usize) :
    ∃ y : U128, UScalar.cast .U128 x * 8#u128 = ok y ∧ y.bv = BitVec.ofNat 128 (8 * x.val) := by
  have bound : (UScalar.cast .U128 x).val * (8#u128 : U128).val ≤ U128.max := by
    have e8 : (8#u128 : U128).val = 8 := rfl
    have em : U128.max = 2 ^ 128 - 1 := by rw [U128.max_eq]; norm_num
    have := usize_lt_64 x
    rw [cast_u128_val, e8, em]
    omega
  have h := U128.mul_spec bound
  revert h
  cases UScalar.cast .U128 x * 8#u128 with
  | ok y => intro h; exact ⟨y, rfl, u128_bits_eq x y ((WP.spec_ok _).1 h)⟩
  | fail e => intro h; simp at h
  | div => intro h; simp at h

/-- The four blocks of keystream cover the message and one call hashes the whole
authenticated stream, including both paddings and the length block. -/
theorem short_spec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) {t : low.x86_64.ghash.Clmul}
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad msg : Slice U8) (hm : msg.length ≤ 64)
    (hs : (aad.length + 15) / 16 + (msg.length + 15) / 16 + 1 ≤ 8) :
    low.x86_64.aes_gcm.short ENC hk t y0 aad msg ⦃ r =>
      r.2.length = msg.length ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs msg.val) alg kw ∧
      bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
        (bvs (if ENC then r.2.val else msg.val)))) alg kw ⦄ := by
  have eA : aad.length = aad.val.length := rfl
  have eM : msg.length = msg.val.length := rfl
  have h16 : (16#usize : Usize).val = 16 := rfl
  obtain ⟨a, ea, ha⟩ := div_ceil_16 (Slice.len aad)
  obtain ⟨m, em, hm'⟩ := div_ceil_16 (Slice.len msg)
  rw [Slice.len_val] at ha hm'
  obtain ⟨la, ela, hla⟩ := length_bits (Slice.len aad)
  obtain ⟨lm, elm, hlm⟩ := length_bits (Slice.len msg)
  rw [Slice.len_val] at hla hlm
  unfold low.x86_64.aes_gcm.short
  simp only [ea, em, lift, bind_ok, ela, elm]
  step as ⟨n, hn⟩
  step as ⟨top, -, htop⟩
  -- The lengths, past the blocks to hash.
  step with Std.Array.update_spec as ⟨auth1, hauth1⟩
  have hlen8 : blockBE (auth1.val[8]!).val =
      insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * aad.val.length) 1) (8 * msg.val.length) 0 := by
    rw [hauth1, Std.Array.set_val_eq, show (8#usize : Usize).val = 8 from rfl, getElem!_set _ _ _ (by simp),
      ite_eq_left rfl, blockBE_to_be, UScalar.bv_or, htop, hla, hlm]
    exact lengths_eq _ _ (by omega)
  -- The mask and the keystream.
  step with aesCtr.xor_first5_spec hkey j0 y0 hy _ as ⟨ks, hks⟩
  have zeros (q : Nat) (hq : q < 5) : loadBytes ((Std.Array.repeat 5#usize
      (Std.Array.repeat 16#usize 0#u8)).val[q]!).val = 0 := by
    rw [getElem!_pos _ q (by simpa using hq)]
    simp only [Std.Array.repeat_val, List.getElem_replicate]
    decide
  have mask : loadBytes (ks.val[0]!).val = aesEncrypt alg kw (reverseBytesQuad32 j0) := by
    rw [hks 0 (by decide), zeros 0 (by decide), BitVec.zero_xor, inc32_zero]
  have stream (q i : Nat) (hq : q < 4) (hi : i < 16) :
      ((ks.val[1 + q]!).val[i]!).bv = ksByte alg kw (inc32 j0 1) (16 * q + i) := by
    have hl : (ks.val[1 + q]!).val.length = 16 := (ks.val[1 + q]!).property
    rw [← yb_of_lt (by omega), ← byte_loadBytes _ hi, hks (1 + q) (by omega), zeros (1 + q) (by omega),
      BitVec.zero_xor, ksByte, inc32_inc32, show (16 * q + i) / 16 = q by omega, show (16 * q + i) % 16 = i by omega]
  simp only [Array.to_slice_mut]
  have hs0 : auth1.to_slice.val = auth1.val := Std.Array.val_to_slice auth1
  have h9 : auth1.val.length = 9 := auth1.property
  step with pack_spec auth1.to_slice aad (by rw [hs0, h9]; omega) as ⟨s1, hs1l, hs1, hs1'⟩
  rw [hs0] at hs1l hs1'
  step with rind.modes.as_chunks_mut_spec 16#usize msg (by decide) as ⟨blocks, tail, back, hcl, hci, htl, hback⟩
  rw [h16] at hcl hci htl
  have hcl : blocks.val.length = msg.val.length / 16 := hcl
  have htl' : tail.val.length = msg.val.length - msg.val.length / 16 * 16 := by rw [htl, List.length_drop]; rfl
  have hpacked : (auth1.from_slice s1).val = s1.val := Array.from_slice_val _ _ (by rw [hs1l, h9]; rfl)
  step with short_loop_spec ENC a (auth1.from_slice s1) ks blocks (by omega) (by omega)
    as ⟨auth3, blocks1, hbl, hb, hau, hkeep⟩
  rw [hpacked] at hkeep
  have input (q i : Nat) (hq : q < blocks.val.length) (hi : i < 16) :
      (blocks.val[q]!).val[i]!.bv = msg.val[16 * q + i]!.bv := by
    rw [getElem!_pos blocks.val q hq, hci q hq]
    simp [List.getElem!_eq_getElem?_getD, hi, Nat.mul_comm q]
  have rest (i : Nat) (hi : i < tail.val.length) : tail.val[i]!.bv = msg.val[16 * blocks.val.length + i]!.bv := by
    rw [htl, hcl]
    simp [List.getElem!_eq_getElem?_getD, Nat.mul_comm, Slice.length]
  -- The last block, if it is partial.
  apply WP.spec_bind (Pₘ := fun r : Std.Array (Std.Array U8 16#usize) 9#usize × Slice U8 =>
    r.2.val.length = tail.val.length ∧
    (∀ i < tail.val.length, r.2.val[i]!.bv =
      tail.val[i]!.bv ^^^ ksByte alg kw (inc32 j0 1) (16 * blocks.val.length + i)) ∧
    (∀ p, p ≠ a.val + blocks.val.length ∨ tail.val.length = 0 → r.1.val[p]! = auth3.val[p]!) ∧
    (tail.val.length ≠ 0 → ∀ i < 16, (r.1.val[a.val + blocks.val.length]!).val[i]!.bv =
      yb (if ENC then r.2.val else tail.val) i))
  · simp only [core.slice.Slice.is_empty, bind_ok]
    by_cases none : tail.length = 0
    · have none' : tail.val.length = 0 := none
      rw [ite_eq_left (by simpa using none), WP.spec_ok]
      exact ⟨rfl, fun i hi => by omega, fun _ _ => rfl, fun h => absurd none' h⟩
    · have some : tail.val.length ≠ 0 := none
      have short : tail.length < 16 := by change tail.val.length < 16; omega
      have padded (t : Slice U8) (ht : t.length < 16) : low.x86_64.ghash.load_partial t ⦃ b =>
          ∀ i < 16, b.val[i]!.bv = yb t.val i ⦄ := by
        apply WP.spec_mono (load_partial_slot t.val 0 t (by change t.val.length < 16 at ht; omega) (by simp))
        intro b hb i hi
        rw [hb i hi, Nat.mul_zero, Nat.zero_add]
      rw [ite_eq_right (by simpa using none)]
      step with padded tail short as ⟨last, hlast⟩
      step as ⟨k1, hk1⟩
      step as ⟨k, hk⟩
      have hk : k = ks.val[1 + blocks.val.length]! := by
        have e : k1.val = 1 + blocks.val.length := by simpa using hk1
        rw [hk, ← getElem!_pos, e]
      step with xor_spec as ⟨c, hc⟩
      step with store_partial_spec tail c short as ⟨tail1, hl1, ht1⟩
      have hl1' : tail1.val.length = tail.val.length := hl1
      have out (i : Nat) (hi : i < tail.val.length) : tail1.val[i]!.bv =
          tail.val[i]!.bv ^^^ ksByte alg kw (inc32 j0 1) (16 * blocks.val.length + i) := by
        have hcl' : c.val.length = 16 := c.property
        have at_i := congrArg (·[i]!) ht1
        simp only [bvs] at at_i
        rw [rind.modes.getElem!_bvs _ (by omega)] at at_i
        rw [at_i, ← stream _ i (by omega) (by omega), ← hk]
        have pad : last.val[i]!.bv = tail.val[i]!.bv := by rw [hlast i (by omega), yb_of_lt hi]
        rw [← pad, ← hc i (by omega), ← rind.modes.getElem!_bvs _ (by omega)]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, Slice.length, hi]
      apply WP.spec_bind (Pₘ := fun b : Std.Array U8 16#usize =>
        ∀ i < 16, b.val[i]!.bv = yb (if ENC then tail1.val else tail.val) i)
      · cases ENC
        · exact (WP.spec_ok _).2 hlast
        · exact padded tail1 (by rw [hl1]; exact short)
      · intro hashed hhashed
        step as ⟨i2, hi2⟩
        have hi2 : i2.val = a.val + blocks.val.length := by simpa using hi2
        have hj0 : i2.val < auth3.val.length := by simp; omega
        step with Std.Array.update_spec as ⟨auth4, hauth4⟩
        have at_p (p : Nat) : auth4.val[p]! = if a.val + blocks.val.length = p then hashed else auth3.val[p]! := by
          rw [hauth4, Std.Array.set_val_eq, getElem!_set _ _ _ hj0, hi2]
        refine ⟨hl1', out, fun p hp => ?_, fun _ i hi => ?_⟩
        · rw [at_p, ite_eq_right (by omega)]
        · rw [at_p, ite_eq_left rfl]
          exact hhashed i hi
  rintro ⟨auth4, tail1⟩ ⟨hl1, ht1, hkeep4, hlast⟩
  simp only [uncurry_apply_pair] at hl1 ht1 hkeep4 hlast ⊢
  -- The output is GCTR's.
  obtain ⟨hol, ho⟩ := chunks_assemble (N := 16#usize) (by decide) (ksByte alg kw (inc32 j0 1)) msg blocks blocks1 tail
    tail1 hcl hci htl hbl (fun q hq i hi => by
      change q < blocks.val.length at hq
      rw [hb q hq i hi, stream q i (by omega) hi]; rfl) hl1 ht1 (back (blocks1, tail1)).val
    (hback _ _ (by
      have := msg.property
      rw [List.length_append, length_flatMapN, h16, hbl, hl1]
      omega))
  generalize back (blocks1, tail1) = out at hol ho ⊢
  have hol : out.val.length = msg.val.length := hol
  have hout : bvs out.val = gctrEncrypt (inc32 j0 1) (bvs msg.val) alg kw := by
    refine eq_gctr _ _ _ _ _ (by simpa using hol) fun j hj => ?_
    have hj : j < msg.val.length := by simpa using hj
    rw [bvs, bvs, rind.modes.getElem!_bvs _ (by omega), rind.modes.getElem!_bvs _ hj, ho j hj]
  -- What GHASH takes: the AAD, the ciphertext, and the lengths.
  have hC : (if ENC then out.val else msg.val).length = msg.val.length := by cases ENC <;> [rfl; exact hol]
  have low4 (p : Nat) (hp : p < a.val) : Slot aad.val p auth4.val[p]! := by
    rw [hkeep4 p (by omega), hkeep p (by omega)]
    exact hs1 p (by omega)
  have mid4 (q : Nat) (hq : q < m.val) :
      Slot (if ENC then out.val else msg.val) q auth4.val[a.val + q]! := by
    intro i hi
    by_cases whole : q < blocks.val.length
    · have hj : 16 * q + i < msg.val.length := by omega
      rw [hkeep4 _ (by omega), hau q whole, yb_of_lt (by omega)]
      cases ENC
      · exact input q i whole hi
      · simp only [ite_true]
        rw [hb q whole i hi, input q i whole hi, stream q i (by omega) hi, ho _ hj]
    · have e : q = blocks.val.length := by omega
      subst e
      rw [hlast (by omega) i hi]
      by_cases hit : i < tail.val.length
      · have hj : 16 * blocks.val.length + i < msg.val.length := by omega
        cases ENC
        · simp only [Bool.false_eq_true, ite_false]
          rw [yb_of_lt hit, yb_of_lt hj, rest i hit]
        · simp only [ite_true]
          rw [yb_of_lt (by omega), yb_of_lt (by omega), ht1 i hit, rest i hit, ho _ hj]
      · cases ENC
        · simp only [Bool.false_eq_true, ite_false]
          rw [yb_of_ge (by omega), yb_of_ge (by omega)]
        · simp only [ite_true]
          rw [yb_of_ge (by omega), yb_of_ge (by omega)]
  have top4 : auth4.val[8]! = auth1.val[8]! := by
    rw [hkeep4 8 (by omega), hkeep 8 (by omega), hs1' 8 (by omega)]
  have h94 : auth4.val.length = 9 := auth4.property
  step as ⟨len, hlen⟩
  have hlen : len = auth1.val[8]! := by rw [hlen, ← top4, getElem!_pos]; rfl
  have hn : n.val = a.val + m.val := by simpa using hn
  have hn9 : n.val < auth4.val.length := by omega
  step with Std.Array.update_spec as ⟨auth5, hauth5⟩
  have at5 (p : Nat) : auth5.val[p]! = if n.val = p then auth1.val[8]! else auth4.val[p]! := by
    rw [hauth5, Std.Array.set_val_eq, getElem!_set _ _ _ hn9, hlen]
  have h95 : auth5.val.length = 9 := auth5.property
  step as ⟨n1, hn1⟩
  have hn1 : n1.val = n.val + 1 := by simpa using hn1
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n1 } auth5.to_slice
    (by simp [Array.to_slice, Slice.from_val]; omega) as ⟨s2, hs2, hs2l⟩
  have hs2 : s2.val = auth5.val.take (n.val + 1) := by
    rw [hs2, Std.Array.val_to_slice]
    simp [List.slice, hn1]
  have inputs : s2.val.map (fun b => toPoly (blockBE b.val)) =
      (padBlocks aad.val ++ padBlocks (if ENC then out.val else msg.val)).map toPoly ++
        [toPoly (insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * aad.val.length) 1) (8 * msg.val.length) 0)] := by
    have parts : auth5.val.take (n.val + 1) = (List.range a.val).map (fun p => auth4.val[p]!) ++
        (List.range m.val).map (fun q => auth4.val[a.val + q]!) ++ [auth1.val[8]!] := by
      apply List.ext_getElem (by simp; omega)
      intro p h1 h2
      have hp : p < n.val + 1 := by simp at h1; omega
      rw [List.getElem_take, ← getElem!_pos auth5.val p (by omega), at5]
      by_cases e : n.val = p
      · rw [ite_eq_left e, List.getElem_append_right (by simp; omega)]
        simp
      · rw [ite_eq_right e, List.getElem_append_left (by simp; omega)]
        by_cases h : p < a.val
        · rw [List.getElem_append_left (by simpa using h)]
          simp
        · rw [List.getElem_append_right (by simpa using h)]
          simp [show a.val + (p - a.val) = p by omega]
    have first := padBlocks_slots aad.val ((List.range a.val).map fun p => auth4.val[p]!) (by simp; omega)
      (fun q hq => by
        have hq : q < a.val := by simpa using hq
        rw [getElem!_range_map _ hq]
        exact low4 q hq)
    have second := padBlocks_slots (if ENC then out.val else msg.val)
      ((List.range m.val).map fun q => auth4.val[a.val + q]!) (by rw [hC]; simp; omega)
      (fun q hq => by
        have hq : q < m.val := by simpa using hq
        rw [getElem!_range_map _ hq]
        exact mid4 q hq)
    rw [hs2, parts, ← first, ← second, ← hlen8]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
  apply WP.spec_bind (clmul_ghash_spec (small_toPoly _) ht _ _ (by
    change 16 * s2.val.length < _
    rw [hs2, List.length_take]
    omega))
  intro hash hp
  have hhash := gcmHash_eq (aesEncrypt alg kw (mkfour 0 0 0 0)) aad.val (if ENC then out.val else msg.val)
    (blockBE hash.val) (by
      rw [hp, inputs, blockBE_zero, toPoly_zero, ghashPoly_append, ghashPoly_cons, ghashPoly_nil, hC])
  step as ⟨k0, hk0⟩
  have hk0 : k0 = ks.val[0]! := by rw [hk0, getElem!_pos]; rfl
  step with xor_spec as ⟨tag, htag⟩
  have htag : loadBytes tag.val = loadBytes hash.val ^^^ loadBytes k0.val := by
    apply eq_of_byte_eq
    intro i hi
    have len (b : Std.Array U8 16#usize) : i < b.val.length := by rw [b.property]; exact hi
    rw [byte_xor, byte_loadBytes _ hi, byte_loadBytes _ hi, byte_loadBytes _ hi, yb_of_lt (len _), yb_of_lt (len _),
      yb_of_lt (len _), htag i hi]
  refine ⟨hol, hout, ?_⟩
  have bytes_tag : bvs tag.val = leQuad32ToBytes (loadBytes tag.val) :=
    (leQuad32ToBytes_leBytesToQuad32' (tag.val.map U8.bv) (by simp)).symm
  have pick : (if ENC then out else msg).val = if ENC then out.val else msg.val := by cases ENC <;> rfl
  rw [bytes_tag, htag, hk0, mask, gctr_block]
  first
    | rw [← hhash, rev_blockBE]
    | (rw [← pick] at hhash; rw [← hhash, rev_blockBE])

/-! ## The tag -/

/-- What follows `cipher`, on every tier: the length block is hashed and AES of
the counter block masks the hash. `c` is the ciphertext, the buffer after a
seal and before an open. -/
theorem finish_spec {alg : Algorithm} {kw : List (BitVec 32)} {table : low.x86_64.ghash.GhashTable}
    (hh : Hashes (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) table) (key : low.x86_64.aes.AesKey) (j0 : Quad32)
    (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0)
    (henc : low.x86_64.aes.AesKey.encrypt_block key y0 ⦃ r => r = storeBytes (aesEncrypt alg kw (loadBytes y0.val)) ⦄)
    (g : low.x86_64.ghash.Ghash) (hg : g.table = table) (aad out c : Slice U8) (hc : c.length = out.length)
    (hout : out.length < 2 ^ 61)
    (hash : g.poly = ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) 0
      ((padBlocks aad.val ++ padBlocks c.val).map toPoly)) :
    (do
      let g ← low.x86_64.ghash.Ghash.add_lengths g (Slice.len aad) (Slice.len out)
      let mask ← low.x86_64.aes.AesKey.encrypt_block key y0
      let tag ← low.x86_64.ghash.Ghash.tag g mask
      ok (tag, out)) ⦃ r => r.2 = out ∧
        bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
          (bvs c.val))) alg kw ⦄ := by
  apply WP.spec_bind (hh.add_lengths g hg _ _ (by rw [Slice.len_val]; exact hout))
  rintro g' ⟨-, hg'⟩
  apply WP.spec_bind henc
  rintro _ rfl
  have hhash := gcmHash_eq (aesEncrypt alg kw (mkfour 0 0 0 0)) aad.val c.val (blockBE g'.current.val) (by
    rw [hash, Slice.len_val, Slice.len_val, ← hc] at hg'
    exact hg')
  simp only [tag_eq, bind_ok, WP.spec_ok, true_and]
  rw [store_bytes, gctr_block, ← hy, ← hhash, rev_blockBE, load_store]

/-! ## `tagged_from` -/

/-- The table of a CPU with PCLMULQDQ hashes with the key `H`, and `short`
takes the powers `t` from it. -/
structure HwTable (H : P) (table : low.x86_64.ghash.GhashTable) (t : low.x86_64.ghash.Clmul) : Prop where
  clmul : low.x86_64.ghash.GhashTable.clmul table = ok (some t)
  powers : TableFor H t
  hashes : Hashes H table

theorem ClmulOf.hw {H : P} (hH : Small H) {table : low.x86_64.ghash.GhashTable} {t : low.x86_64.ghash.Clmul}
    (ht : TableFor H t) (hg : ClmulOf table t) : HwTable H table t := by
  refine ⟨?_, ht, hg.hashes hH ht⟩
  rcases hg with rfl | ⟨k, rfl⟩ | ⟨k1, k2, rfl, rfl⟩ <;>
    simp only [low.x86_64.ghash.GhashTable.clmul, low.x86_64.ghash.ClmulTable.clmul, low_powers_eq, bind_ok]

/-- A GHASH table `cipher` hands to `by8` at every length. -/
def By8Of (g : low.x86_64.ghash.GhashTable) (t : low.x86_64.ghash.Clmul) : Prop :=
  g = .Clmul ⟨t⟩ ∨ ∃ a, g = .Avx ⟨t⟩ a

theorem By8Of.clmulOf {g : low.x86_64.ghash.GhashTable} {t : low.x86_64.ghash.Clmul} (h : By8Of g t) :
    ClmulOf g t := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem cipher_by8 (ENC : Bool) (hk : low.x86_64.aes.HwKey) (g : low.x86_64.ghash.Ghash)
    (t : low.x86_64.ghash.Clmul) (hg : By8Of g.table t) (y0 : Std.Array U8 16#usize) (aad inout : Slice U8) :
    low.x86_64.aes_gcm.cipher ENC (.Hw hk) g y0 aad inout = low.x86_64.aes_gcm.by8 ENC hk g y0 aad inout := by
  obtain ⟨tb, cur⟩ := g
  simp only at hg
  rcases hg with rfl | ⟨a, rfl⟩ <;> simp only [low.x86_64.aes_gcm.cipher]

/-- The state `Ghash::new` starts from. -/
abbrev fresh (table : low.x86_64.ghash.GhashTable) : low.x86_64.ghash.Ghash :=
  ⟨table, Std.Array.repeat 16#usize 0#u8⟩

/-- A cipher branch encrypts or decrypts from the counter after J0, hashing
the AAD and ciphertext into the supplied GHASH state. -/
abbrev CipherSpec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (ghash : low.x86_64.ghash.Ghash) (j0 : Quad32) (y0 : Std.Array U8 16#usize) (aad inout : Slice U8) : Prop :=
  low.x86_64.aes_gcm.cipher ENC (.Hw hk) ghash y0 aad inout ⦃ r => r.1.table = ghash.table ∧
    bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
    r.1.poly = ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) ghash.poly
      ((padBlocks aad.val ++ padBlocks (if ENC then r.2.val else inout.val)).map toPoly) ⦄

/-- The contract required from the Rust wrapper around a VAES update. The
wrapper receives the GHASH state after AAD and consumes only the message. -/
def VaesCipherSpec (ENC : Bool) (kernel : low.x86_64.aes_gcm_vaes.VaesKernel)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (table : low.x86_64.ghash.GhashTable)
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (inout : Slice U8) : Prop :=
  ∀ g : low.x86_64.ghash.Ghash, g.table = table → inout.length < 2 ^ 63 →
    low.x86_64.aes_gcm_vaes.VaesKernel.cipher ENC kernel hk y0 g inout ⦃ r => r.1.table = table ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
      r.1.poly = ghashPoly (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) g.poly
        ((padBlocks (if ENC then r.2.val else inout.val)).map toPoly) ⦄

/-- Hash AAD before invoking the update and join the two parts of GHASH. -/
theorem cipher_spec_of_vaes (ENC : Bool) (kernel : low.x86_64.aes_gcm_vaes.VaesKernel)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (ghash : low.x86_64.ghash.Ghash)
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (aad inout : Slice U8) (haad : aad.length < 2 ^ 61)
    (hin : inout.length < 2 ^ 61) (hg : Hashes (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) ghash.table)
    (hvaes : VaesCipherSpec ENC kernel hk alg kw ghash.table j0 y0 inout)
    (hroute : low.x86_64.aes_gcm.cipher ENC (.Hw hk) ghash y0 aad inout = do
      let g ← low.x86_64.ghash.Ghash.add ghash aad
      low.x86_64.aes_gcm_vaes.VaesKernel.cipher ENC kernel hk y0 g inout) :
    CipherSpec ENC hk alg kw ghash j0 y0 aad inout := by
  rw [CipherSpec, hroute]
  apply WP.spec_bind (hg.add ghash rfl aad (by omega))
  rintro g ⟨hgt, hpre⟩
  apply WP.spec_mono (hvaes g hgt (by omega))
  rintro r ⟨hrt, hout, hhash⟩
  exact ⟨hrt, hout, by rw [hhash, hpre, List.map_append, ghashPoly_append]⟩

/-- Compose any correct cipher branch with the length block and the final
GCTR block that masks the tag. -/
theorem tagged_from_of_cipher (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) {t : low.x86_64.ghash.Clmul} {table : low.x86_64.ghash.GhashTable}
    (hg : HwTable (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) table t) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad inout : Slice U8) (hin : inout.length < 2 ^ 61)
    (hroute : CipherSpec ENC hk alg kw (fresh table) j0 y0 aad inout) :
    low.x86_64.aes_gcm.tagged_from ENC (.Hw hk) table y0 aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
      bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
        (bvs (if ENC then r.2.val else inout.val)))) alg kw ⦄ := by
  have henc : low.x86_64.aes.AesKey.encrypt_block (.Hw hk) y0 ⦃ r =>
      r = storeBytes (aesEncrypt alg kw (loadBytes y0.val)) ⦄ := by
    rw [hw_encrypt_block hk alg kw hkey, WP.spec_ok]
  unfold low.x86_64.aes_gcm.tagged_from
  simp only [hg.clmul, bind_ok, core.num.Usize.div_ceil, show ¬ (16#usize : Usize).val = 0 by decide,
    _root_.dite_false]
  split
  rename_i hm
  step as ⟨total, htotal⟩
  split
  · simp only [Slice.len_val] at htotal
    apply short_spec ENC hk alg kw hkey hg.powers j0 y0 hy aad inout <;> scalar_tac
  all_goals
    simp only [low.x86_64.ghash.Ghash.new, bind_ok]
    apply WP.spec_bind hroute
    rintro ⟨g, out⟩ ⟨hgt, hout, hgh⟩
    simp only [uncurry_apply_pair, poly_zero] at hgt hout hgh ⊢
    have hlen : out.length = inout.length := by
      have := congrArg List.length hout
      rw [List.length_map, length_gctrEncrypt, List.length_map] at this
      exact this
    apply WP.spec_mono (finish_spec hg.hashes (.Hw hk) j0 y0 hy henc g hgt aad out (if ENC then out else inout)
      (by cases ENC <;> simp [hlen]) (by omega) (by cases ENC <;> exact hgh))
    rintro r ⟨rfl, htag⟩
    exact ⟨hlen, hout, by cases ENC <;> exact htag⟩

private theorem cipher_spec_of_by8 (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk) {table : low.x86_64.ghash.GhashTable}
    (hg : Hashes (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) table) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad inout : Slice U8) (haad : aad.length < 2 ^ 61)
    (hin : inout.length < 2 ^ 61)
    (hroute : low.x86_64.aes_gcm.cipher ENC (.Hw hk) (fresh table) y0 aad inout =
      low.x86_64.aes_gcm.by8 ENC hk (fresh table) y0 aad inout) :
    CipherSpec ENC hk alg kw (fresh table) j0 y0 aad inout := by
  rw [CipherSpec, hroute]
  exact by8_spec ENC hk alg kw hkey _ hg j0 y0 hy aad inout (by omega) (by omega)

/-- `tagged_from` with the counter block `j0`, on a table `by8` takes: GCTR
from the block after `j0`, and the tag GCTR from `j0` on `gcm_hash` of the AAD
and ciphertext. -/
theorem tagged_from_spec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t) (table : low.x86_64.ghash.GhashTable)
    (hg : By8Of table t) (j0 : Quad32) (y0 : Std.Array U8 16#usize)
    (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad inout : Slice U8) (haad : aad.length < 2 ^ 61)
    (hin : inout.length < 2 ^ 61) :
    low.x86_64.aes_gcm.tagged_from ENC (.Hw hk) table y0 aad inout ⦃ r =>
      r.2.length = inout.length ∧
      bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
      bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
        (bvs (if ENC then r.2.val else inout.val)))) alg kw ⦄ := by
  have hw := hg.clmulOf.hw (small_toPoly _) ht
  exact tagged_from_of_cipher ENC hk alg kw hkey hw j0 y0 hy aad inout hin
    (cipher_spec_of_by8 ENC hk alg kw hkey hw.hashes j0 y0 hy aad inout haad hin
      (cipher_by8 ENC hk (fresh table) t hg y0 aad inout))

/-- The AVX2 dispatcher uses its update wrapper from 256 bytes and by-8
below. Only the long branch needs the wrapper contract. -/
theorem cipher_avx2_dispatch (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (vaes : low.x86_64.aes_gcm_vaes.VaesKernel) (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (hg : Hashes (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (.VaesAvx2 vaes vale))
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0)
    (aad inout : Slice U8) (haad : aad.length < 2 ^ 61) (hin : inout.length < 2 ^ 61)
    (hvaes : 256#usize ≤ inout.len → VaesCipherSpec ENC vaes hk alg kw (.VaesAvx2 vaes vale) j0 y0 inout) :
    CipherSpec ENC hk alg kw (fresh (.VaesAvx2 vaes vale)) j0 y0 aad inout := by
  by_cases h : 256#usize ≤ inout.len
  · apply cipher_spec_of_vaes ENC vaes hk alg kw _ j0 y0 aad inout haad hin hg (hvaes h)
    simp only [low.x86_64.aes_gcm.cipher,
      low.x86_64.aes_gcm.VAES_AVX2_MINIMUM_CIPHER_LEN, ite_eq_left h]
  · apply cipher_spec_of_by8 ENC hk alg kw hkey hg j0 y0 hy aad inout haad hin
    simp only [low.x86_64.aes_gcm.cipher,
      low.x86_64.aes_gcm.VAES_AVX2_MINIMUM_CIPHER_LEN, bind_ok, ite_eq_right h]

/-- The AVX2 tier's short-message path through `tagged_from` is Vale's GCTR
and GHASH, using the PCLMULQDQ table derived from the VAES key table. -/
theorem tagged_from_avx2_short_spec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.Clmul)
    (ht : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (vaes : low.x86_64.aes_gcm_vaes.VaesKernel) (vale : low.x86_64.aes_gcm_avx.AvxKernel)
    (hl : vaes.lowPowers = t)
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0)
    (aad inout : Slice U8) (haad : aad.length < 2 ^ 61) (hshort : inout.len < 256#usize) :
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
  have hw := hc.hw (small_toPoly _) ht
  apply tagged_from_of_cipher ENC hk alg kw hkey hw j0 y0 hy aad inout hin
  exact cipher_avx2_dispatch ENC hk alg kw hkey vaes vale hw.hashes j0 y0 hy aad inout haad hin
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
    (hg : By8Of table t) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (haad : aad.length < 2 ^ 61)
    (hin : inout.length < 2 ^ 61) :
    low.x86_64.aes_gcm.tagged true (.Hw hk) table nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ (bvs r.2.val, bvs r.1.val) =
        gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ :=
  tagged_seal_of (.Hw hk) alg kw table nonce aad inout fun y0 hy =>
    tagged_from_spec true hk alg kw hkey t ht table hg _ y0 hy aad inout haad hin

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
    (hg : By8Of table t) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (haad : aad.length < 2 ^ 61)
    (hin : inout.length < 2 ^ 61) :
    low.x86_64.aes_gcm.tagged false (.Hw hk) table nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧ ∀ tag : List (BitVec 8),
        gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) tag =
          (bvs r.2.val, bvs r.1.val == tag) ⦄ :=
  tagged_open_of (.Hw hk) alg kw table nonce aad inout fun y0 hy =>
    tagged_from_spec false hk alg kw hkey t ht table hg _ y0 hy aad inout haad hin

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
    simp only [low.x86_64.aes_gcm.VAES_AVX2_MINIMUM_CIPHER_LEN] at *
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
  exact fun haad hin y0 hy => tagged_from_spec true hk alg kw hhk t ht gh hgt _ y0 hy aad inout haad hin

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
  exact fun haad hin y0 hy => tagged_from_spec false hk alg kw hhk t ht gh hgt _ y0 hy aad inout haad hin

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
  · intro haad hmsg y0 hy
    have hc : ClmulOf (.VaesAvx2 vaes kernel) t := .inr (.inr ⟨vaes, kernel, rfl, hl⟩)
    have hw := hc.hw (small_toPoly _) ht
    exact tagged_from_of_cipher true hk alg kw hkey hw _ y0 hy aad inout hmsg
      (cipher_avx2_dispatch true hk alg kw hkey vaes kernel hw.hashes _ y0 hy aad inout haad hmsg (hvaes _ y0 hy))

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
    · intro haad hmsg y0 hy
      have hc : ClmulOf (.VaesAvx2 vaes kernel) t := .inr (.inr ⟨vaes, kernel, rfl, hl⟩)
      have hw := hc.hw (small_toPoly _) ht
      exact tagged_from_of_cipher false hk alg kw hkey hw _ y0 hy aad inout hmsg
        (cipher_avx2_dispatch false hk alg kw hkey vaes kernel hw.hashes _ y0 hy aad inout haad hmsg (hvaes _ y0 hy))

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
