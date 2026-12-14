module
public import Rind.Armv7.AesNohwCtr
public import Rind.Armv7.AesNohwInverse
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# The bitsliced AES's block decryption and CBC

The portable tier's `AesDecKey` holds the cipher's own schedule, which
`Rind.Armv7.AesNohwInverse`'s `InvCipher` runs backwards; `Rind.AesInvCipher`
proves that FIPS 197's equivalent inverse cipher. CBC encryption chains
single blocks; CBC decryption decrypts two blocks a batch, then XORs each
with the ciphertext before it.
-/

namespace rind.armv7

open low.portable.aes_nohw

/-- A keyed schedule decrypts both blocks of a batch with FIPS 197's inverse cipher. -/
theorem decrypt_batch_aes (alg : Algorithm) (kw : List (BitVec 32)) (s : Schedule) (hs : Keyed alg kw s)
    (b : Batch) : s.decrypt_batch b ⦃ r => ∀ i < 2, r.block i = aesDecrypt alg kw (b.block i) ⦄ := by
  have hn : 1 ≤ nr alg ∧ nr alg ≤ 14 := by cases alg <;> decide
  have hr := hs.1
  apply WP.spec_mono (decrypt_batch_spec s b (by omega) (by omega))
  intro r h i hi
  rw [h i hi, aesDecrypt, hs.1, ← invCipher_eq]
  apply invCipher_congr
  intro q hq
  rw [roundKeys_get s i q (by omega), hs.2 q hq i hi, keyToRoundKeys_eq, getElem!_range_map _ (by omega)]

/-- `AesDecKey::new` holds the cipher's schedule for the key. -/
theorem dec_key_new_spec (alg : Algorithm) (key : Slice U8) (h : KeyLen alg key.length) :
    low.portable.aes.AesDecKey.new key ⦃ k => Keyed alg (seqNat8ToSeqNat32LE (key.val.map (·.bv))) k ⦄ := by
  unfold low.portable.aes.AesDecKey.new
  have hn : nr alg ≤ 14 := by cases alg <;> decide
  step with new_spec alg key h as ⟨k, hk, hkq⟩
  step with schedule_spec k (by omega) as ⟨s, hs, hsq⟩
  refine ⟨by rw [hs, hk], fun q hq i hi => ?_⟩
  rw [hsq q (by omega) i hi, hkq q hq]

/-- `AesDecKey::decrypt_block` is FIPS 197's inverse cipher. -/
theorem portable_decrypt_block_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.portable.aes.AesDecKey)
    (hk : Keyed alg kw k) (block : Std.Array U8 16#usize) :
    low.portable.aes.AesDecKey.decrypt_block k block ⦃ r => loadBytes r.val = aesDecrypt alg kw (loadBytes block.val) ⦄ := by
  have hn : 1 ≤ nr alg ∧ nr alg ≤ 14 := by cases alg <;> decide
  unfold low.portable.aes.AesDecKey.decrypt_block
  apply WP.spec_mono (decrypt_block_spec k block (by rw [hk.1]; omega) (by rw [hk.1]; omega))
  intro r h
  rw [← blockQ_load, ← blockQ_load, h, aesDecrypt, hk.1, ← invCipher_eq]
  apply invCipher_congr
  intro q hq
  rw [roundKeys_get k 0 q (by omega), hk.2 q hq 0 (by omega), keyToRoundKeys_eq, getElem!_range_map _ (by omega)]

/-! ## Loops -/

/-- A loop over `iter.start..e` whose body steps the range by one and keeps `P`
of the position. -/
private theorem range_loop {σ β : Type}
    (F : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (e : Usize) (P : Nat → σ → Prop) (Q : β → Prop)
    (hstep : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end = e → it.start.val < e.val →
      P it.start.val s →
      F (it, s) ⦃ r => ∃ it' s', r = .cont (it', s') ∧ it'.start.val = it.start.val + 1 ∧ it'.end = e ∧
        P (it.start.val + 1) s' ⦄)
    (hdone : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end = e → it.start.val = e.val →
      P it.start.val s → F (it, s) ⦃ r => ∃ y, r = .done y ∧ Q y ⦄)
    (it : core.ops.range.Range Usize) (s : σ) (he : it.end = e) (hs : it.start.val ≤ e.val)
    (hP : P it.start.val s) :
    loop F (it, s) ⦃ Q ⦄ := by
  apply loop.spec_decr_nat (fun x => e.val - x.1.start.val)
    (fun x => x.1.end = e ∧ x.1.start.val ≤ e.val ∧ P x.1.start.val x.2)
  · rintro ⟨it0, s0⟩ ⟨he0, hs0, hP0⟩
    simp only at he0 hs0 hP0
    by_cases hlt : it0.start.val < e.val
    · apply WP.spec_mono (hstep it0 s0 he0 hlt hP0)
      rintro r ⟨it', s', rfl, h1, h2, h3⟩
      simp only
      refine ⟨⟨h2, by omega, by rw [h1]; exact h3⟩, by omega⟩
    · apply WP.spec_mono (hdone it0 s0 he0 (by omega) hP0)
      rintro r ⟨y, rfl, hy⟩
      exact hy
  · exact ⟨he, hs, hP⟩

/-- A block whose bytes are two others' XORed loads as their loads XORed. -/
theorem load_xor_of_bytes {r a b : Std.Array U8 16#usize}
    (h : ∀ m < 16, (r.val[m]!).bv = (a.val[m]!).bv ^^^ (b.val[m]!).bv) :
    loadBytes r.val = loadBytes a.val ^^^ loadBytes b.val := by
  have hr : r.val.length = 16 := r.property
  have ha : a.val.length = 16 := a.property
  have hb : b.val.length = 16 := b.property
  apply eq_of_byte_eq; intro k hk
  simp only [byte_xor, loadBytes, byte_leBytesToQuad32 _ hk]
  rw [getElem!_bvs _ (by omega), getElem!_bvs _ (by omega), getElem!_bvs _ (by omega), h k hk]

theorem getElem!_flatMap_arr {α : Type} [Inhabited α] {N : Usize} (hN : 0 < N.val) (l : List (Std.Array α N))
    {j : Nat} (hj : j < N.val * l.length) :
    (l.flatMap (·.val))[j]! = (l[j / N.val]!).val[j % N.val]! := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    have ha : a.val.length = N.val := a.property
    rw [List.flatMap_cons]
    by_cases h : j < N.val
    · rw [getElem!_append_of_lt _ _ (by omega), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getElem!_cons_zero]
    · have hj' : j - N.val < N.val * l.length := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hj; omega
      have e2 : (j - N.val) % N.val = j % N.val := (Nat.mod_eq_sub_mod (by omega)).symm
      rw [getElem!_append_of_ge _ _ (by omega), ha, ih hj',
        show j / N.val = (j - N.val) / N.val + 1 by
          rw [Nat.div_eq_sub_div hN (by omega)],
        List.getElem!_cons_succ, e2]

theorem length_flatMap_arr {α : Type} {N : Usize} (l : List (Std.Array α N)) :
    (l.flatMap (·.val)).length = N.val * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih, Nat.mul_add]; omega

/-! ## CBC encryption -/

/-- The XOR of the chaining block into the next. -/
theorem cbc_encrypt_xor_spec (prev block : Std.Array U8 16#usize) :
    Schedule.cbc_encrypt_loop0_loop0 { start := 0#usize, «end» := 16#usize } prev block ⦃ r =>
      loadBytes r.val = loadBytes block.val ^^^ loadBytes prev.val ⦄ := by
  unfold Schedule.cbc_encrypt_loop0_loop0
  apply range_loop _ 16#usize (fun j (b : Std.Array U8 16#usize) => ∀ m < 16,
    (b.val[m]!).bv = if m < j then (block.val[m]!).bv ^^^ (prev.val[m]!).bv else (block.val[m]!).bv)
  · intro it b he hlt hP
    have hlt : it.start.val < 16 := by simpa using hlt
    unfold Schedule.cbc_encrypt_loop0_loop0.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    step*
    refine ⟨it', _, rfl, hst, by rw [hen, he], ?_⟩
    intro m hm
    rw [a_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
    by_cases h1 : it.start.val = m
    · subst h1
      have e1 : i1.bv = (b.val[it.start.val]!).bv := by rw [i1_post]; simp [hlt]
      have e0 : i.bv = (prev.val[it.start.val]!).bv := by rw [i_post]; simp [hlt]
      rw [ite_eq_left rfl, ite_eq_left (by omega)]
      calc i2.bv = i1.bv ^^^ i.bv := i2_post1
        _ = _ := by rw [e1, e0, hP _ hlt, ite_eq_right (by omega)]
    · rw [ite_eq_right h1, hP _ hm]
      by_cases h2 : m < it.start.val
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · intro it b he hst hP
    unfold Schedule.cbc_encrypt_loop0_loop0.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
    subst ho
    simp only [WP.spec_ok]
    refine ⟨b, rfl, load_xor_of_bytes fun m hm => ?_⟩
    rw [hP _ hm, ite_eq_left (by simp at hst; omega)]
  · rfl
  · simp
  · intro m hm; simp

/-- After `j` blocks, each holds its CBC ciphertext, the rest their
plaintext, and the chaining block is the last ciphertext or the IV. -/
def CbcEncInv (alg : Algorithm) (kw : List (BitVec 32)) (V : Quad32) (b0 : Slice (Std.Array U8 16#usize)) (j : Nat)
    (s : Slice (Std.Array U8 16#usize) × Std.Array U8 16#usize) : Prop :=
  s.1.length = b0.length ∧
  (∀ i < j, loadBytes s.1.val[i]!.val =
    aesEncrypt alg kw (loadBytes b0.val[i]!.val ^^^ if i = 0 then V else loadBytes s.1.val[i - 1]!.val)) ∧
  (∀ i, j ≤ i → s.1.val[i]! = b0.val[i]!) ∧
  loadBytes s.2.val = if j = 0 then V else loadBytes s.1.val[j - 1]!.val

/-- `cbc_encrypt` under a keyed schedule is SP 800-38A's CBC encryption, block
by block. -/
theorem portable_cbc_encrypt_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.portable.aes.AesKey)
    (hk : Keyed alg kw k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.portable.aes_cbc.encrypt k iv blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesEncrypt alg kw (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i - 1]!.val) ⦄ := by
  unfold low.portable.aes_cbc.encrypt low.portable.aes.AesKey.cbc_encrypt Schedule.cbc_encrypt
  unfold Schedule.cbc_encrypt_loop0
  apply range_loop _ (Slice.len blocks) (CbcEncInv alg kw (loadBytes iv.val) blocks)
  · rintro it ⟨bl, pv⟩ he hlt ⟨hl, hdone, hrest, hpv⟩
    simp only at hl hdone hrest hpv
    have hlt' : it.start.val < blocks.length := by simpa using hlt
    have hbl : bl.val.length = blocks.val.length := hl
    have hb' : it.start.val < bl.length := by simp only [Slice.length] at hlt' ⊢; omega
    unfold Schedule.cbc_encrypt_loop0.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    step with Slice.index_usize_spec bl it.start (by scalar_tac) as ⟨blk, hblk⟩
    rw [← getElem!_pos] at hblk
    step with cbc_encrypt_xor_spec pv blk as ⟨b1, hb1⟩
    step with schedule_encrypt_block alg kw k hk.1 (fun q hq => hk.2 q hq 0 (by omega)) b1 as ⟨c, hc⟩
    step with Slice.update_spec bl it.start c (by scalar_tac) as ⟨bl', hbl'⟩
    have hset : ∀ i, bl'.val[i]! = if it.start.val = i then c else bl.val[i]! := fun i => by
      rw [hbl', Slice.set_val_eq, getElem!_set _ _ _ (by omega)]
    have hcj : loadBytes c.val = aesEncrypt alg kw (loadBytes blocks.val[it.start.val]!.val ^^^
        if it.start.val = 0 then loadBytes iv.val else loadBytes bl.val[it.start.val - 1]!.val) := by
      rw [← blockQ_load, hc, blockQ_load, hb1, hblk, hrest _ le_rfl, hpv]
    have hprev : ∀ j, j ≠ it.start.val → bl'.val[j]! = bl.val[j]! := fun j hj => by
      rw [hset, ite_eq_right (Ne.symm hj)]
    refine ⟨it', (bl', c), rfl, hst, by rw [hen, he], ?_, ?_, ?_, ?_⟩
    · dsimp only
      simp only [Slice.length, hbl', Slice.set_val_eq, List.length_set]; exact hl
    · intro i hi
      dsimp only
      have hcur : loadBytes bl'.val[i]!.val = aesEncrypt alg kw (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes bl.val[i - 1]!.val) := by
        by_cases hii : i = it.start.val
        · rw [hset, ite_eq_left hii.symm, hcj, hii]
        · rw [hset, ite_eq_right (Ne.symm hii), hdone i (by omega)]
      rw [hcur]
      by_cases h0 : i = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0, hprev _ (by omega)]
    · intro i hi
      dsimp only
      rw [hset, ite_eq_right (by omega), hrest i (by omega)]
    · dsimp only
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, hset, ite_eq_left rfl]
  · rintro it ⟨bl, pv⟩ he hst hP
    unfold Schedule.cbc_encrypt_loop0.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
    subst ho
    simp only [WP.spec_ok]
    obtain ⟨hl, hdone, -, -⟩ := hP
    have hN : it.start.val = blocks.length := by simpa using hst
    exact ⟨bl, rfl, hl, fun i hi => hdone i (by omega)⟩
  · rfl
  · simp
  · exact ⟨rfl, fun i hi => by simp at hi, fun i _ => rfl, by simp⟩

/-! ## CBC decryption -/

/-- The XOR of the chaining block into block `i` of a chunk. -/
theorem cbc_decrypt_xor_spec (prev : Std.Array U8 16#usize) (chunk : Slice (Std.Array U8 16#usize)) (i : Usize)
    (hi : i.val < chunk.length) :
    Schedule.cbc_decrypt_batch_loop0_loop0 { start := 0#usize, «end» := 16#usize } chunk prev i ⦃ r =>
      r.length = chunk.length ∧
      loadBytes r.val[i.val]!.val = loadBytes chunk.val[i.val]!.val ^^^ loadBytes prev.val ∧
      ∀ k, k ≠ i.val → r.val[k]! = chunk.val[k]! ⦄ := by
  have hil : i.val < chunk.val.length := hi
  unfold Schedule.cbc_decrypt_batch_loop0_loop0
  apply range_loop _ 16#usize (fun j (c : Slice (Std.Array U8 16#usize)) => c.length = chunk.length ∧
    (∀ k, k ≠ i.val → c.val[k]! = chunk.val[k]!) ∧ ∀ m < 16, ((c.val[i.val]!).val[m]!).bv =
      if m < j then ((chunk.val[i.val]!).val[m]!).bv ^^^ (prev.val[m]!).bv else ((chunk.val[i.val]!).val[m]!).bv)
  · rintro it c he hlt ⟨hl, hother, hP⟩
    have hlt : it.start.val < 16 := by simpa using hlt
    have hcl : c.val.length = chunk.val.length := hl
    unfold Schedule.cbc_decrypt_batch_loop0_loop0.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    step*
    refine ⟨it', _, rfl, hst, by rw [hen, he], ?_, ?_, ?_⟩
    · simp_all [Slice.length]
    · intro k hk
      simp only [index_mut_back_post, Slice.set_val_eq]
      rw [getElem!_set _ _ _ (by omega), ite_eq_right (Ne.symm hk), hother k hk]
    · intro m hm
      simp only [index_mut_back_post, Slice.set_val_eq]
      rw [getElem!_set _ _ _ (by omega), ite_eq_left rfl, a2_post, Std.Array.set_val_eq,
        getElem!_set _ _ _ (by simp; omega)]
      by_cases h1 : it.start.val = m
      · subst h1
        have e1 : i1.bv = (prev.val[it.start.val]!).bv := by rw [i1_post]; simp [hlt]
        have e2 : i2.bv = ((c.val[i.val]!).val[it.start.val]!).bv := by
          subst a_post; rw [i2_post]; simp [hlt, hil, hcl]
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        calc i3.bv = i2.bv ^^^ i1.bv := i3_post1
          _ = _ := by rw [e1, e2, hP _ hlt, ite_eq_right (by omega)]
      · rw [ite_eq_right h1, a1_post, ← getElem!_pos, hP _ hm]
        by_cases h2 : m < it.start.val
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · rintro it c he hst ⟨hl, hother, hP⟩
    unfold Schedule.cbc_decrypt_batch_loop0_loop0.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
    subst ho
    simp only [WP.spec_ok]
    refine ⟨c, rfl, hl, load_xor_of_bytes fun m hm => ?_, hother⟩
    rw [hP _ hm, ite_eq_left (by simp at hst; omega)]
  · rfl
  · simp
  · exact ⟨rfl, fun _ _ => rfl, fun m hm => by simp⟩

/-- CBC's plaintext block `i` from the decrypted blocks `ds` of the
ciphertext `bs`, chained from `V`. -/
def cbcPlainAt (V : Quad32) (ds bs : List (Std.Array U8 16#usize)) (i : Nat) : Quad32 :=
  loadBytes ds[i]!.val ^^^ if i = 0 then V else loadBytes bs[i - 1]!.val

theorem cbc_decrypt_batch_loop_spec (prev : Std.Array U8 16#usize) (ds bs : Slice (Std.Array U8 16#usize))
    (copy : Std.Array (Std.Array U8 16#usize) 2#usize) (hl : ds.length = bs.length) (hn : bs.length ≤ 2)
    (hcopy : ∀ i < bs.length, copy.val[i]! = bs.val[i]!) :
    Schedule.cbc_decrypt_batch_loop0 { start := 0#usize, «end» := Slice.len ds } ds copy prev ⦃ pv out =>
      out.length = bs.length ∧
      (∀ i < bs.length, loadBytes out.val[i]!.val = cbcPlainAt (loadBytes prev.val) ds.val bs.val i) ∧
      loadBytes pv.val = if bs.length = 0 then loadBytes prev.val else loadBytes bs.val[bs.length - 1]!.val ⦄ := by
  unfold Schedule.cbc_decrypt_batch_loop0
  apply range_loop _ (Slice.len ds) (fun j (s : Slice (Std.Array U8 16#usize) × Std.Array U8 16#usize) =>
    s.1.length = bs.length ∧
    (∀ i < j, loadBytes s.1.val[i]!.val = cbcPlainAt (loadBytes prev.val) ds.val bs.val i) ∧
    (∀ i, j ≤ i → s.1.val[i]! = ds.val[i]!) ∧
    loadBytes s.2.val = if j = 0 then loadBytes prev.val else loadBytes bs.val[j - 1]!.val)
  · rintro it ⟨c, pv⟩ he hlt ⟨hcl, hdone, hrest, hpv⟩
    simp only at hcl hdone hrest hpv
    have hlt' : it.start.val < bs.length := by simp only [Slice.length] at hl ⊢; simp at hlt; omega
    unfold Schedule.cbc_decrypt_batch_loop0.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    step with cbc_decrypt_xor_spec pv c it.start (by omega) as ⟨c1, hc1l, hc1, hc1o⟩
    step with Array.index_usize_spec copy it.start (by simp; omega) as ⟨p1, hp1⟩
    rw [← getElem!_pos, hcopy _ hlt'] at hp1
    refine ⟨it', (c1, p1), rfl, hst, by rw [hen, he], ?_, ?_, ?_, ?_⟩
    · show c1.length = _; omega
    · intro i hi
      show loadBytes c1.val[i]!.val = _
      by_cases hii : i = it.start.val
      · subst hii
        rw [hc1, hrest _ le_rfl, hpv, cbcPlainAt]
      · rw [hc1o i hii, hdone i (by omega)]
    · intro i hi
      show c1.val[i]! = _
      rw [hc1o i (by omega), hrest i (by omega)]
    · show loadBytes p1.val = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, hp1]
  · rintro it ⟨c, pv⟩ he hst ⟨hcl, hdone, -, hpv⟩
    unfold Schedule.cbc_decrypt_batch_loop0.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
    subst ho
    simp only [WP.spec_ok]
    have hN : it.start.val = bs.length := by simp only [Slice.length] at hl ⊢; simp at hst; omega
    refine ⟨(pv, c), rfl, hcl, fun i hi => hdone i (by omega), ?_⟩
    rw [hpv, hN]
  · rfl
  · simp
  · exact ⟨hl, fun i hi => by simp at hi, fun i _ => rfl, by simp⟩

/-- `cbc_decrypt_batch` decrypts up to two blocks in CBC mode, chained from
`prev`, and returns the last ciphertext block. -/
theorem cbc_decrypt_batch_spec (alg : Algorithm) (kw : List (BitVec 32)) (s : Schedule) (hk : Keyed alg kw s)
    (prev : Std.Array U8 16#usize) (chunk : Slice (Std.Array U8 16#usize)) (hn : chunk.length ≤ 2) :
    s.cbc_decrypt_batch prev chunk ⦃ pv out =>
      out.length = chunk.length ∧
      (∀ i < chunk.length, loadBytes out.val[i]!.val = aesDecrypt alg kw (loadBytes chunk.val[i]!.val) ^^^
        if i = 0 then loadBytes prev.val else loadBytes chunk.val[i - 1]!.val) ∧
      loadBytes pv.val = if chunk.length = 0 then loadBytes prev.val
        else loadBytes chunk.val[chunk.length - 1]!.val ⦄ := by
  have hcl : chunk.val.length ≤ 2 := hn
  unfold Schedule.cbc_decrypt_batch
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 2#usize (Std.Array.repeat 16#usize 0#u8))
    { «end» := Slice.len chunk } (by scalar_tac) as ⟨cs, back, hcs, hcsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ cs chunk (by rw [hcsl]; simp) as ⟨cs1, hcs1⟩
  step with to_batch_spec chunk hcl as ⟨b, hb⟩
  step with decrypt_batch_aes alg kw s hk b as ⟨b1, hb1⟩
  step with from_batch_spec chunk b1 hcl as ⟨ds, hdsl, hds⟩
  have hcopy : ∀ i < chunk.length, (back cs1).val[i]! = chunk.val[i]! := by
    intro i hi
    have hi' : i < chunk.val.length := hi
    rw [hback, List.getElem!_setSlice!_middle _ _ _ _
      ⟨by omega, by simp [hcs1]; omega, by simp [Std.Array.repeat_val]; omega⟩, hcs1]
    simp
  apply WP.spec_mono (cbc_decrypt_batch_loop_spec prev ds chunk (back cs1) hdsl hn hcopy)
  rintro ⟨pv, out⟩ ⟨hol, ho, hpv⟩
  refine ⟨hol, fun i hi => ?_, hpv⟩
  have hi' : i < chunk.val.length := hi
  rw [ho i hi, cbcPlainAt, ← blockQ_load ds.val[i]!, hds i (by omega), hb1 i (by omega), hb i hi', blockQ_load]

/-- CBC's plaintext block `i` of the ciphertext `bs` under the inverse
cipher `D`, chained from `V`. -/
def cbcDec (D : Quad32 → Quad32) (V : Quad32) (bs : List (Std.Array U8 16#usize)) (i : Nat) : Quad32 :=
  D (loadBytes bs[i]!.val) ^^^ if i = 0 then V else loadBytes bs[i - 1]!.val

/-- The loop over whole pairs of blocks. -/
theorem cbc_decrypt_loop_spec (alg : Algorithm) (kw : List (BitVec 32)) (s : Schedule) (hk : Keyed alg kw s)
    (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (chunks : Slice (Std.Array (Std.Array U8 16#usize) 2#usize))
    (hblk : ∀ q < chunks.length, ∀ t < 2, (chunks.val[q]!).val[t]! = blocks.val[2 * q + t]!) :
    Schedule.cbc_decrypt_loop { start := 0#usize, «end» := Slice.len chunks } s iv chunks ⦃ pv chs =>
      chs.length = chunks.length ∧
      (∀ q < chunks.length, ∀ t < 2, loadBytes ((chs.val[q]!).val[t]!).val =
        cbcDec (aesDecrypt alg kw) (loadBytes iv.val) blocks.val (2 * q + t)) ∧
      loadBytes pv.val = if chunks.length = 0 then loadBytes iv.val
        else loadBytes blocks.val[2 * chunks.length - 1]!.val ⦄ := by
  unfold Schedule.cbc_decrypt_loop
  apply range_loop _ (Slice.len chunks)
    (fun n (x : Std.Array U8 16#usize × Slice (Std.Array (Std.Array U8 16#usize) 2#usize)) =>
      x.2.length = chunks.length ∧
      (∀ q < n, ∀ t < 2, loadBytes ((x.2.val[q]!).val[t]!).val =
        cbcDec (aesDecrypt alg kw) (loadBytes iv.val) blocks.val (2 * q + t)) ∧
      (∀ q, n ≤ q → x.2.val[q]! = chunks.val[q]!) ∧
      loadBytes x.1.val = if n = 0 then loadBytes iv.val else loadBytes blocks.val[2 * n - 1]!.val)
  · rintro it ⟨pv, chs⟩ he hlt ⟨hl, hdone, hrest, hpv⟩
    dsimp only at hl hdone hrest hpv ⊢
    have hlt' : it.start.val < chunks.length := by simpa using hlt
    have hcl : chs.val.length = chunks.val.length := hl
    unfold Schedule.cbc_decrypt_loop.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    have hb' : it.start.val < chs.length := by simp only [Slice.length] at hlt' ⊢; omega
    step with Slice.index_mut_usize_spec chs it.start (by scalar_tac) as ⟨a, imb, ha, himb⟩
    rw [← getElem!_pos, hrest _ le_rfl] at ha
    simp only [lift, Std.Array.to_slice_mut, bind_ok]
    have hal : (Std.Array.to_slice a).length ≤ 2 := by simp [Std.Array.to_slice, Slice.length]
    step with cbc_decrypt_batch_spec alg kw s hk pv (Std.Array.to_slice a) hal as ⟨p1, s1, hs1l, hs1, hp1⟩
    have hsl : (Std.Array.to_slice a).length = 2 := by simp [Std.Array.to_slice, Slice.length]
    have hav : ∀ t < 2, (Std.Array.to_slice a).val[t]! = blocks.val[2 * it.start.val + t]! := by
      intro t ht
      simp only [Std.Array.to_slice, Slice.from_val]
      rw [ha, hblk _ hlt' t ht]
    have hfs : (Std.Array.from_slice a s1).val = s1.val := by
      simp [Std.Array.from_slice, show s1.val.length = 2 from by rw [← hsl]; exact hs1l]
    have hset : ∀ q, (imb (Std.Array.from_slice a s1)).val[q]! =
        if it.start.val = q then Std.Array.from_slice a s1 else chs.val[q]! := fun q => by
      simp only [himb, Slice.set_val_eq]; rw [getElem!_set _ _ _ (by omega)]
    refine ⟨it', (p1, imb (Std.Array.from_slice a s1)), rfl, hst, by rw [hen, he], ?_, ?_, ?_, ?_⟩
    · show (imb _).length = _
      simp only [Slice.length, himb, Slice.set_val_eq, List.length_set]; exact hl
    · intro q hq t ht
      show loadBytes (((imb _).val[q]!).val[t]!).val = _
      by_cases hqi : q = it.start.val
      · rw [hset, ite_eq_left hqi.symm, hfs, hs1 t (by omega), hav t ht, cbcDec, hqi]
        congr 1
        by_cases ht0 : t = 0
        · subst ht0
          rw [ite_eq_left rfl, hpv]
          by_cases hs0 : it.start.val = 0
          · rw [ite_eq_left hs0, ite_eq_left (by omega)]
          · rw [ite_eq_right hs0, ite_eq_right (by omega), show 2 * it.start.val + 0 - 1 = 2 * it.start.val - 1 by omega]
        · have ht1 : t = 1 := by omega
          subst ht1
          rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_self, hav 0 (by omega),
            show 2 * it.start.val + 1 - 1 = 2 * it.start.val + 0 by omega]
      · rw [hset, ite_eq_right (Ne.symm hqi), hdone q (by omega) t ht]
    · intro q hq
      show (imb _).val[q]! = _
      rw [hset, ite_eq_right (by omega), hrest q (by omega)]
    · show loadBytes p1.val = _
      rw [hp1, ite_eq_right (by omega), ite_eq_right (by omega), hsl, hav 1 (by omega),
        show 2 * (it.start.val + 1) - 1 = 2 * it.start.val + 1 by omega]
  · rintro it ⟨pv, chs⟩ he hst ⟨hl, hdone, -, hpv⟩
    unfold Schedule.cbc_decrypt_loop.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
    subst ho
    simp only [WP.spec_ok]
    have hN : it.start.val = chunks.length := by simpa using hst
    refine ⟨(pv, chs), rfl, hl, fun q hq => hdone q (by omega), ?_⟩
    rw [hpv, hN]
  · rfl
  · simp
  · exact ⟨rfl, fun q hq => by simp at hq, fun q _ => rfl, by simp⟩

/-- `cbc_decrypt` under a keyed schedule is SP 800-38A's CBC decryption, block
by block. -/
theorem portable_cbc_decrypt_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.portable.aes.AesDecKey)
    (hk : Keyed alg kw k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.portable.aes_cbc.decrypt k iv blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = aesDecrypt alg kw (loadBytes blocks.val[i]!.val) ^^^
        if i = 0 then loadBytes iv.val else loadBytes blocks.val[i - 1]!.val ⦄ := by
  have hbl : blocks.length ≤ Usize.max := Slice.length_ineq blocks
  unfold low.portable.aes_cbc.decrypt low.portable.aes.AesDecKey.cbc_decrypt Schedule.cbc_decrypt
  step with as_chunks_mut_spec 2#usize (by decide) blocks as ⟨chunks, tail, back, hcn, hch, htl, hback⟩
  replace hch : ∀ i (h : i < chunks.val.length), (chunks.val[i]).val = (blocks.val.drop (i * 2)).take 2 := hch
  replace htl : tail.val = blocks.val.drop (blocks.length / 2 * 2) := htl
  have hC : chunks.val.length = blocks.val.length / 2 := hcn
  have hT : tail.val.length = blocks.val.length - blocks.val.length / 2 * 2 := by
    rw [htl, List.length_drop]
  have hblk : ∀ q < chunks.length, ∀ t < 2, (chunks.val[q]!).val[t]! = blocks.val[2 * q + t]! := by
    intro q hq t ht
    have hq' : q < chunks.val.length := hq
    rw [getElem!_pos chunks.val q hq', hch q hq']
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, ht, ite_true,
      show q * 2 + t = 2 * q + t by omega]
  step with cbc_decrypt_loop_spec alg kw k hk iv blocks chunks hblk as ⟨pv, chs, hchl, hchs, hpv⟩
  have hchl' : chs.val.length = blocks.val.length / 2 := by rw [← hC]; exact hchl
  have hfm : ∀ l : List (Std.Array (Std.Array U8 16#usize) 2#usize), (l.flatMap (·.val)).length = 2 * l.length :=
    fun l => length_flatMap_arr l
  have hflat : ∀ t : type_of% tail, t.val.length = tail.val.length →
      (back (chs, t)).val = chs.val.flatMap (·.val) ++ t.val := by
    intro t ht
    apply hback
    rw [List.length_append, hfm, ht, hchl', hT]
    simp only [Slice.length] at hbl
    omega
  have hfl : ∀ i < 2 * chs.val.length,
      loadBytes (chs.val.flatMap fun x : Std.Array (Std.Array U8 16#usize) 2#usize => x.val)[i]!.val =
        cbcDec (aesDecrypt alg kw) (loadBytes iv.val) blocks.val i := by
    intro i hi
    have h := hchs (i / 2) (by simp only [Slice.length]; omega) (i % 2) (by omega)
    rw [show 2 * (i / 2) + i % 2 = i by omega] at h
    rw [getElem!_flatMap_arr (N := 2#usize) (by decide) chs.val hi]
    exact h
  step with core.slice.Slice.is_empty_spec tail as ⟨e, he⟩
  by_cases ht0 : tail.val.length = 0
  · have he1 : e = true := by simpa [Slice.length, ht0] using he
    subst he1
    simp only [↓reduceIte, WP.spec_ok]
    refine ⟨?_, fun i hi => ?_⟩
    · show (back (chs, tail)).val.length = blocks.val.length
      rw [hflat tail rfl, List.length_append, hfm, hchl', ht0]
      omega
    · have hi' : i < blocks.val.length := hi
      rw [hflat tail rfl, getElem!_append_left' _ _ (by rw [hfm, hchl']; omega),
        hfl i (by omega), cbcDec]
  · have he0 : e = false := by simpa [Slice.length, ht0] using he
    subst he0
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htl1 : tail.val.length = 1 := by omega
    step with cbc_decrypt_batch_spec alg kw k hk pv tail (by show tail.val.length ≤ 2; omega)
      as ⟨p2, t1, ht1l, ht1, _⟩
    have ht1l' : t1.val.length = tail.val.length := ht1l
    refine ⟨?_, fun i hi => ?_⟩
    · show (back (chs, t1)).val.length = blocks.val.length
      rw [hflat t1 ht1l', List.length_append, hfm, hchl', ht1l']
      omega
    · have hi' : i < blocks.val.length := hi
      rw [hflat t1 ht1l']
      by_cases hib : i < 2 * chs.val.length
      · rw [getElem!_append_left' _ _ (by rw [hfm]; omega), hfl i hib, cbcDec]
      · have hi2 : i = 2 * chs.val.length := by omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [hfm]; omega),
          ← List.getElem!_eq_getElem?_getD, hfm, show i - 2 * chs.val.length = 0 by omega,
          ht1 0 (by show 0 < tail.val.length; omega), ite_eq_left rfl, hpv]
        have htb : tail.val[0]! = blocks.val[i]! := by
          rw [htl, List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
          congr 1; simp only [Slice.length]; omega
        rw [htb]
        congr 1
        by_cases hc0 : chunks.length = 0
        · rw [ite_eq_left hc0, ite_eq_left (by simp only [Slice.length] at hc0; omega)]
        · rw [ite_eq_right hc0, ite_eq_right (by simp only [Slice.length] at hc0; omega)]
          congr 3; simp only [Slice.length]; omega

end rind.armv7
