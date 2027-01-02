module
public import Rind.X86_64.Aes.Funs
public import Rind.X86_64.AesGcmAead
public import Rind.GcmStreamProof
public import Rind.Loop
public import Rind.Parts
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.gcm
open rind.vale hiding xorBytes

/-!
# Incremental AES-GCM's translated steps

Aeneas translates `GcmSealer`'s state and the three steps over it, which take
the key as an argument. Each step keeps `GcmStreamProof`'s invariant for any
key whose translated CTR and GHASH methods meet `Correct`.
-/

namespace rind.x86_64.aes.mid.gcm_sealer

private theorem setSlice!_eq {α : Type _} (l t : List α) (i : Nat) (h : i + t.length ≤ l.length) :
    l.setSlice! i t = l.take i ++ t ++ l.drop (i + t.length) := by
  simp only [List.setSlice!, show min t.length (l.length - i) = t.length by omega, List.take_length]

theorem padded_spec (bytes : Slice U8) (h : bytes.length ≤ 16) :
    mid.gcm_sealer.padded bytes ⦃ b => b.val = pad bytes.val ⦄ := by
  unfold mid.gcm_sealer.padded
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨s1, hs1⟩
  rw [hback, hs1]
  have hl : bytes.val.length ≤ 16 := h
  rw [setSlice!_eq _ _ _ (by simp; omega)]
  simp only [Array.repeat_val, List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, pad]
  rfl

private theorem xorBytes_getElem! (a b : Bytes) (j : Nat) (h : j < a.length) (hb : a.length ≤ b.length) :
    (xorBytes a b)[j]! = ⟨a[j]!.bv ^^^ b[j]!.bv⟩ := by
  rw [getElem!_pos _ j (by simp [xorBytes]; omega), getElem!_pos a j h, getElem!_pos b j (by omega)]
  simp [xorBytes]

/-- The saved stream from `offset` on encrypts `input`, which also overwrites it. -/
theorem xor_saved_block_spec (input : Slice U8) (block : Block) (offset : Usize)
    (h : offset.val + input.length ≤ 16) :
    mid.gcm_sealer.xor_saved_block input block offset ⦃ r =>
      r.1.val = xorBytes input.val (block.val.drop offset.val) ∧
      r.2.val = block.val.take offset.val ++ xorBytes input.val (block.val.drop offset.val) ++
        block.val.drop (offset.val + input.length) ⦄ := by
  have hbl : block.val.length = 16 := block.property
  have hil : input.val.length = input.length := rfl
  unfold mid.gcm_sealer.xor_saved_block mid.gcm_sealer.xor_saved_block_loop
  apply loop.spec_decr_nat (fun p => input.length - p.2.2.val)
    (fun p => p.2.2.val ≤ input.length ∧ p.1.length = input.length ∧
      (∀ j < input.length, p.1.val[j]! = if j < p.2.2.val
        then ⟨input.val[j]!.bv ^^^ block.val[offset.val + j]!.bv⟩ else input.val[j]!) ∧
      (∀ j < 16, p.2.1.val[j]! = if offset.val ≤ j ∧ j < offset.val + p.2.2.val
        then ⟨input.val[j - offset.val]!.bv ^^^ block.val[j]!.bv⟩ else block.val[j]!))
  · rintro ⟨inp, blk, i⟩ ⟨hi, hil', hinp, hblk⟩
    simp only at hi hil' hinp hblk ⊢
    have hblkl : blk.val.length = 16 := blk.property
    unfold mid.gcm_sealer.xor_saved_block_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < input.length := by rw [← hil']; exact hlt
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5, hi5bv⟩
      step as ⟨inp1, hinp1⟩
      step as ⟨i6, hi6⟩
      step as ⟨a, ha⟩
      step as ⟨i7, hi7⟩
      have h3 : i3 = block.val[offset.val + i.val]! := by
        rw [hi3, ← getElem!_pos, hi2, hblk _ (by omega), ite_eq_right (by omega)]
      have h4 : i4 = input.val[i.val]! := by
        rw [hi4, ← getElem!_pos, hinp _ hlt', ite_eq_right (by omega)]
      have h5 : i5 = ⟨input.val[i.val]!.bv ^^^ block.val[offset.val + i.val]!.bv⟩ := by
        rw [UScalar.eq_equiv_bv_eq, hi5bv, h3, h4]
      have hinp1v : inp1.val = inp.val.set i.val i5 := by rw [hinp1, Slice.set_val_eq]
      have h6 : i6 = i5 := by
        rw [hi6, ← getElem!_pos, hinp1v, rind.Loop.getElem!_set_self _ _ _ (by simp [Slice.length] at hil'; omega)]
      refine ⟨by omega, by simp [Slice.length, hinp1v] at hil' ⊢; omega, fun j hj => ?_, fun j hj => ?_, by omega⟩
      · rw [hinp1v]
        by_cases hji : j = i.val
        · subst hji
          rw [rind.Loop.getElem!_set_self _ _ _ (by simp [Slice.length] at hil'; omega), ite_eq_left (by omega), h5]
        · rw [rind.Loop.getElem!_set_ne _ _ _ _ (Ne.symm hji), hinp j hj]
          split_ifs <;> first | rfl | (exfalso; omega)
      · rw [ha, Array.set_val_eq]
        by_cases hji : j = i2.val
        · rw [hji, rind.Loop.getElem!_set_self _ _ _ (by omega), ite_eq_left (by omega), h6, h5, hi2]
          simp
        · rw [rind.Loop.getElem!_set_ne _ _ _ _ (Ne.symm hji), hblk j hj]
          split_ifs <;> first | rfl | (exfalso; omega)
    · rename_i hge
      have hi' : i.val = input.length := by
        have : ¬ i.val < inp.length := by simpa using hge
        omega
      simp only [WP.spec_ok]
      rw [hi'] at hinp hblk
      have hxl : (xorBytes input.val (block.val.drop offset.val)).length = input.length := by
        simp [xorBytes]; omega
      refine ⟨List.ext_getElem (by simp [Slice.length] at hil' ⊢; omega) fun j h1 h2 => ?_,
        List.ext_getElem (by simp [List.length_append, hxl]; omega) fun j h1 h2 => ?_⟩
      · have hj : j < input.length := by simp [Slice.length] at hil'; omega
        rw [← getElem!_pos, ← getElem!_pos, hinp j hj, ite_eq_left hj,
          xorBytes_getElem! _ _ _ (by omega) (by simp; omega), List.getElem!_drop]
      · have hj : j < 16 := by simpa using h1
        rw [← getElem!_pos, ← getElem!_pos, hblk j hj]
        by_cases hlo : j < offset.val
        · rw [ite_eq_right (by omega), List.append_assoc, getElem!_append_of_lt _ _ (by simp; omega),
            List.getElem!_take_of_lt _ _ _ hlo]
        by_cases hhi : j < offset.val + input.length
        · rw [ite_eq_left (by omega), getElem!_append_of_lt _ _ (by simp [hxl]; omega),
            getElem!_append_of_ge _ _ (by simp; omega),
            xorBytes_getElem! _ _ _ (by simp; omega) (by simp; omega), List.getElem!_drop]
          simp only [List.length_take, show min offset.val block.val.length = offset.val by omega,
            show offset.val + (j - offset.val) = j by omega]
        · rw [ite_eq_right (by omega), getElem!_append_of_ge _ _ (by simp [hxl]; omega), List.getElem!_drop]
          simp only [List.length_append, List.length_take, hxl,
            show min offset.val block.val.length = offset.val by omega]
          congr 1
          omega
  · refine ⟨by simp, rfl, fun j hj => by simp, fun j hj => by simp⟩

theorem chunk_blocks_eq : mid.gcm_sealer.CHUNK_BLOCKS = 192#usize := by
  unfold mid.gcm_sealer.CHUNK_BLOCKS; rfl

variable {cap : Nat}

/-- Whole blocks at a boundary encrypt and hash a chunk at a time, where
the key has no kernel for both. -/
theorem crypt_blocks_loop_spec {d : Spec} (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g)
      (mid.aes_gcm.AesGcm.seal_blocks g d.nonce))
    (counter : U32) (xi : Block) (blocks : Slice U8) (b : Bytes) {c : Bytes}
    (hs : Boundary d ⟨counter.val, xi, b⟩ c) (hb : blocks.length % 16 = 0) :
    mid.gcm_sealer.crypt_blocks_loop g d.nonce counter xi blocks 0#usize ⦃ r =>
      Output d (16 + c.length) blocks.val r.2.2.val ∧
      Boundary d ⟨r.1.val, r.2.1, b⟩ (c ++ r.2.2.val) ⦄ := by
  have hbl : blocks.val.length = blocks.length := rfl
  unfold mid.gcm_sealer.crypt_blocks_loop
  apply loop.spec_decr_nat (fun p => blocks.length - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ blocks.length ∧ p.2.2.2.val % 16 = 0 ∧ p.2.2.1.length = blocks.length ∧
      ∃ out : Bytes, out.length = p.2.2.2.val ∧ p.2.2.1.val = out ++ blocks.val.drop p.2.2.2.val ∧
        Output d (16 + c.length) (blocks.val.take p.2.2.2.val) out ∧
        Boundary d ⟨p.1.val, p.2.1, b⟩ (c ++ out))
  · rintro ⟨cu, x, blk, done⟩ ⟨hd, hdm, hblk, out, hol, hv, ho, hbd⟩
    simp only at hd hdm hblk hol hv ho hbd ⊢
    unfold mid.gcm_sealer.crypt_blocks_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : done.val < blocks.length := by rw [← hblk]; exact hlt
      simp only [chunk_blocks_eq]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨n, hn⟩
      have hn' : n.val = min (blocks.length - done.val) 3072 := by
        rw [hn, core.cmp.impls.OrdUsize.min_val, hi3, hi2, Slice.len_val, hblk]
      step as ⟨s, back0, hsv, hsl, hback0⟩
      have hsv' : s.val = blocks.val.drop done.val := by rw [hsv, hv, List.drop_left' hol]
      step as ⟨chunk, back, hcv, hcl, hback⟩
      have hchunk : chunk.val = (blocks.val.drop done.val).take n.val := by
        rw [hcv, List.slice, hsv', List.drop_zero, Nat.sub_zero]
      apply WP.spec_bind (hbd.ctr h cu rfl chunk (by rw [hcl]; omega))
      intro chunk1 hc1
      have hc1l : chunk1.val.length = n.val := by rw [hc1.1, ← hcl]
      apply WP.spec_bind (as_blocks chunk1 (by rw [hc1l]; omega))
      rintro ⟨bs, rest⟩ ⟨hbs, -⟩
      simp only at hbs ⊢
      apply WP.spec_bind (h.ghash x bs (by rw [hbs]; exact chunk1.property) (by rw [hbs, hc1l]; have := h.chunk; omega))
      intro x1 hx1
      rw [hbs] at hx1
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨cu1, hcu1⟩
      step as ⟨done2, hd2⟩
      have hn6 : i6.val = n.val / 16 := by
        rw [hi6, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hi5]
        exact Nat.mod_eq_of_lt (by omega)
      have hbl : blocks.val.length = blocks.length := rfl
      have hbv : (back0 (back chunk1)).val = (out ++ chunk1.val) ++ blocks.val.drop done2.val := by
        have hs1 : (back chunk1).val = chunk1.val ++ blocks.val.drop done2.val := by
          rw [hback, setSlice!_eq _ _ _ (by rw [hsv', List.length_drop, hc1l]; omega), hsv',
            List.drop_drop, hc1l, hd2]
          simp only [List.take_zero, List.nil_append, Nat.zero_add]
        have hs1l : (back chunk1).val.length = blocks.length - done.val := by
          rw [hs1, List.length_append, List.length_drop, hc1l, hd2]; omega
        have hblkl : blk.val.length = blocks.length := hblk
        have ht : blk.val.take done.val = out := by rw [hv, List.take_left' hol]
        have hd : blk.val.drop (done.val + (back chunk1).val.length) = [] :=
          List.drop_eq_nil_of_le (by rw [hs1l]; omega)
        rw [hback0, setSlice!_eq _ _ _ (by rw [hs1l]; omega), ht, hd, hs1, List.append_nil,
          List.append_assoc]
      refine ⟨by omega, by omega, by simp [Slice.length, hbv, hc1l]; omega,
        ⟨out ++ chunk1.val, by simp [hol, hc1l]; omega, hbv, ?_, ?_⟩, by omega⟩
      · have hsplit : blocks.val.take done2.val = blocks.val.take done.val ++ chunk.val := by
          rw [hchunk, ← List.take_add, hd2]
        rw [hsplit]
        apply ho.append
        simpa only [List.length_take, show min done.val blocks.val.length = done.val by omega,
          List.length_append, hol, Nat.add_assoc] using hc1
      · rw [hcu1, core.num.U32.wrapping_add_val_eq, hn6, ← List.append_assoc]
        simp only [UScalar.size, UScalarTy.numBits]
        exact hbd.extend chunk1.val (n.val / 16) (by omega) x1 hx1 b
    · rename_i hge
      have hd' : done.val = blocks.length := by
        have : ¬ done.val < blk.length := by simpa using hge
        omega
      simp only [WP.spec_ok]
      rw [hd', List.take_of_length_le (by omega)] at ho
      rw [hd', List.drop_eq_nil_of_le (by omega), List.append_nil] at hv
      rw [hv]
      exact ⟨ho, hbd⟩
  · exact ⟨by simp, by simp, rfl, [], rfl, by simp, Output.nil, by simpa using hs⟩

/-- Whole blocks at a boundary encrypt and hash, in one pass or by chunks. -/
theorem crypt_blocks_spec {d : Spec} (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g)
      (mid.aes_gcm.AesGcm.seal_blocks g d.nonce))
    (counter : U32) (xi : Block) (blocks : Slice U8) (b : Bytes) {c : Bytes}
    (hs : Boundary d ⟨counter.val, xi, b⟩ c) (hb : blocks.length % 16 = 0) (hl : blocks.length ≤ limit) :
    mid.gcm_sealer.crypt_blocks g d.nonce counter xi blocks ⦃ r =>
      Output d (16 + c.length) blocks.val r.2.2.val ∧
      Boundary d ⟨r.1.val, r.2.1, b⟩ (c ++ r.2.2.val) ⦄ := by
  unfold mid.gcm_sealer.crypt_blocks
  apply WP.spec_bind (hs.fused h counter rfl blocks hb hl b)
  rintro ⟨done, x, out⟩ hr
  cases done
  · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at hr ⊢
    obtain ⟨rfl, rfl⟩ := hr
    exact crypt_blocks_loop_spec g h counter _ _ b hs hb
  · simp only [ite_true] at hr
    simp only [uncurry_apply_pair, ite_true]
    obtain ⟨ho, hbd⟩ := hr
    have hol : out.length = blocks.length := ho.1
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨cu, hcu⟩
    refine ⟨ho, ?_⟩
    have hi : i2.val = blocks.length / 16 := by
      rw [hi2, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hi1, Slice.len_val, hol]
      exact Nat.mod_eq_of_lt (by unfold limit at hl; omega)
    rw [hcu, core.num.U32.wrapping_add_val_eq, hi]
    simpa only [UScalar.size, UScalarTy.numBits] using hbd

/-- No blocks leave the counter and the hash as they are. -/
theorem crypt_blocks_nil {d : Spec} (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g)
      (mid.aes_gcm.AesGcm.seal_blocks g d.nonce))
    (counter : U32) (xi : Block) (blocks : Slice U8) (hz : blocks.length = 0) :
    mid.gcm_sealer.crypt_blocks g d.nonce counter xi blocks ⦃ r =>
      r.1 = counter ∧ poly r.2.1 = poly xi ∧ r.2.2.val = [] ⦄ := by
  have hv : blocks.val = [] := List.eq_nil_of_length_eq_zero hz
  have hcl : counter.val < 2 ^ 32 := by scalar_tac
  unfold mid.gcm_sealer.crypt_blocks
  apply WP.spec_bind (h.fused (counter.val + (2 ^ 32 - 1)) counter xi blocks (by omega) (by omega) (by omega))
  rintro ⟨done, x, out⟩ hr
  cases done
  · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at hr ⊢
    obtain ⟨rfl, rfl⟩ := hr
    unfold mid.gcm_sealer.crypt_blocks_loop loop
    simp [mid.gcm_sealer.crypt_blocks_loop.body, hv]
  · simp only [ite_true] at hr
    simp only [uncurry_apply_pair, ite_true]
    obtain ⟨ho, hx⟩ := hr
    have hon : out.val = [] := List.eq_nil_of_length_eq_zero (by rw [ho.1, hv]; rfl)
    have hol : out.length = 0 := by simp [Slice.length, hon]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨cu, hcu⟩
    refine ⟨?_, by rw [hx, hon, hash_nil], hon⟩
    have hi : i2.val = 0 := by
      rw [hi2, UScalar.cast_val_eq, hi1, Slice.len_val, hol]; simp
    apply UScalar.eq_of_val_eq
    rw [hcu, core.num.U32.wrapping_add_val_eq, hi, Nat.add_zero]
    simpa only [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hcl

/-- Whole blocks continue a boundary, and none leave a part block as it is. -/
theorem crypt_blocks_open {d : Spec} (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g)
      (mid.aes_gcm.AesGcm.seal_blocks g d.nonce))
    (counter : U32) (xi : Block) (blocks : Slice U8) (b : Bytes) {c : Bytes} {Q : Prop}
    (hs : Boundary d ⟨counter.val, xi, b⟩ c ∨ (Q ∧ gcm.Ready d ⟨counter.val, xi, b⟩ c))
    (hq : Q → blocks.length = 0) (hb : blocks.length % 16 = 0) (hl : blocks.length ≤ limit) :
    mid.gcm_sealer.crypt_blocks g d.nonce counter xi blocks ⦃ r =>
      Output d (16 + c.length) blocks.val r.2.2.val ∧
      (Boundary d ⟨r.1.val, r.2.1, b⟩ (c ++ r.2.2.val) ∨
        (Q ∧ gcm.Ready d ⟨r.1.val, r.2.1, b⟩ (c ++ r.2.2.val))) ⦄ := by
  rcases hs with hs | ⟨hq', hs⟩
  · exact WP.spec_mono (crypt_blocks_spec g h counter xi blocks b hs hb hl) fun r hr => ⟨hr.1, .inl hr.2⟩
  · have hz := hq hq'
    have hv : blocks.val = [] := List.eq_nil_of_length_eq_zero hz
    apply WP.spec_mono (crypt_blocks_nil g h counter xi blocks hz)
    rintro ⟨cu, x, out⟩ ⟨rfl, hx, ho⟩
    simp only at hx ho ⊢
    simp only [hv, ho, List.append_nil]
    exact ⟨Output.nil, .inr ⟨hq', hs.congr hx⟩⟩

theorem max_len_spec : mid.gcm_sealer.MAX_LEN ⦃ m => m.val = limit ⦄ := by
  unfold mid.gcm_sealer.MAX_LEN
  step*
  simp_all [Nat.shiftLeft_eq, U64.size, U64.numBits, limit]

/-- What the invariant reads of the translated state. -/
def sealCursor (st : mid.gcm_sealer.State) : Cursor := ⟨st.counter.val, st.xi, st.block.val⟩

/-- A seal under `d` that has returned ciphertext `c`. -/
structure Sealing (d : Spec) (st : mid.gcm_sealer.State) (c : Bytes) : Prop where
  nonce : st.nonce = d.nonce
  aad : st.aad_len.val = d.aad.length
  len : st.len.val = c.length
  limit : c.length ≤ limit
  ready : gcm.Ready d (sealCursor st) c

theorem poly_zero : poly (Std.Array.repeat 16#usize 0#u8) = 0 := by
  rw [poly, show blockBE (Std.Array.repeat 16#usize 0#u8).val = 0 by decide, toPoly_zero]

private theorem one_block' (a : Block) (hp) :
    (Std.Array.to_slice (Std.Array.make 1#usize [a] hp)).val.flatMap (·.val) = a.val := by
  simp [Std.Array.to_slice, Std.Array.make]

private theorem one_block (a : Block) :
    (lift (Std.Array.to_slice (Std.Array.make 1#usize [a]))) ⦃ s => s.val.flatMap (·.val) = a.val ⦄ := by
  simp [lift, Std.Array.to_slice, Std.Array.make]

theorem total_len_spec (parts : Slice (Slice U8)) :
    mid.util.total_len parts ⦃ r =>
      if Usize.max < (joined parts).length then r = .Err .WrongLength
      else ∃ t, r = .Ok t ∧ t.val = (joined parts).length ⦄ := by
  unfold mid.util.total_len
  apply WP.spec_mono (total_len_from_spec error.Error.WrongLength mid.util.total_len_from
    (fun parts i n total => by
      rw [mid.util.total_len_from]
      split
      · exact congrArg _ (funext fun half => congrArg _ (funext fun r => by cases r <;> rfl))
      · rfl)
    parts _ 0#usize (Slice.len parts) 0#usize rfl (by simp [Slice.len_val]))
  intro r hr
  simpa [Slice.len_val, joinedRange_all] using hr

/-- `check_lengths` refuses AAD of 2^61 bytes or more, or a message past
2^36 - 32 bytes, and otherwise gives the AAD's length. -/
theorem check_lengths_spec (aad : Slice (Slice U8)) (len : Usize) :
    mid.gcm_sealer.check_lengths aad len ⦃ r =>
      if AadTooLong aad ∨ 2 ^ 36 - 32 < len.val then r = .Err .WrongLength
      else ∃ n, r = .Ok n ∧ n.val = (joined aad).length ⦄ := by
  unfold mid.gcm_sealer.check_lengths
  apply WP.spec_bind (total_len_spec aad)
  intro r hr
  by_cases hm : Usize.max < (joined aad).length
  · rw [ite_eq_left hm] at hr
    subst hr
    simp only [AadTooLong, hm, or_true, true_or, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  rw [ite_eq_right hm] at hr
  obtain ⟨n, rfl, hn⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [hn]
  simp only [AadTooLong, hm, or_false]
  by_cases hl : 2 ^ 61 ≤ (joined aad).length ∨ 2 ^ 36 - 32 < len.val
  · simp only [hl, ite_true, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  · simp only [hl, ite_false, bind_ok, WP.spec_ok]
    exact ⟨n, rfl, hn⟩

/-- Whole blocks and the padded tail of a slice. -/
theorem hash_padded_spec {d : Spec} (g : mid.aes_gcm.AesGcm)
    {ctr : U32 → Slice U8 → Result (Slice U8)} {fused} (h : Correct d cap ctr (mid.aes_gcm.AesGcm.ghash g) fused)
    (xi : Block) (bytes : Slice U8) (hcap : bytes.length < cap) :
    mid.gcm_sealer.hash_padded g xi bytes ⦃ out => poly out = hash d (poly xi) bytes.val ⦄ := by
  unfold mid.gcm_sealer.hash_padded
  have hbl : bytes.val.length = bytes.length := rfl
  apply WP.spec_bind (as_chunks_split bytes)
  rintro ⟨blocks, tail⟩ ⟨hbs, ht⟩
  simp only at hbs ht ⊢
  apply WP.spec_bind (h.ghash _ blocks (by rw [hbs]; exact (List.length_take_le' _ _).trans bytes.property)
    (by rw [hbs]; exact (List.length_take_le' _ _).trans_lt hcap))
  intro xi1 hx1
  rw [hbs] at hx1
  step as ⟨b, hb⟩
  have htl : tail.val.length < 16 := by rw [ht, List.length_drop]; omega
  rw [hash_split, hbl]
  by_cases hz : tail.length = 0
  · have hn : tail.val = [] := List.eq_nil_of_length_eq_zero hz
    have hbt : b = true := by rw [hb]; exact hz
    simp only [hbt, ↓reduceIte, WP.spec_ok, ← ht, hn]
    exact hx1
  · have hn : tail.val ≠ [] := fun e => hz (by simp [Slice.length, e])
    have hbt : b = false := Bool.eq_false_iff.mpr fun h' => hz (cast hb h')
    simp only [hbt, Bool.false_eq_true, ↓reduceIte, ← ht, hn]
    apply WP.spec_bind (padded_spec tail (by simp [Slice.length]; omega))
    intro a hav
    apply WP.spec_bind (one_block a)
    intro s1 hs1
    apply WP.spec_mono (h.ghash xi1 s1 (by rw [hs1, hav, length_pad (by omega)]; scalar_tac)
      (by rw [hs1, hav, length_pad (by omega)]; have := h.chunk; omega))
    intro xi2 hx2
    rwa [hs1, hav, hx1] at hx2

/-- One more part of the AAD. -/
theorem hash_part_spec {d : Spec} (g : mid.aes_gcm.AesGcm)
    {ctr : U32 → Slice U8 → Result (Slice U8)} {fused} (h : Correct d cap ctr (mid.aes_gcm.AesGcm.ghash g) fused)
    {b : Bytes} (xi block : Block) (used : Usize) (part : Slice U8) (hcap : part.length < cap)
    (hs : Hashing d b xi block.val used.val) :
    mid.gcm_sealer.hash_part g xi block used part ⦃ r =>
      Hashing d (b ++ part.val) r.2.1 r.2.2.val r.1.val ⦄ := by
  have hpl : part.val.length = part.length := rfl
  have h16 : 16 ≤ Usize.max := by scalar_tac
  have hul : used.val < 16 := by obtain ⟨_, _, _, _, _, hu, _⟩ := hs; exact hu
  have hbl : block.val.length = 16 := block.property
  unfold mid.gcm_sealer.hash_part
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  set head := core.cmp.impls.OrdUsize.min i1 part.len with hhead
  have hheadv : head.val = min ((16 - used.val) % 16) part.length := by
    rw [hhead, core.cmp.impls.OrdUsize.min_val, hi1, hi, Slice.len_val]
  step as ⟨i3, hi3⟩
  step as ⟨s, back, hsv, hsl, hback⟩
  step as ⟨s1, hs1v, hs1l⟩
  have hs1v' : s1.val = part.val.take head.val := by rw [hs1v]; simp [List.slice]
  apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s s1 (by rw [hs1l, hsl]; omega))
  intro s2 hs2
  subst hs2
  have hs1l' : s2.val.length = head.val := hs1l
  have hbk : (back s2).val = block.val.take used.val ++ part.val.take head.val ++
      block.val.drop (used.val + head.val) := by
    rw [hback, setSlice!_eq _ _ _ (by rw [hs1l']; omega), hs1l', hs1v']
  have rest : ∀ (xi' : Block) (b' : Bytes) (blk : Bytes), Hashing d b' xi' blk 0 →
      b' ++ part.val.drop head.val = b ++ part.val →
      (do
        let s4 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
          { start := head }
        let (blocks, tail) ← core.slice.Slice.as_chunks 16#usize s4
        let xi2 ← mid.aes_gcm.AesGcm.ghash g xi' blocks
        let block2 ← mid.gcm_sealer.padded tail
        let i4 := Slice.len tail
        ok (i4, xi2, block2)) ⦃ r => Hashing d (b ++ part.val) r.2.1 r.2.2.val r.1.val ⦄ := by
    intro xi' b' blk hH he
    step as ⟨s4, hs4, hs4l⟩
    apply WP.spec_bind (as_chunks_split s4)
    rintro ⟨blocks, tail⟩ ⟨hbs, ht⟩
    have hs4len : s4.val.length = s4.length := rfl
    simp only at hbs ht ⊢
    apply WP.spec_bind (h.ghash _ blocks (by rw [hbs]; exact (List.length_take_le' _ _).trans s4.property)
      (by rw [hbs]; refine (List.length_take_le' _ _).trans_lt ?_; omega))
    intro xi2 hx2
    rw [hbs] at hx2
    apply WP.spec_bind (padded_spec tail (by simp only [Slice.length, ht, List.length_drop]; omega))
    intro a hav
    refine (WP.spec_ok _).2 ?_
    have := hH.blocks (part := s4.val) hx2
    rw [hs4, he, ← hs4, hs4len, ← ht, ← hav] at this
    simpa only [Slice.len_val] using this
  by_cases hu : used.val = 0
  · have hu' : (used != 0#usize) = false := by
      rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq hu
    have hh0 : head.val = 0 := by rw [hheadv, hu]; simp
    simp only [hu', Bool.false_eq_true, ↓reduceIte]
    exact rest xi b block.val (hu ▸ hs) (by rw [hh0, List.drop_zero])
  · have hu' : (used != 0#usize) = true := by
      rw [bne_iff_ne]; intro e; apply hu; rw [e]; rfl
    simp only [hu', ↓reduceIte]
    have hm : (16 - used.val) % 16 = 16 - used.val := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hheadv
    have hcase : head.val = 16 - used.val ∧ 16 - used.val ≤ part.length ∨
        head.val = part.length ∧ part.length ≤ 16 - used.val := by
      rw [hheadv]; rcases Nat.le_total (16 - used.val) part.length with h | h
      · exact .inl ⟨Nat.min_eq_left h, h⟩
      · exact .inr ⟨Nat.min_eq_right h, h⟩
    clear_value head
    split
    · rename_i hlt
      have hlt' : used.val + head.val < 16 := by rw [← hi3]; exact hlt
      have hp : head.val = part.length := by omega
      refine (WP.spec_ok _).2 ?_
      dsimp only
      rw [hbk, hi3, hp, List.take_of_length_le (show part.val.length ≤ part.length from le_rfl)]
      exact hs.short (part := part.val) hu (by omega)
    · rename_i hge
      have hge' : ¬ used.val + head.val < 16 := by rw [← hi3]; exact hge
      have hp : head.val = 16 - used.val := by omega
      have hal : (back s2).val.length = 16 := (back s2).property
      apply WP.spec_bind (h.ghash xi _ (by rw [one_block', hal]; exact h16)
        (by rw [one_block', hal]; have := h.chunk; omega))
      intro xi1 hx1
      rw [one_block', hbk, hp, show used.val + (16 - used.val) = 16 by omega] at hx1
      exact rest xi1 _ [] (hs.full hu (by omega) hx1) (by rw [hp, List.append_assoc, List.take_append_drop])

theorem hash_parts_spec {d : Spec} (g : mid.aes_gcm.AesGcm)
    {ctr : U32 → Slice U8 → Result (Slice U8)} {fused} (h : Correct d cap ctr (mid.aes_gcm.AesGcm.ghash g) fused)
    (parts : Slice (Slice U8)) (k : Nat) : ∀ {b : Bytes} (xi block : Block) (used i n : Usize),
    n.val = k → i.val + n.val ≤ parts.val.length → (joinedRange parts i.val n.val).length < cap →
    Hashing d b xi block.val used.val →
    mid.gcm_sealer.hash_parts g xi block used parts i n ⦃ r =>
      Hashing d (b ++ joinedRange parts i.val n.val) r.2.1 r.2.2.val r.1.val ⦄ := by
  have hpl : parts.val.length ≤ Usize.max := parts.property
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro b xi block used i n hk hn hcap hs
  rw [mid.gcm_sealer.hash_parts]
  by_cases h1 : n > 1#usize
  · rw [ite_eq_left h1]
    have h1 : 1 < n.val := by scalar_tac
    step as ⟨half, hh⟩
    have hj := joinedRange_add parts i.val half.val (n.val - half.val)
    rw [show half.val + (n.val - half.val) = n.val by omega] at hj
    rw [hj, List.length_append] at hcap
    apply WP.spec_bind (ih half.val (by omega) xi block used i half rfl (by omega) (by omega) hs)
    rintro ⟨used1, xi1, block1⟩ hs1
    simp only [uncurry_apply_pair]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2 : i2.val = n.val - half.val := by omega
    apply WP.spec_mono (ih i2.val (by omega) xi1 block1 used1 i1 i2 rfl (by omega) (by rw [hi1, hi2]; omega) hs1)
    intro r hr
    rwa [hi1, hi2, List.append_assoc, ← hj] at hr
  · rw [ite_eq_right h1]
    by_cases h2 : n = 1#usize
    · subst h2
      have hi : i.val < parts.val.length := by have : (1#usize).val = 1 := rfl; omega
      rw [show (1#usize).val = 1 from rfl, joinedRange_one parts i.val hi] at hcap ⊢
      rw [ite_eq_left rfl]
      step as ⟨s, hsv⟩
      rw [← hsv] at hcap ⊢
      exact hash_part_spec g h xi block used s hcap hs
    · have h0 : n.val = 0 := by scalar_tac
      rw [ite_eq_right h2, h0, joinedRange_zero, List.append_nil]
      exact (WP.spec_ok _).2 hs

/-- GHASH's state after the parts' concatenation, padded. -/
theorem hash_aad_spec {d : Spec} (g : mid.aes_gcm.AesGcm)
    {ctr : U32 → Slice U8 → Result (Slice U8)} {fused} (h : Correct d cap ctr (mid.aes_gcm.AesGcm.ghash g) fused)
    (aad : Slice (Slice U8)) (hcap : (joined aad).length < cap) :
    mid.gcm_sealer.hash_aad g aad ⦃ out => poly out = hash d 0 (joined aad) ⦄ := by
  unfold mid.gcm_sealer.hash_aad
  have hal : (Slice.len aad).val = aad.val.length := Slice.len_val aad
  have hall : joinedRange aad (0#usize).val (Slice.len aad).val = joined aad := by rw [hal]; exact joinedRange_all aad
  apply WP.spec_bind (hash_parts_spec g h aad _ (b := []) _ _ 0#usize 0#usize (Slice.len aad) rfl
    (by rw [hal]; simp) (by rw [hall]; exact hcap)
    ⟨[], [], rfl, rfl, rfl, by decide, by rw [poly_zero, hash_nil], by simp⟩)
  rintro ⟨used, xi, block⟩ hs
  simp only [List.nil_append, hall] at hs
  simp only [uncurry_apply_pair]
  by_cases hu : used.val = 0
  · have hu' : (used != 0#usize) = false := by
      rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq hu
    simp only [hu', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact hs.done (fun _ => rfl) (fun h' => absurd hu h')
  · have hu' : (used != 0#usize) = true := by
      rw [bne_iff_ne]; intro e; apply hu; rw [e]; rfl
    simp only [hu', ↓reduceIte, lift, bind_ok]
    have hal : block.val.length = 16 := block.property
    apply WP.spec_mono (h.ghash xi _ (by rw [one_block', hal]; scalar_tac)
      (by rw [one_block', hal]; have := h.chunk; omega))
    intro out hx
    rw [one_block'] at hx
    exact hs.done (fun h' => absurd h' hu) (fun _ => hx)

/-- Starting hashes the AAD's parts. `hcap` is the backend's limit on one
GHASH call, where it is below AES-GCM's own. -/
theorem new_spec {d : Spec} (he : ∃ e, low.entry.Entry.new_secret = ok e) (g : mid.aes_gcm.AesGcm)
    {fused} (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g) fused)
    (aad : Slice (Slice U8)) (ha : joined aad = d.aad)
    (hcap : (joined aad).length < 2^61 → (joined aad).length < cap) :
    mid.gcm_sealer.State.new g d.nonce aad ⦃ r =>
      if AadTooLong aad then r = .Err .WrongLength else ∃ st, r = .Ok st ∧ Sealing d st [] ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.gcm_sealer.State.new
  apply WP.spec_bind (check_lengths_spec aad 0#usize)
  intro r hr
  simp only [show ¬ (2^36 - 32 < (0#usize).val) by decide, or_false] at hr
  by_cases hl : AadTooLong aad
  · rw [ite_eq_left hl] at hr
    subst hr
    simp only [hl, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  rw [ite_eq_right hl] at hr
  obtain ⟨n, rfl, hn⟩ := hr
  simp only [hl, ite_false, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, he]
  have hl' : (joined aad).length < 2 ^ 61 := by simp only [AadTooLong] at hl; omega
  apply WP.spec_bind (hash_aad_spec g h aad (hcap hl'))
  intro xi hx
  simp only [lift, bind_ok]
  refine (WP.spec_ok _).2 ⟨_, rfl, ⟨rfl, ?_, rfl, by simp [limit], start (ha ▸ hx) _⟩⟩
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hn, Nat.mod_eq_of_lt (by omega), ha]

set_option maxHeartbeats 1000000 in
/-- A piece encrypts under the stream after the bytes already returned, and
keeps the invariant, unless the message would pass `limit`. -/
theorem update_spec {d : Spec} (he : ∃ e, low.entry.Entry.new_secret = ok e) (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g)
      (mid.aes_gcm.AesGcm.seal_blocks g d.nonce))
    {st : mid.gcm_sealer.State} {c : Bytes} (hs : Sealing d st c) (input : Slice U8) :
    mid.gcm_sealer.State.update st g input ⦃ r =>
      if limit < c.length + input.length then r = (.Err .WrongLength, st, input)
      else r.1 = .Ok () ∧ Output d (16 + c.length) input.val r.2.2.val ∧
        Sealing d r.2.1 (c ++ r.2.2.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  have hil : input.val.length = input.length := rfl
  have hlim : limit < 2 ^ 64 - 1 := by decide
  unfold mid.gcm_sealer.State.update
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = input.length := by
    rw [hi1, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (usize_lt _), Slice.len_val]
  have hc := U64.checked_add_bv_spec st.len i1
  simp only [lift, bind_ok]
  rcases ho : U64.checked_add st.len i1 with _ | len
  · rw [ho] at hc
    have : limit < c.length + input.length := by
      simp only [U64.max, U64.numBits, UScalarTy.numBits] at hc; rw [← hs.len, ← hi1v]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  rw [ho] at hc
  obtain ⟨-, hlen, -⟩ := hc
  rw [hs.len, hi1v] at hlen
  simp only
  apply WP.spec_bind max_len_spec
  intro m hm
  by_cases hle : len ≤ m
  swap
  · have : limit < c.length + input.length := by
      have : ¬ len.val ≤ m.val := hle
      omega
    simp only [hle, ↓reduceIte, WP.spec_ok, this]
  have hle' : c.length + input.length ≤ limit := by
    have : len.val ≤ m.val := hle
    omega
  simp only [hle, ↓reduceIte, he, bind_ok, show ¬ limit < c.length + input.length by omega]
  have hbl : st.block.val.length = 16 := st.block.property
  step as ⟨i3, hi3⟩
  set pos := UScalar.cast UScalarTy.Usize i3 with hpos
  have hposv : pos.val = c.length % 16 := by
    rw [hpos, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), hi3, hs.len]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  set head := core.cmp.impls.OrdUsize.min i5 input.len with hhead
  have hheadv : head.val = min ((16 - c.length % 16) % 16) input.length := by
    rw [hhead, core.cmp.impls.OrdUsize.min_val, hi5, hi4, hposv, Slice.len_val]
  step as ⟨s, back, hsv, hsl, hback⟩
  have hsv' : s.val = input.val.take head.val := by simp [hsv, List.slice]
  apply WP.spec_bind (xor_saved_block_spec s st.block pos (by omega))
  rintro ⟨s1, a⟩ ⟨hs1, ha⟩
  simp only at hs1 ha ⊢
  rw [hs.nonce]
  have hsl' : s.val.length = head.val := hsl
  have hs1l : s1.val.length = head.val := by rw [hs1]; simp [xorBytes, hsl']; omega
  have hb1 : (back s1).val = s1.val ++ input.val.drop head.val := by
    rw [hback, setSlice!_eq _ _ _ (by rw [hs1l]; omega)]; simp [hs1l]
  rw [← hs1, show s.length = head.val from hsl] at ha
  apply WP.spec_bind (Pₘ := fun p : Block × Slice U8 =>
    Output d (16 + c.length) s.val s1.val ∧ p.2.val = s1.val ++ input.val.drop head.val ∧
    (Boundary d ⟨st.counter.val, p.1, a.val⟩ (c ++ s1.val) ∨
      (head.val = input.length ∧ gcm.Ready d ⟨st.counter.val, p.1, a.val⟩ (c ++ s1.val))))
  · by_cases hp : c.length % 16 = 0
    · have hp' : (pos != 0#usize) = false := by
        rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hposv, hp]; rfl)
      have hh0 : head.val = 0 := by rw [hheadv, hp]; simp
      have hsn : s.val = [] := List.eq_nil_of_length_eq_zero (by rw [hsl', hh0])
      have hs1n : s1.val = [] := List.eq_nil_of_length_eq_zero (by rw [hs1l, hh0])
      have hav : a.val = st.block.val := by rw [ha, hposv, hp, hh0, hs1n]; simp
      simp only [hp', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have hb := hs.ready.boundary hp
      refine ⟨by rw [hsn, hs1n]; exact Output.nil, hb1, .inl ?_⟩
      rw [hs1n, List.append_nil, hav]
      exact ⟨hb.aligned, hb.count, hb.hashed⟩
    · have hp' : (pos != 0#usize) = true := by
        rw [bne_iff_ne]; intro e; apply hp; rw [← hposv, e]; rfl
      have R := hs.ready.resume hp input.val
      dsimp only [sealCursor] at R
      rw [hil, ← hheadv] at R
      rw [← hposv] at R
      rw [← hsv', ← hs1, ← ha] at R
      obtain ⟨hle16, -, hO, -, hfull, hshort⟩ := R
      simp only [hp', ↓reduceIte]
      step as ⟨i7, hi7⟩
      split
      · rename_i h7
        have h16 : pos.val + head.val = 16 := by rw [← hi7, h7]; rfl
        have hal : a.val.length = 16 := a.property
        apply WP.spec_bind (h.ghash st.xi _ (by rw [one_block', hal]; scalar_tac) (by rw [one_block', hal]; have := h.chunk; omega))
        intro a2 ha2
        rw [one_block'] at ha2
        rw [WP.spec_ok]
        exact ⟨hO, hb1, .inl (hfull h16 a2 ha2)⟩
      · rename_i h7
        have h16 : pos.val + head.val ≠ 16 := fun e => h7 (UScalar.eq_of_val_eq (by rw [hi7, e]; rfl))
        obtain ⟨hn, hr⟩ := hshort h16
        simp only [WP.spec_ok]
        exact ⟨hO, hb1, .inr ⟨hn, hr⟩⟩
  rintro ⟨a1, inout1⟩ ⟨hO, hio, hP⟩
  dsimp only at hio hP ⊢
  have hn1 : inout1.length = input.length := by
    simp only [Slice.length, hio, List.length_append, hs1l, List.length_drop]; omega
  step as ⟨rest, hrest⟩
  step as ⟨i8, hi8⟩
  step as ⟨whole, hwhole⟩
  have hrv : rest.val = input.length - head.val := by rw [hrest, Slice.len_val, hn1]
  have hwv : whole.val = rest.val - rest.val % 16 := by rw [hwhole, hi8]
  step as ⟨s2, back1, hs2v, hs2l, hback1⟩
  have hs2v' : s2.val = input.val.drop head.val := by rw [hs2v, hio, List.drop_left' hs1l]
  step as ⟨s3, back2, hs3v, hs3l, hback2⟩
  have hs3v' : s3.val = (input.val.drop head.val).take whole.val := by
    rw [hs3v, List.slice, hs2v', List.drop_zero, Nat.sub_zero]
  have hs3l' : s3.val.length = whole.val := hs3l
  have hdd : (input.val.drop head.val).drop whole.val = input.val.drop (head.val + whole.val) := by
    simp [List.drop_drop, Nat.add_comm]
  have hsplit : input.val.drop head.val = s3.val ++ input.val.drop (head.val + whole.val) := by
    rw [hs3v', ← hdd, List.take_append_drop]
  apply WP.spec_bind (crypt_blocks_open g h st.counter a1 s3 a.val hP
    (fun hq => by rw [show s3.length = whole.val from hs3l, hwv, hrv, hq]; simp)
    (by rw [show s3.length = whole.val from hs3l, hwv]; omega)
    (by rw [show s3.length = whole.val from hs3l, hwv]; omega))
  rintro ⟨i11, a2, s4⟩ ⟨hO2, hP2⟩
  dsimp only at hO2 hP2 ⊢
  have hs4l : s4.val.length = whole.val := by rw [hO2.1, hs3l']
  have hx : (back2 s4).val = s4.val ++ input.val.drop (head.val + whole.val) := by
    rw [hback2, setSlice!_eq _ _ _ (by rw [hs2v', List.length_drop, hs4l]; omega), hs4l, hs2v']
    simp only [List.take_zero, List.nil_append, Nat.zero_add, hdd]
  have hxl : (back2 s4).val.length = input.length - head.val := by
    rw [hx, List.length_append, List.length_drop, hs4l]; omega
  have hb2 : (back1 (back2 s4)).val = s1.val ++ s4.val ++ input.val.drop (head.val + whole.val) := by
    have ht : inout1.val.take head.val = s1.val := by rw [hio, List.take_left' hs1l]
    have hd : inout1.val.drop (head.val + (back2 s4).val.length) = [] :=
      List.drop_eq_nil_of_le (by rw [hxl]; have : inout1.val.length = input.length := hn1; omega)
    rw [hback1, setSlice!_eq _ _ _ (by rw [hxl]; have : inout1.val.length = input.length := hn1; omega),
      ht, hd, hx, List.append_nil, List.append_assoc]
  have hbl2 : (back1 (back2 s4)).val.length = input.length := by
    rw [hb2, List.length_append, List.length_append, hs1l, hs4l, List.length_drop]; omega
  have hin : input.val = s.val ++ s3.val ++ input.val.drop (head.val + whole.val) := by
    rw [List.append_assoc, ← hsplit, hsv', List.take_append_drop]
  have hO12 : Output d (16 + c.length) (s.val ++ s3.val) (s1.val ++ s4.val) := hO.append (by
    have : 16 + (c ++ s1.val).length = 16 + c.length + s.val.length := by
      simp only [List.length_append, hs1l, hsl']; omega
    rwa [this] at hO2)
  apply WP.spec_bind (Pₘ := fun r : U32 × Block × Slice U8 =>
    r.2.2.val.length = input.length ∧ Output d (16 + c.length) input.val r.2.2.val ∧
      gcm.Ready d ⟨r.1.val, a2, r.2.1.val⟩ (c ++ r.2.2.val))
  · split
    · rename_i hw
      have hw' : whole.val < rest.val := hw
      have hB : Boundary d ⟨i11.val, a2, a.val⟩ (c ++ s1.val ++ s4.val) :=
        hP2.resolve_right fun ⟨hq, _⟩ => by rw [hwv, hrv, hq] at hw'; simp at hw'
      have hz : (Std.Array.repeat 16#usize 0#u8).to_slice.val = gcm.zeros := by
        simp [Std.Array.to_slice, gcm.zeros]
      simp only [Std.Array.to_slice_mut]
      apply WP.spec_bind (hB.ctr h i11 rfl _ (by simp only [Slice.length, hz, gcm.zeros]; simp))
      intro s5 hs5
      rw [hz] at hs5
      have hs5l : s5.val.length = 16 := by rw [hs5.1]; simp [gcm.zeros]
      step as ⟨s8, back3, hs8v, hs8l, hback3⟩
      have hs8v' : s8.val = s4.val ++ input.val.drop (head.val + whole.val) := by
        rw [hs8v, hb2, List.append_assoc, List.drop_left' hs1l]
      step as ⟨s9, back4, hs9v, hs9l, hback4⟩
      have hs9v' : s9.val = input.val.drop (head.val + whole.val) := by
        rw [hs9v, hs8v', List.drop_left' hs4l]
      have hT : 0 < s9.val.length ∧ s9.val.length < 16 := by
        rw [hs9v', List.length_drop]; omega
      apply WP.spec_bind (xor_saved_block_spec s9 _ 0#usize (by simp [Slice.length]; omega))
      rintro ⟨s10, a6⟩ ⟨hs10, ha6⟩
      dsimp only at hs10 ha6
      rw [Std.Array.from_slice_val _ _ (show s5.val.length = (16#usize).val from hs5l)] at hs10 ha6
      obtain ⟨hOT, -, hR⟩ := hB.tail s9.val s5.val hT.1 hT.2 hs5
      have hs10l : s10.val.length = s9.val.length := by rw [hs10]; simp [xorBytes, hs5l]; omega
      have h10 : s10.val.length = input.length - (head.val + whole.val) := by
        rw [hs10l, hs9v', List.length_drop]
      have hb4 : (back4 s10).val = s4.val ++ s10.val := by
        have ht : s8.val.take whole.val = s4.val := by rw [hs8v', List.take_left' hs4l]
        have hd : s8.val.drop (whole.val + s10.val.length) = [] := List.drop_eq_nil_of_le (by
          rw [hs8v', List.length_append, hs4l, List.length_drop, h10])
        rw [hback4, setSlice!_eq _ _ _ (by
            rw [hs8v', List.length_append, hs4l, List.length_drop, h10]), ht, hd, List.append_nil]
      have hb3 : (back3 (back4 s10)).val = s1.val ++ s4.val ++ s10.val := by
        have hl4 : (back4 s10).val.length = input.length - head.val := by
          rw [hb4, List.length_append, hs4l, h10]; omega
        have ht : (back1 (back2 s4)).val.take head.val = s1.val := by
          rw [hb2, List.append_assoc, List.take_left' hs1l]
        have hd : (back1 (back2 s4)).val.drop (head.val + (back4 s10).val.length) = [] :=
          List.drop_eq_nil_of_le (by rw [hbl2, hl4]; omega)
        rw [hback3, setSlice!_eq _ _ _ (by rw [hbl2, hl4]; omega), ht, hd, hb4, List.append_nil,
          List.append_assoc]
      refine (WP.spec_ok _).2 ⟨by rw [hb3, List.length_append, List.length_append, hs1l, hs4l, h10]; omega, ?_, ?_⟩
      · rw [hb3, hin]
        refine hO12.append ?_
        have : 16 + c.length + (s.val ++ s3.val).length = 16 + (c ++ s1.val ++ s4.val).length := by
          simp only [List.length_append, hs1l, hs4l, hsl', hs3l']; omega
        rw [this, hs10, ← hs9v']
        exact hOT
      · rw [core.num.U32.wrapping_add_val_eq, ha6, hb3, hs10]
        simpa only [UScalar.size, UScalarTy.numBits, show (0#usize).val = 0 from rfl,
          show (1#u32).val = 1 from rfl, Slice.length, List.take_zero, List.drop_zero, List.nil_append,
          Nat.zero_add, List.append_assoc] using hR
    · rename_i hw
      have hw' : whole.val = rest.val := by
        have : ¬ whole.val < rest.val := hw
        omega
      have hTn : input.val.drop (head.val + whole.val) = [] := List.drop_eq_nil_of_le (by omega)
      rw [WP.spec_ok]
      refine ⟨hbl2, ?_, ?_⟩
      · rw [hb2, hTn, List.append_nil, hin, hTn, List.append_nil]
        exact hO12
      · rw [hb2, hTn, List.append_nil, ← List.append_assoc]
        rcases hP2 with hB | ⟨-, hR⟩
        · exact .whole hB
        · exact hR
  rintro ⟨i13, a3, inout3⟩ ⟨hol, hOut, hR⟩
  simp only [low.ct.public_slice, bind_ok]
  exact (WP.spec_ok _).2 ⟨rfl, hOut, ⟨rfl, hs.aad, by rw [hlen, List.length_append, hol],
    by rw [List.length_append, hol]; exact hle', hR⟩⟩

/-- The lengths block from the state's two counts. -/
theorem lengths_eq (x y : U64) (i2 i4 : U128)
    (h2 : i2.bv = (core.convert.num.FromU128U64.from x).bv <<< (67#i32).toNat)
    (h4 : i4.bv = (core.convert.num.FromU128U64.from y).bv <<< (3#i32).toNat) :
    core.num.U128.to_be_bytes (i2 ||| i4) = gcm.lengths x.val y.val := by
  have e : (i2 ||| i4) = ⟨i2.bv ||| i4.bv⟩ := rfl
  rw [e, h2, h4, core.convert.num.FromU128U64.from_bv_eq, core.convert.num.FromU128U64.from_bv_eq,
    ← BitVec.ofNat_toNat, ← BitVec.ofNat_toNat (x := y.bv)]
  rfl

theorem lengths_spec (x y : U64) :
    mid.gcm_sealer.lengths x y ⦃ b => b = gcm.lengths x.val y.val ⦄ := by
  unfold mid.gcm_sealer.lengths
  simp only [lift, bind_ok]
  step as ⟨i2, _hi2, hi2⟩
  step as ⟨i4, _hi4, hi4⟩
  exact lengths_eq _ _ _ _ hi2 hi4

/-- Finishing hashes the pending block and the lengths, then masks with
counter one: the one-shot tag. -/
theorem finish_spec {d : Spec} (he : ∃ e, low.entry.Entry.new_secret = ok e) (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g)
      (mid.aes_gcm.AesGcm.seal_blocks g d.nonce))
    {st : mid.gcm_sealer.State} {c : Bytes} (hs : Sealing d st c) :
    mid.gcm_sealer.State.finish st g ⦃ r =>
      r.1.val.map (·.bv) =
        gctrEncrypt d.j (leQuad32ToBytes (gcmHash d.h (d.aad.map (·.bv)) (c.map (·.bv)))) d.alg d.kw ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.gcm_sealer.State.finish
  simp only [he, bind_ok, lift]
  step as ⟨i, hi⟩
  set pos := UScalar.cast UScalarTy.Usize i with hpos
  have hposv : pos.val = c.length % 16 := by
    rw [hpos, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), hi, hs.len]
  have hbl : st.block.val.length = 16 := st.block.property
  apply WP.spec_bind (Pₘ := fun xi : Block => poly xi = digest d c)
  · by_cases hp : c.length % 16 = 0
    · have hp' : (pos != 0#usize) = false := by
        rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hposv, hp]; rfl)
      simp only [hp', Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 (hs.ready.flush st.xi (fun h' => absurd hp h') (fun _ => rfl)).1
    · have hp' : (pos != 0#usize) = true := by
        rw [bne_iff_ne]; intro e; apply hp; rw [← hposv, e]; rfl
      simp only [hp', ↓reduceIte]
      step as ⟨s, hsv, hsl⟩
      have hsv' : s.val = st.block.val.take (c.length % 16) := by
        simp [hsv, List.slice, Std.Array.to_slice, hposv]
      apply WP.spec_bind (padded_spec s (by rw [hsl, hposv]; omega))
      intro a hav
      have hal : a.val.length = 16 := a.property
      apply WP.spec_mono (h.ghash st.xi _ (by rw [one_block', hal]; scalar_tac) (by rw [one_block', hal]; have := h.chunk; omega))
      intro xi hx
      rw [one_block', hav, hsv'] at hx
      exact (hs.ready.flush xi (fun _ => hx) (fun h' => absurd h' hp)).1
  intro xi hx
  apply WP.spec_bind (lengths_spec _ _)
  rintro _ rfl
  rw [hs.aad, hs.len]
  apply WP.spec_bind (h.ghash xi _ (by rw [one_block']; scalar_tac) (by rw [one_block']; have := h.chunk; simp [gcm.lengths]; omega))
  intro y hy
  rw [one_block'] at hy
  simp only [Std.Array.to_slice_mut, hs.nonce]
  apply WP.spec_bind (h.ctr 0 1#u32 _ rfl (by simp [Slice.length, Std.Array.to_slice]))
  intro s2 hs2
  simp only [low.ct.public_slice, bind_ok]
  refine (WP.spec_ok _).2 ?_
  have hs2l : s2.val.length = (16#usize).val := by rw [hs2.1]; simp [Std.Array.to_slice]
  have hf : (Std.Array.from_slice y s2).val = s2.val := Std.Array.from_slice_val _ _ hs2l
  dsimp only
  rw [Std.Array.from_slice_val _ _ (by simp [Std.Array.to_slice, hf, hs2l]), Std.Array.to_slice]
  simp only [Slice.from_val, hf]
  simp only [Std.Array.to_slice, Slice.from_val, Nat.mul_zero] at hs2
  exact tag hs.limit hx hy hs2

end rind.x86_64.aes.mid.gcm_sealer
