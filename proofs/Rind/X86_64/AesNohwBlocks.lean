module
public import Rind.X86_64.AesNohwKey
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.vale rind.simd rind.modes
set_option linter.dupNamespace false

/-! # Blocks and chunks of eight, for the bitsliced modes -/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.aes.low.x86_64.aes_nohw

theorem byte_load (a : Block) {i : Nat} (hi : i < 16) : byte (loadBytes a.val) i = a.val[i]!.bv := by
  rw [loadBytes, byte_leBytesToQuad32 _ hi, getElem!_bvs _ (by simpa using hi)]

theorem xor_block_spec (a b : Block) : xor_block a b ⦃ r => loadBytes r.val = loadBytes a.val ^^^ loadBytes b.val ⦄ := by
  have : xor_block a b ⦃ r => ∀ i < 16, r.val[i]!.bv = a.val[i]!.bv ^^^ b.val[i]!.bv ⦄ := by
    unfold xor_block xor_block_loop
    apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
      (fun x => x.1.start.val ≤ 16 ∧ x.1.end.val = 16 ∧
        (∀ i < x.1.start.val, x.2.val[i]!.bv = a.val[i]!.bv ^^^ b.val[i]!.bv) ∧
        ∀ i, x.1.start.val ≤ i → x.2.val[i]! = a.val[i]!)
    · rintro ⟨it, st⟩ ⟨hs, he, hd, ht⟩
      simp only at hs he hd ht ⊢
      unfold xor_block_loop.body
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
        subst ho
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        simp only [lift, bind_ok]
        step as ⟨a', ha'⟩
        have hen' : it'.end.val = it.end.val := by rw [hen]
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · intro i hi
          rw [ha', Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
          split_ifs with e
          · subst e
            rw [← ht _ le_rfl, getElem!_pos st.val _ (by simp; omega), getElem!_pos b.val _ (by simp; omega), ← hy, ← hx]
            rfl
          · exact hd i (by omega)
        · intro i hi
          rw [ha', Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), ite_eq_right (by omega), ht i (by omega)]
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        exact fun i hi => hd i (by omega)
    · simp
  apply WP.spec_mono this
  intro r hr
  apply eq_of_byte_eq
  intro i hi
  rw [byte_xor, byte_load _ hi, byte_load _ hi, byte_load _ hi, hr i hi]

/-- Block `8 * c + i` of a chunked message is block `i` of chunk `c`. -/
theorem getElem!_chunks (cs : List (Std.Array Block 8#usize)) (t : List Block) {q : Nat} :
    (cs.flatMap (·.val) ++ t)[q]! = if q < 8 * cs.length then cs[q / 8]!.val[q % 8]! else t[q - 8 * cs.length]! := by
  induction cs generalizing q with
  | nil => simp
  | cons c cs ih =>
    have hc : c.val.length = 8 := by simp
    rw [List.flatMap_cons, List.append_assoc]
    by_cases h : q < 8
    · rw [ite_eq_left (by simp; omega), List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega),
        Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      simp [List.getElem!_eq_getElem?_getD]
    · obtain ⟨p, rfl⟩ : ∃ p, q = 8 + p := ⟨q - 8, by omega⟩
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), hc, Nat.add_sub_cancel_left,
        ← List.getElem!_eq_getElem?_getD, ih, show (8 + p) / 8 = p / 8 + 1 by omega, show (8 + p) % 8 = p % 8 by omega,
        List.length_cons, show 8 + p - 8 * (cs.length + 1) = p - 8 * cs.length by omega]
      simp only [List.getElem!_cons_succ, show 8 + p < 8 * (cs.length + 1) ↔ p < 8 * cs.length by omega]

theorem length_chunks (cs : List (Std.Array Block 8#usize)) (t : List Block) :
    (cs.flatMap (·.val) ++ t).length = 8 * cs.length + t.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_append, ih]
    simp
    omega

/-- `as_chunks_mut` splits a message into chunks and a tail of fewer than eight blocks. -/
theorem chunks_spec (blocks : Slice Block) :
    core.slice.Slice.as_chunks_mut 8#usize blocks ⦃ p back =>
      p.1.val.flatMap (·.val) ++ p.2.val = blocks.val ∧ p.2.val.length < 8 ∧
      ∀ c t, 8 * c.val.length + t.val.length = blocks.val.length → (back (c, t)).val = c.val.flatMap (·.val) ++ t.val ⦄ := by
  apply WP.spec_mono (as_chunks_mut_spec 8#usize (by decide) blocks)
  rintro ⟨⟨c, t⟩, back⟩ ⟨h1, h2, h3, h4⟩
  simp only [UScalar.ofNatCore_val_eq] at h1 h2 h3 h4
  have hc : c.val.length = blocks.val.length / 8 := h1
  have ht : t.val = blocks.val.drop (blocks.val.length / 8 * 8) := h3
  refine ⟨?_, ?_, fun c' t' hl => h4 c' t' (by rw [length_chunks, hl]; exact blocks.property)⟩
  · show c.val.flatMap (·.val) ++ t.val = blocks.val
    apply List.ext_getElem (by rw [length_chunks, hc, ht, List.length_drop]; omega)
    intro q h h'
    rw [← getElem!_pos, ← getElem!_pos, getElem!_chunks]
    split_ifs with e
    · rw [getElem!_pos c.val (q / 8) (by omega), h2 _ (by omega)]
      simp [List.getElem!_eq_getElem?_getD, Nat.mod_lt, show q / 8 * 8 + q % 8 = q by omega]
    · simp only [ht, hc, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
      rw [show blocks.val.length / 8 * 8 + (q - 8 * (blocks.val.length / 8)) = q by omega]
  · simp only [ht, List.length_drop]
    omega

end rind.x86_64.low.x86_64.aes_nohw
