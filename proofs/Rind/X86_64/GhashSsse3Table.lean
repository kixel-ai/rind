module
public import Rind.X86_64.Aes.Funs
public import Rind.X86_64.GhashFold
public import Rind.Core.Num
import Rind.Aes
@[expose] public section

/-!
# Building the four-bit SSSE3 GHASH table

The translated constructor stores each field element low word first.
NIST SP 800-38D §6.3 numbers the coefficients starting at the most
significant bit. Index 8 therefore selects H and 1 selects x³H.
-/

open Aeneas Aeneas.Std Result rind.vale rind.simd
namespace rind.x86_64.ssse3
open rind.x86_64.aes low.x86_64.ghash_ssse3_x86_64

abbrev Pair := Std.Array U64 2#usize

/-- The block in SP 800-38D bit order. -/
def block (v : Pair) : BitVec 128 := v.val[1]!.bv ++ v.val[0]!.bv

/-- One step of Algorithm 1's recurrence for V. -/
def next (v : BitVec 128) : BitVec 128 :=
  if v.getLsbD 0 then (v >>> 1) ^^^ (0xE1 <<< 120) else v >>> 1

/-- The value barrier `low::ct::opaque` on a `u64` is the identity. -/
private theorem opaque_u64 (x : U64) : low.ct.opaque U64.Insts.RindLowCtOpaque x = ok x := by
  simp only [low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]

@[step]
theorem times_x_spec (v : Pair) : times_x v ⦃ r => block r = next (block v) ⦄ := by
  unfold times_x
  simp only [opaque_u64]
  step*
  simp only [block, Std.Array.make, Std.Array.from_val, List.getElem!_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, i7_post1, i6_post1,
    carry_post1, i2_post, core.num.U64.wrapping_sub_bv_eq, i_post1, i5_post1, i3_post1, i4_post1]
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp), ← hi_post, ← lo_post]
  change ((lo.bv >>> 1 ^^^ (0xe100000000000000#64 &&& (0#64 - (hi.bv &&& 1#64)))) ++
    (lo.bv <<< 63 ||| hi.bv >>> 1)) = next (lo.bv ++ hi.bv)
  unfold next
  bv_decide

@[step]
theorem xor_spec (a b : Pair) :
    low.x86_64.ghash_ssse3_x86_64.xor a b ⦃ r => block r = block a ^^^ block b ⦄ := by
  unfold low.x86_64.ghash_ssse3_x86_64.xor
  step*
  simp only [block, Std.Array.make, Std.Array.from_val, List.getElem!_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, i_post1, i1_post1]
  simp only [List.getElem?_eq_getElem (by simp : 0 < a.val.length),
    List.getElem?_eq_getElem (by simp : 1 < a.val.length),
    List.getElem?_eq_getElem (by simp : 0 < b.val.length),
    List.getElem?_eq_getElem (by simp : 1 < b.val.length), Option.getD_some,
    ← a0_post, ← a11_post, ← b0_post, ← b1_post]
  bv_decide

abbrev Multiples := Std.Array Pair 16#usize

/-- Collect the four single-bit multiples. -/
private def seed (j : Nat) (acc v : BitVec 128) : List Nat → BitVec 128
  | [] => acc
  | i :: is => seed j (if i = j then v else acc) (next v) is

private theorem seed_spec (v : Pair) (a : Multiples) :
    Ssse3Table.new_loop0 ⟨0#usize, 4#usize⟩ v a ⦃ m =>
      ∀ j < 16, block m.val[j]! = seed j (block a.val[j]!) (block v) [8, 4, 2, 1] ⦄ := by
  unfold Ssse3Table.new_loop0
  apply loop.spec_decr_nat (fun x => 4 - x.1.start.val)
    (fun x => x.1.end.val = 4 ∧ x.1.start.val ≤ 4 ∧ ∀ j < 16,
      seed j (block x.2.2.val[j]!) (block x.2.1) ([8, 4, 2, 1].drop x.1.start.val) =
        seed j (block a.val[j]!) (block v) [8, 4, 2, 1])
  · rintro ⟨it, w, m⟩ ⟨he, hs, hm⟩
    simp only at he hs hm ⊢
    unfold Ssse3Table.new_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      have hnb : it.start.val < System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> omega
      step as ⟨i1, hi1, _⟩
      have hi : [8, 4, 2, 1].drop it.start.val = i1.val :: [8, 4, 2, 1].drop it'.start.val ∧ i1.val < 16 := by
        have : it.start.val < 4 := by omega
        rw [hi1, hst]
        generalize it.start.val = n at this ⊢
        interval_cases n <;> decide
      step*
      refine ⟨by rw [hen]; exact he, by omega, ?_, by omega⟩
      intro j hj
      rw [← hm j hj, hi.1, seed, a_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), v1_post]
      split <;> rfl
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro j hj
      rw [← hm j hj, show it.start.val = 4 by omega]
      rfl
  · exact ⟨rfl, by simp, fun _ _ => rfl⟩

/-- The multiple selected by a nibble, with the x⁰ coefficient at bit 3. -/
def multiple (h : BitVec 128) (i : Nat) : BitVec 128 :=
  (if i.testBit 3 then h else 0) ^^^
  (if i.testBit 2 then next h else 0) ^^^
  (if i.testBit 1 then next (next h) else 0) ^^^
  (if i.testBit 0 then next (next (next h)) else 0)

/-- Every sum reads a smaller index or one of the four initial powers.
For powers of two it reads its own seeded entry and the zero entry. -/
private def ready (i j : Nat) : Prop := j < i ∨ j = 4 ∨ j = 8

private theorem split_nibble (h : BitVec 128) (i : Nat) (hi : 3 ≤ i) (hi' : i < 16) :
    let a := i &&& (i - 1)
    let b := i &&& ((2 ^ System.Platform.numBits - i) % 2 ^ System.Platform.numBits)
    ready i a ∧ ready i b ∧ multiple h a ^^^ multiple h b = multiple h i := by
  rcases System.Platform.numBits_eq with hw | hw <;> rw [hw] <;>
    interval_cases i <;> simp +decide [ready, multiple, BitVec.xor_assoc]

private theorem sums_spec (h : BitVec 128) (a : Multiples)
    (ha : ∀ j, ready 3 j → block a.val[j]! = multiple h j) :
    Ssse3Table.new_loop1 ⟨3#usize, 16#usize⟩ a ⦃ m =>
      ∀ j < 16, block m.val[j]! = multiple h j ⦄ := by
  unfold Ssse3Table.new_loop1
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => 3 ≤ x.1.start.val ∧ x.1.start.val ≤ 16 ∧ x.1.end.val = 16 ∧
      ∀ j, ready x.1.start.val j → block x.2.val[j]! = multiple h j)
  · rintro ⟨it, m⟩ ⟨hs, hu, he, hm⟩
    simp only at hs hu he hm ⊢
    unfold Ssse3Table.new_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2, _⟩
      obtain ⟨hleft, hright, hx⟩ := split_nibble h it.start.val hs (by omega)
      have hl : ready it.start.val i2.val := by rw [hi2, UScalar.val_and, hi1]; exact hleft
      have hlb : i2.val < 16 := by unfold ready at hl; omega
      step as ⟨l, hll⟩
      rw [rind.usize_zero_sub, show lift (⟨-it.start.bv⟩ : Usize) = ok ⟨-it.start.bv⟩ from rfl]
      simp only [bind_ok]
      step as ⟨i4, hi4, _⟩
      have hr : ready it.start.val i4.val := by
        rw [hi4, UScalar.val_and]
        change ready _ (_ &&& (-it.start.bv).toNat)
        rw [BitVec.toNat_neg]
        exact hright
      have hrb : i4.val < 16 := by unfold ready at hr; omega
      step*
      refine ⟨by omega, by omega, by rw [hen, he], ?_, by omega⟩
      intro j hj
      rw [a3_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
      split
      · rename_i e
        subst j
        rw [a2_post, hll, a1_post, ← getElem!_pos, ← getElem!_pos, hm _ hl, hm _ hr,
          hi2, hi4, UScalar.val_and, UScalar.val_and, hi1]
        change multiple h _ ^^^ multiple h (_ &&& (-it.start.bv).toNat) = _
        rw [BitVec.toNat_neg]
        exact hx
      · apply hm
        unfold ready at *
        omega
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact fun j hj => hm j (.inl (by omega))
  · exact ⟨by simp, by simp, rfl, ha⟩

/-- The byte order in a column of the transposed table. -/
def bytes (v : Pair) : List U8 :=
  (core.num.U64.to_le_bytes v.val[0]!).val ++ (core.num.U64.to_le_bytes v.val[1]!).val

private theorem column_spec (j : Usize) (hj : j.val < 16) (hi lo : Std.Array U8 8#usize) (t : Ssse3Table) :
    Ssse3Table.new_loop2_loop0 ⟨0#usize, 8#usize⟩ t j hi lo ⦃ out =>
      ∀ i < 16, ∀ k < 16, out.val[i]!.val[k]! =
        if j.val = k then (hi.val ++ lo.val)[i]! else t.val[i]!.val[k]! ⦄ := by
  unfold Ssse3Table.new_loop2_loop0
  have hl8 : hi.val.length = 8 := hi.property
  have ll8 : lo.val.length = 8 := lo.property
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.end.val = 8 ∧ x.1.start.val ≤ 8 ∧ ∀ i < 16, ∀ k < 16, x.2.val[i]!.val[k]! =
      if j.val = k ∧ (i < x.1.start.val ∨ 8 ≤ i ∧ i < 8 + x.1.start.val) then (hi.val ++ lo.val)[i]!
        else t.val[i]!.val[k]!)
  · rintro ⟨it, rows⟩ ⟨he, hs, hr⟩
    simp only at he hs hr ⊢
    unfold Ssse3Table.new_loop2_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      have h8 : it.start.val < 8 := by omega
      step as ⟨h, hh⟩
      step with Array.index_mut_usize_spec rows it.start (by simp; omega) as ⟨r, back, hr1, hback⟩
      step as ⟨r1, hr1'⟩
      step as ⟨l, hl⟩
      step as ⟨i3, hi3⟩
      step with Array.index_mut_usize_spec (back r1) i3 (by simp; omega) as ⟨q, back', hq, hback'⟩
      step as ⟨q1, hq1⟩
      refine ⟨by rw [hen]; exact he, by omega, ?_, by omega⟩
      have hh' : (hi.val ++ lo.val)[it.start.val]! = h := by
        rw [List.getElem!_append_left _ _ _ (by omega), hh, getElem!_pos]
      have hl' : (hi.val ++ lo.val)[it.start.val + 8]! = l := by
        rw [List.getElem!_append_right _ _ _ (by omega), hl, getElem!_pos _ _ (by omega)]
        simp [hl8]
      intro i hi' k hk
      have hrow (i) (hi : i < 16) : (back r1).val[i]! = if it.start.val = i then r1 else rows.val[i]! := by
        rw [hback, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
      rw [hback', Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), hi3]
      by_cases e : it.start.val + 8 = i
      · subst e
        rw [ite_eq_left rfl, hq1, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), hl']
        by_cases ek : j.val = k
        · rw [ite_eq_left ek, ite_eq_left ⟨ek, by omega⟩]
        · rw [ite_eq_right ek, ite_eq_right (by tauto), hq, ← getElem!_pos, hi3, hrow _ (by omega),
            ite_eq_right (by omega), hr _ (by omega) k hk, ite_eq_right (by tauto)]
      · rw [ite_eq_right e, hrow i hi']
        by_cases e2 : it.start.val = i
        · subst e2
          rw [ite_eq_left rfl, hr1', Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), hh']
          by_cases ek : j.val = k
          · rw [ite_eq_left ek, ite_eq_left ⟨ek, by omega⟩]
          · rw [ite_eq_right ek, ite_eq_right (by tauto), hr1, ← getElem!_pos, hr _ hi' k hk,
              ite_eq_right (by tauto)]
        · rw [ite_eq_right e2, hr i hi' k hk]
          congr 1
          apply propext
          omega
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro i hi' k hk
      rw [hr i hi' k hk]
      congr 1
      apply propext
      omega
  · simp

/-- Each column is the little-endian byte representation of one multiple. -/
def TableFor (h : BitVec 128) (t : Ssse3Table) : Prop :=
  ∀ j < 16, ∃ v, block v = multiple h j ∧ ∀ i < 16, t.val[i]!.val[j]! = (bytes v)[i]!

private theorem transpose_spec (h : BitVec 128) (a : Multiples)
    (ha : ∀ j < 16, block a.val[j]! = multiple h j) (t : Ssse3Table) :
    Ssse3Table.new_loop2 ⟨0#usize, 16#usize⟩ a t ⦃ out => TableFor h out ⦄ := by
  unfold Ssse3Table.new_loop2
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.end.val = 16 ∧ x.1.start.val ≤ 16 ∧
      ∀ j < x.1.start.val, ∀ i < 16, x.2.val[i]!.val[j]! = (bytes a.val[j]!)[i]!)
  · rintro ⟨it, rows⟩ ⟨he, hs, hr⟩
    simp only at he hs hr ⊢
    unfold Ssse3Table.new_loop2.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨v, hv⟩
      step as ⟨hi, hhi⟩
      step as ⟨lo, hlo⟩
      simp only [lift, bind_ok]
      step with column_spec it.start (by omega) (core.num.U64.to_le_bytes hi) (core.num.U64.to_le_bytes lo) rows
        as ⟨out, hout⟩
      refine ⟨by rw [hen]; exact he, by omega, ?_, by omega⟩
      intro j hj i hi'
      rw [hout i hi' j (by omega)]
      split
      · rename_i e
        subst j
        rw [getElem!_pos a.val it.start.val (by simp; omega), ← hv, bytes, getElem!_pos v.val 0 (by simp),
          getElem!_pos v.val 1 (by simp), ← hhi, ← hlo]
      · exact hr j (by omega) i hi'
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact fun j hj => ⟨_, ha j hj, hr j (by omega)⟩
  · simp

/-- Rust's constructor transposes exactly the sixteen four-bit multiples
of the big-endian hash key. -/
theorem table_new_spec (h : Std.Array U8 16#usize) (cpu : low.x86_64.cpu.HaveSsse3) :
    Ssse3Table.new h cpu ⦃ t => TableFor (blockBE h.val) t ⦄ := by
  unfold Ssse3Table.new
  step as ⟨h1, hh⟩
  step as ⟨i, hi⟩
  step as ⟨i1, _, hi1⟩
  step as ⟨i2, hi2⟩
  step with seed_spec as ⟨a, ha⟩
  have hv : block (Std.Array.make 2#usize [i, i2]) = blockBE h.val := by
    have h1' : h1.bv = blockBE h.val := by rw [hh, fromBE_blockBE]
    simp only [block, Std.Array.make_val, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, hi, hi2, UScalar.cast_bv_eq, hi1,
      UScalarTy.U64_numBits_eq, h1']
    exact integer.halves_eq _
  have hseed : ∀ j, ready 3 j → block a.val[j]! = multiple (blockBE h.val) j := by
    intro j hj
    unfold ready at hj
    rw [ha j (by omega), hv, Std.Array.repeat_val, getElem!_pos _ j (by simp; omega),
      List.getElem_replicate]
    have hz : block (Std.Array.repeat 2#usize 0#u64) = 0 := by
      simp [block]
    rw [hz]
    rcases hj with hj | rfl | rfl
    · interval_cases j <;> simp +decide [seed, multiple]
    all_goals simp +decide [seed, multiple]
  step with sums_spec _ _ hseed as ⟨m, hm⟩
  step with transpose_spec _ _ hm _ as ⟨out, hout⟩
  exact hout

end rind.x86_64.ssse3
