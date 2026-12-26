module
public import Rind.X86_64.Aes.Funs
public import Rind.X86_64.GhashFold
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
private def seed (j : Nat) (acc v : BitVec 128) : List Usize → BitVec 128
  | [] => acc
  | i :: is => seed j (if i.val = j then v else acc) (next v) is

private theorem seed_spec (is : List Usize) (v : Pair) (a : Multiples)
    (hb : ∀ i ∈ is, i.val < 16) :
    Ssse3Table.new_loop0 ⟨is⟩ v a ⦃ m =>
      ∀ j < 16, block m.val[j]! = seed j (block a.val[j]!) (block v) is ⦄ := by
  unfold Ssse3Table.new_loop0
  apply loop.spec_decr_nat (fun x => x.1.rest.length)
    (fun x => (∀ i ∈ x.1.rest, i.val < 16) ∧ ∀ j < 16,
      seed j (block x.2.2.val[j]!) (block x.2.1) x.1.rest = seed j (block a.val[j]!) (block v) is)
  · rintro ⟨⟨_ | ⟨i, rest⟩⟩, w, m⟩ ⟨hi, hm⟩ <;> simp only at hi hm ⊢
    · simp only [Ssse3Table.new_loop0.body,
        core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok, uncurry_apply_pair, WP.spec_ok]
      exact hm
    · simp only [Ssse3Table.new_loop0.body, core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
        bind_ok, List.forall_mem_cons] at hi ⊢
      step*
      refine ⟨hi.2, ?_, by simp⟩
      intro j hj
      rw [← hm j hj, seed, a_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), v1_post]
      split <;> rfl
  · exact ⟨hb, fun _ _ => rfl⟩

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
      simp only [core.num.Usize.wrapping_neg, bind_ok]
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

private abbrev Half := core.array.iter.IntoIter U8 8#usize
private abbrev Chain := core.iter.adapters.chain.Chain Half Half
private abbrev halfIter := core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator U8 8#usize

private def pending (c : Chain) : List U8 :=
  (c.first.map (·.rest)).getD [] ++ c.second.rest

private theorem chain_next (c : Chain) :
    ∃ o c', core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
      halfIter halfIter c = ok (o, c') ∧
      pending c = o.toList ++ pending c' ∧ (o = none → pending c = []) := by
  rcases c with ⟨_ | ⟨_ | ⟨b, bs⟩⟩, ⟨_ | ⟨d, ds⟩⟩⟩ <;>
    simp [core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next,
      core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, pending]

private theorem column_spec (j : Usize) (hj : j.val < 16) (c : Chain)
    (hs : (pending c).length = 16) (t : Ssse3Table) :
    Ssse3Table.new_loop2_loop0 ⟨c, 0#usize⟩ t j ⦃ out =>
      ∀ i < 16, ∀ k < 16, out.val[i]!.val[k]! =
        if j.val = k then (pending c)[i]! else t.val[i]!.val[k]! ⦄ := by
  unfold Ssse3Table.new_loop2_loop0
  apply loop.spec_decr_nat (fun x => (pending x.1.iter).length)
    (fun x => x.1.count.val ≤ 16 ∧ pending x.1.iter = (pending c).drop x.1.count.val ∧
      ∀ i < 16, ∀ k < 16, x.2.val[i]!.val[k]! =
        if j.val = k ∧ i < x.1.count.val then (pending c)[i]! else t.val[i]!.val[k]!)
  · rintro ⟨⟨it, n⟩, rows⟩ ⟨hn, hi, hr⟩
    simp only at hn hi hr ⊢
    obtain ⟨o, it', hnext, hp, he⟩ := chain_next it
    unfold Ssse3Table.new_loop2_loop0.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
      hnext, bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      have h := congrArg List.length (hi.symm.trans (he rfl))
      simp only [List.length_drop, hs, List.length_nil] at h
      simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
      intro i hi k hk
      simp only [hr i hi k hk, show i < n.val by omega, and_true]
    | some b =>
      have h := congrArg List.length (hi.symm.trans hp)
      simp only [List.length_drop, hs, List.length_append, Option.toList_some, List.length_singleton] at h
      have hlt : n.val < 16 := by omega
      step*
      have hnl : n.val < (pending c).length := by omega
      have hc := hi.symm.trans hp
      rw [List.drop_eq_getElem_cons hnl, Option.toList_some, List.singleton_append,
        List.cons.injEq] at hc
      refine ⟨by omega, by rw [x_post, hc.2], ?_, by simp [hp]⟩
      intro i hi k hk
      rw [index_mut_back_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), x_post]
      split
      · rename_i hi'
        subst i
        rw [a1_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega),
          getElem!_pos (pending c) n.val hnl, hc.1]
        simp only [Nat.lt_succ_self, and_true]
        split
        · rfl
        · rw [a_post, ← getElem!_pos, hr _ hlt k hk, ite_eq_right (by omega)]
      · rw [hr i hi k hk]
        congr 1
        apply propext
        omega
  · simp

/-- Each column is the little-endian byte representation of one multiple. -/
def TableFor (h : BitVec 128) (t : Ssse3Table) : Prop :=
  ∀ j < 16, ∃ v, block v = multiple h j ∧ ∀ i < 16, t.val[i]!.val[j]! = (bytes v)[i]!

private theorem transpose_spec (h : BitVec 128) (a : Multiples)
    (ha : ∀ j < 16, block a.val[j]! = multiple h j) (t : Ssse3Table) :
    Ssse3Table.new_loop2 ⟨⟨a.val⟩, 0#usize⟩ t ⦃ out => TableFor h out ⦄ := by
  unfold Ssse3Table.new_loop2
  apply loop.spec_decr_nat (fun x => x.1.iter.rest.length)
    (fun x => x.1.count.val ≤ 16 ∧ x.1.iter.rest = a.val.drop x.1.count.val ∧
      ∀ j < x.1.count.val, ∀ i < 16, x.2.val[i]!.val[j]! = (bytes a.val[j]!)[i]!)
  · rintro ⟨⟨⟨_ | ⟨v, vs⟩⟩, n⟩, rows⟩ ⟨hn, hv, hr⟩ <;> simp only at hn hv hr ⊢
    · have h' := congrArg List.length hv
      simp at h'
      simp only [Ssse3Table.new_loop2.body, core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok, uncurry_apply_pair, WP.spec_ok]
      exact fun j hj => ⟨_, ha j hj, hr j (by omega)⟩
    · have h' := congrArg List.length hv
      simp at h'
      have hlt : n.val < 16 := by omega
      rw [List.drop_eq_getElem_cons (by simp; omega), List.cons.injEq] at hv
      simp only [Ssse3Table.new_loop2.body, core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, bind_ok, uncurry_apply_pair]
      step as ⟨n', hn'⟩
      step as ⟨lo, hlo⟩
      step as ⟨hi, hhi⟩
      simp only [lift, bind_ok, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
        core.iter.traits.iterator.Iterator.chain.default, core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default]
      let col : Chain := ⟨some ⟨(core.num.U64.to_le_bytes lo).val⟩, ⟨(core.num.U64.to_le_bytes hi).val⟩⟩
      step with column_spec n hlt col (by simp [pending, col]) rows as ⟨out, hout⟩
      refine ⟨by omega, by rw [hn', hv.2], ?_, by simp⟩
      intro j hj i hi'
      rw [hout i hi' j (by omega)]
      split
      · rename_i e
        subst j
        rw [getElem!_pos a.val n.val (by simp; omega), ← hv.1, bytes, getElem!_pos v.val 0 (by simp),
          getElem!_pos v.val 1 (by simp), ← hlo, ← hhi]
        rfl
      · exact hr j (by omega) i hi'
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
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_ok, Std.Array.make_val,
    core.iter.traits.iterator.Iterator.enumerate.trait_default, core.iter.traits.iterator.Iterator.enumerate.default]
  step with seed_spec [8#usize, 4#usize, 2#usize, 1#usize] _ _ (by simp) as ⟨a, ha⟩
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
