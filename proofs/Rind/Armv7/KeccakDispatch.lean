module
public import Rind.Armv7.Generated.HolLight
@[expose] public section

/-!
# ARMv7 Keccak-f[1600] dispatch

The integer wrapper converts between native lanes and pairs of words.
Both CPU tiers permute exactly the requested prefix of a batch.
-/

open Aeneas Aeneas.Std Result ControlFlow rind.spec

namespace rind.armv7

open low.arm.keccak1600_armv4 keccakInt

-- A function item leaves the closure unchanged. The array map's left fold
-- therefore calls the same conversion in the same order as List.mapM.
private theorem map_lanes {T U : Type} (inst : core.ops.function.FnMut (T → Result U) T U)
    (a : Std.Array T 25#usize) (f : T → Result U)
    (call : ∀ x, inst.call_mut f x = (do let y ← f x; ok (y, f)))
    (ys : List U) (h : a.val.mapM f = ok ys) :
    core.array.Array.map inst a f ⦃ r => r.val = ys ⦄ := by
  have fold (xs : List T) (acc : List U) (zs : List U) (hz : xs.mapM f = ok zs) :
      xs.foldlM (m := Result) (fun (l, g) x => do
        let (y, g) ← inst.call_mut g x
        ok (l ++ [y], g)) (acc, f) = ok (acc ++ zs, f) ∧ zs.length = xs.length := by
    induction xs generalizing acc zs with
    | nil =>
      change ok [] = ok zs at hz
      rw [Result.ok.injEq] at hz
      subst zs
      rw [List.append_nil]
      exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      rw [List.mapM_cons] at hz
      cases hx : f x <;> simp only [hx, bind_tc_ok] at hz
      all_goals try (simp at hz; done)
      cases ht : xs.mapM f <;> simp only [ht, bind_tc_ok, pure_tc_eq] at hz
      all_goals try (simp at hz; done)
      rename_i y tail
      change ok (y :: tail) = ok zs at hz
      rw [Result.ok.injEq] at hz
      subst zs
      obtain ⟨hf, hl⟩ := ih (acc ++ [y]) tail ht
      simp [List.foldlM_cons, call, hx, hf, hl]
  obtain ⟨hf, hl⟩ := fold a.val [] ys h
  unfold core.array.Array.map
  rw [hf, bind_ok]
  simp [hl]

private theorem pair_eq (p : Std.Array U32 2#usize) (x : BitVec 64)
    (h : p.val[0]!.bv = (splitLane x).1 ∧ p.val[1]!.bv = (splitLane x).2) :
    p = keccakInt.words x := by
  obtain ⟨u, v, e⟩ := List.length_eq_two.mp (show p.val.length = 2 by simp)
  rw [e] at h
  apply Std.Array.ext
  rw [e]
  change [u, v] = [⟨(splitLane x).1⟩, ⟨(splitLane x).2⟩]
  change u.bv = _ ∧ v.bv = _ at h
  rw [← h.1, ← h.2]

/-- The Rust integer permutation, including both lane maps. -/
theorem permute_int_spec (a : Std.Array U64 25#usize) :
    permute_int a ⦃ r => lanes r = keccak 24 (lanes a) ⦄ := by
  unfold permute_int
  apply WP.spec_bind (map_lanes P.Insts.CoreOpsFunctionFnMutTupleU64ArrayU322 a
    interleave (fun _ => rfl) _ (interleave_state a))
  intro s hs
  apply WP.spec_bind (permute_interleaved_spec_generated s (lanes a) (by
    intro j hj
    rw [hs, getElem!_pos _ j (by simpa using hj), List.getElem_map,
      getElem!_pos (lanes a) j (by simpa using hj)]
    exact ⟨rfl, rfl⟩))
  intro t ht
  have out : t.val = (keccak 24 (lanes a)).map keccakInt.words := by
    have len : (keccak 24 (lanes a)).length = 25 := by rfl
    apply List.ext_getElem (by simp [len])
    intro j hj hj'
    have h := pair_eq _ _ (ht j (by simpa using hj))
    rw [getElem!_pos t.val j hj, getElem!_pos _ j (by simpa using hj')] at h
    rw [List.getElem_map, h]
  have decode := deinterleave_keccak a
  rw [← out] at decode
  cases he : t.val.mapM deinterleave <;> simp [he] at decode
  apply WP.spec_mono (map_lanes P.Insts.CoreOpsFunctionFnMutTupleArrayU322U64 t
    deinterleave (fun _ => rfl) _ he)
  intro r hr
  exact (congrArg (List.map (fun x : U64 => x.bv)) hr).trans decode.1

/-- The CPU check returns on either tier. -/
def NeonChecked : Prop := ∃ o, low.arm.cpu.HaveNeon.check = ok o

/-- The assembly carries its own round constants on both tiers. -/
theorem keccak_single (h : NeonChecked) (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize) :
    sha3_keccak_f1600 a rc ⦃ r => lanes r = keccak 24 (lanes a) ⦄ := by
  obtain ⟨o, ho⟩ := h
  rw [sha3_keccak_f1600, ho, bind_ok]
  cases o with
  | none => exact permute_int_spec a
  | some t => exact permute_neon_spec_generated t a

/-- The indexed loops preserve all states beyond the requested prefix. -/
theorem keccak_prefix (h : NeonChecked) (N : Usize) (hN : N.val ≤ 4)
    (a : Std.Array (Std.Array U64 25#usize) 4#usize) (rc : Std.Array U64 24#usize) :
    sha3_keccak_nof4_f1600 N a rc ⦃ r =>
      states r = ((states a).take N.val).map (keccak 24) ++ (states a).drop N.val ⦄ := by
  obtain ⟨o, ho⟩ := h
  unfold sha3_keccak_nof4_f1600
  step
  rw [ho, bind_ok]
  cases o <;> simp only [sha3_keccak_nof4_f1600_loop0, sha3_keccak_nof4_f1600_loop1] <;>
    apply loop.spec_decr_nat (fun x => N.val - x.1.start.val)
      (fun x => x.1.start.val ≤ N.val ∧ x.1.end.val = N.val ∧
        states x.2 = ((states a).take x.1.start.val).map (keccak 24) ++ (states a).drop x.1.start.val)
  all_goals try (simp; done)
  all_goals
    rintro ⟨it, st⟩ ⟨hs, he, hst⟩
    simp only at hs he hst ⊢
    first | unfold sha3_keccak_nof4_f1600_loop0.body | unfold sha3_keccak_nof4_f1600_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step with Array.index_mut_usize_spec st it.start (by simp; omega) as ⟨x, back, hx, hback⟩
      first | step with permute_int_spec x as ⟨y, hy⟩
            | step with permute_neon_spec_generated _ x as ⟨y, hy⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, ?_, by omega⟩
      change lanes y = keccak 24 (lanes x) at hy
      rw [hback, hst', states_set (states a) st it.start (by omega) hst y (by
        rw [hy, hx, getElem!_pos st.val it.start.val (by simp; omega)])]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have hN' : it.start.val = N.val := by omega
      simpa [hN'] using hst

/-- All four states are permuted in order. -/
theorem keccak_four (h : NeonChecked) (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (rc : Std.Array U64 24#usize) :
    sha3_keccak4_f1600 a rc ⦃ r => states r = (states a).map (keccak 24) ⦄ := by
  apply WP.spec_mono (keccak_prefix h 4#usize (by decide) a rc)
  intro r hr
  exact hr.trans (take_map_drop_four _ _ (by simp))

/-- The entry guard, debug assertion, and public feature probe return. -/
def RunsSha3 : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧ NeonChecked

theorem sha3_new_secret_spec (h : RunsSha3) : low.entry.Entry.new_secret ⦃ _ => True ⦄ := by
  obtain ⟨e, he⟩ := h.1
  simp [he]

theorem sha3_assert_held_spec (h : RunsSha3) : low.entry.Entry.assert_held ⦃ _ => True ⦄ := by
  simp [h.2.1]

theorem keccak_f1600_spec (h : RunsSha3) (a : Std.Array U64 25#usize) :
    sha3_keccak_f1600 a mid.sha3.RC ⦃ r => lanes r = keccak 24 (lanes a) ⦄ :=
  keccak_single h.2.2 a _

theorem keccak4_f1600_spec (h : RunsSha3) (a : Std.Array (Std.Array U64 25#usize) 4#usize) :
    sha3_keccak4_f1600 a mid.sha3.RC ⦃ r => states r = (states a).map (keccak 24) ⦄ :=
  keccak_four h.2.2 a _

theorem keccak_nof4_f1600_spec (h : RunsSha3) (N : Usize) (hN : 1 ≤ N.val ∧ N.val ≤ 4)
    (a : Std.Array (Std.Array U64 25#usize) 4#usize) :
    sha3_keccak_nof4_f1600 N a mid.sha3.RC ⦃ r =>
      (states r).take N.val = ((states a).take N.val).map (keccak 24) ⦄ := by
  apply WP.spec_mono (keccak_prefix h.2.2 N hN.2 a _)
  intro r hr
  rw [hr, take_loop _ _ (by simpa using hN.2)]

end rind.armv7
