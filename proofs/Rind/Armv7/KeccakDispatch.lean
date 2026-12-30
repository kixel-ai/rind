module
public import Rind.Armv7.Generated.HolLight
public import Rind.Loop
@[expose] public section

/-!
# ARMv7 Keccak-f[1600] dispatch

The integer wrapper converts between native lanes and pairs of words.
Both CPU tiers permute exactly the requested prefix of a batch.
-/

open Aeneas Aeneas.Std Result ControlFlow rind.spec

namespace rind.armv7

open low.arm.keccak1600_armv4 keccakInt

/-- Element `i` of a list a function maps without failing is its value there. -/
private theorem mapM_getElem {T U : Type} (f : T → Result U) (xs : List T) (ys : List U)
    (h : xs.mapM f = ok ys) : ∃ hl : ys.length = xs.length, ∀ i (hi : i < xs.length), f xs[i] = ok ys[i] := by
  induction xs generalizing ys with
  | nil =>
    change ok [] = ok ys at h
    rw [Result.ok.injEq] at h
    subst ys
    exact ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> simp only [hx, bind_tc_ok] at h
    all_goals try (simp at h; done)
    cases ht : xs.mapM f <;> simp only [ht, bind_tc_ok, pure_tc_eq] at h
    all_goals try (simp at h; done)
    rename_i y tail
    change ok (y :: tail) = ok ys at h
    rw [Result.ok.injEq] at h
    subst ys
    obtain ⟨hl, hf⟩ := ih tail ht
    refine ⟨by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => exact hx
    | succ i => exact hf i (by simpa using hi)

/-- A loop that converts each lane in turn writes what mapping them gives. -/
private theorem map_lanes {T U : Type} [Inhabited U] (f : T → Result U) (a : Std.Array T 25#usize)
    (ys : List U) (h : a.val.mapM f = ok ys)
    (body : core.ops.range.Range Usize × Std.Array U 25#usize →
      Result (ControlFlow (core.ops.range.Range Usize × Std.Array U 25#usize) (Std.Array U 25#usize)))
    (hbody : ∀ it out, body (it, out) = (do
      let (o, it1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (.done out)
      | some i =>
        let x ← Array.index_usize a i
        let y ← f x
        let out1 ← Array.update out i y
        ok (.cont (it1, out1))))
    (out : Std.Array U 25#usize) :
    loop body ({ start := 0#usize, «end» := 25#usize }, out) ⦃ r => r.val = ys ⦄ := by
  obtain ⟨hl, hf⟩ := mapM_getElem f a.val ys h
  have hy : ys.length = 25 := by rw [hl]; simp
  apply WP.spec_mono (rind.Loop.map_loop_spec f a (fun i y => y = ys[i]!)
    (fun i hi => by rw [hf i hi, WP.spec_ok, getElem!_pos]) body hbody out)
  intro r hr
  apply List.ext_getElem (by simp [hy])
  intro i hi hi'
  rw [← getElem!_pos r.val i hi, hr i (by simpa using hi), getElem!_pos ys i hi']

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
  unfold permute_int permute_int_loop0 permute_int_loop1
  apply WP.spec_bind (map_lanes interleave a _ (interleave_state a) _ (fun _ _ => rfl) _)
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
  apply WP.spec_mono (map_lanes deinterleave t _ he _ (fun _ _ => rfl) _)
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
