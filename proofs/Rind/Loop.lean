module
public import Aeneas
public import Rind.Bytes
public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Generic Aeneas loop and byte lemmas

Target-independent helpers shared by ML-KEM, ML-DSA, and other proofs over
Aeneas's translated loops, list writes, and little-endian byte readings.
-/

namespace rind.Loop

/-- A counted loop: its body, run from an index below `n` on a state the
invariant holds of, either continues to the next index, never past `n`, with a
state it holds of, or stops with a result `post` holds of. Stopping may come
before `n`: this states only that every result meets `post`, so a proof that
needs the loop to run to `n` shows it separately. -/
theorem range_loop' {σ τ : Type} (n : ℕ) (inv : ℕ → σ → Prop) (post : τ → Prop)
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) τ))
    (hbody : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end.val = n → it.start.val ≤ n →
      inv it.start.val s →
      body (it, s) ⦃ r => match r with
        | .done y => post y
        | .cont x => x.1.end.val = n ∧ x.1.start.val = it.start.val + 1 ∧ it.start.val < n ∧
            inv x.1.start.val x.2 ⦄)
    (it : core.ops.range.Range Usize) (s : σ) (he : it.end.val = n) (hs : it.start.val ≤ n)
    (hinv : inv it.start.val s) :
    loop body (it, s) ⦃ y => post y ⦄ := by
  apply loop.spec_decr_nat (fun x => n - x.1.start.val)
    (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ inv x.1.start.val x.2)
  · rintro ⟨it, s⟩ ⟨he, hs, hinv⟩
    apply WP.spec_mono (hbody it s he hs hinv)
    rintro (x | y) h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨⟨h1, by omega, h4⟩, by simp only; omega⟩
    · exact h
  · exact ⟨he, hs, hinv⟩

theorem range_loop {σ : Type} (n : ℕ) (inv : ℕ → σ → Prop)
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) σ))
    (hbody : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end.val = n → it.start.val ≤ n →
      inv it.start.val s →
      body (it, s) ⦃ r => match r with
        | .done y => inv n y
        | .cont x => x.1.end.val = n ∧ x.1.start.val = it.start.val + 1 ∧ it.start.val < n ∧
            inv x.1.start.val x.2 ⦄)
    (it : core.ops.range.Range Usize) (s : σ) (he : it.end.val = n) (hs : it.start.val ≤ n)
    (hinv : inv it.start.val s) :
    loop body (it, s) ⦃ y => inv n y ⦄ := by
  apply loop.spec_decr_nat (fun x => n - x.1.start.val)
    (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ inv x.1.start.val x.2)
  · rintro ⟨it, s⟩ ⟨he, hs, hinv⟩
    apply WP.spec_mono (hbody it s he hs hinv)
    rintro (x | y) h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨⟨h1, by omega, h4⟩, by simp only; omega⟩
    · exact h
  · exact ⟨he, hs, hinv⟩

theorem getElem!_set_self {α : Type _} [Inhabited α] (l : List α) (i : ℕ) (x : α) (h : i < l.length) :
    (l.set i x)[i]! = x := by
  simp [h]

theorem getElem!_set_ne {α : Type _} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, h]

/-- Bit `k` of the number little-endian bytes encode is bit `k % 8` of byte
`k / 8`. -/
theorem leNat_testBit : ∀ (l : List U8) (k : ℕ),
    (leNat l).testBit k = (l[k / 8]!).val.testBit (k % 8)
  | [], k => by
    have : ([] : List U8)[k / 8]! = 0#u8 := rfl
    rw [this]
    simp [leNat]
  | b :: l, k => by
    have e : leNat (b :: l) = 2 ^ 8 * leNat l + b.val := by
      simp only [leNat, List.map_cons, Nat.ofDigits_cons]
      ring
    have hb : b.val < 2 ^ 8 := by scalar_tac
    rw [e, Nat.testBit_two_pow_mul_add _ hb]
    split_ifs with h
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      rfl
    · rw [leNat_testBit l (k - 8)]
      obtain ⟨c, rfl⟩ : ∃ c, k = c + 8 := ⟨k - 8, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_div_right _ (by norm_num), Nat.add_mod_right]
      rfl

theorem spec_bind_ok {α β : Type} (x : α) (f : α → Result β) (P : β → Prop) (h : f x ⦃ P ⦄) :
    (do let r ← ok x; f r) ⦃ P ⦄ := by
  simpa using h

theorem spec_bind_ret {α : Type} (x : Result α) (P : α → Prop) (h : x ⦃ P ⦄) :
    (do let r ← x; ok r) ⦃ P ⦄ := by
  step with h as ⟨r, hr⟩
  exact hr

/-- A counted loop filling an array from another of its length: element `i`
is what `f` makes of element `i`. -/
theorem map_loop_spec {α β : Type} [Inhabited β] {N : Usize} (f : α → Result β) (a : Std.Array α N)
    (P : ℕ → β → Prop) (hf : ∀ i (h : i < a.val.length), f a.val[i] ⦃ y => P i y ⦄)
    (body : core.ops.range.Range Usize × Std.Array β N →
      Result (ControlFlow (core.ops.range.Range Usize × Std.Array β N) (Std.Array β N)))
    (hbody : ∀ it out, body (it, out) = (do
      let (o, it1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (.done out)
      | some i =>
        let x ← Array.index_usize a i
        let y ← f x
        let out1 ← Array.update out i y
        ok (.cont (it1, out1))))
    (out : Std.Array β N) :
    loop body ({ start := 0#usize, «end» := N }, out) ⦃ r => ∀ i < N.val, P i r.val[i]! ⦄ := by
  apply range_loop N.val (fun n (r : Std.Array β N) => ∀ i < n, P i r.val[i]!) body
    (it := { start := 0#usize, «end» := N }) (he := rfl) (hs := by simp) (hinv := by simp)
  intro it out he hs hinv
  rw [hbody]
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    have hi : it.start.val < a.val.length := by rw [a.property]; omega
    step as ⟨x, hx⟩
    apply WP.spec_bind (by rw [hx]; exact hf _ hi)
    intro y hy
    step as ⟨out1, hout⟩
    refine ⟨by rw [hen]; exact he, hst, by omega, fun i hi' => ?_⟩
    rw [hout, Std.Array.set_val_eq]
    by_cases e : i = it.start.val
    · subst e
      rwa [getElem!_set_self _ _ _ (by simp; omega)]
    · rw [getElem!_set_ne _ _ _ _ (Ne.symm e)]
      exact hinv i (by omega)
  · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
    subst ho
    simp only [WP.spec_ok]
    rwa [show it.start.val = N.val by omega] at hinv

/-- A slice of `n` elements is an array of them. -/
theorem try_from_shared {T : Type} {n : Usize} {s : Slice T} (h : s.val.length = n.val) :
    core.array.TryFromSharedArraySlice.try_from n s = ok (.Ok (.from s.val h)) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dite_eq_left (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact h))]

/-- The same of a slice it copies. -/
theorem try_from_copy {T : Type} {n : Usize} {s : Slice T} (c : core.marker.Copy T) (h : s.val.length = n.val) :
    core.array.TryFromArrayCopySlice.try_from n c s = ok (.Ok (.from s.val h)) := by
  unfold core.array.TryFromArrayCopySlice.try_from
  rw [dite_eq_left h]

/-- Reading an array's first `n` elements as an array, through a slice, as `step*` leaves the index. -/
theorem take_array {T β : Type} {N n : Usize} (h : n.val ≤ N.val) (a : Std.Array T N)
    (d : core.fmt.Debug core.array.TryFromSliceError) (k : Std.Array T n → Result β) :
    (do
      let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n } a.to_slice
      let r ← core.array.TryFromSharedArraySlice.try_from n s
      let x ← core.result.Result.unwrap d r
      k x) = k (.from (a.val.take n.val) (by simp [h])) := by
  have hi : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n } a.to_slice =
      ok (.from (a.val.take n.val) (by have := a.to_slice.property; simp at this ⊢; omega)) := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, h, List.slice]
  simp only [hi, bind_ok]
  rw [try_from_shared (by simp [h])]
  simp only [bind_ok, bind_tc_ok, core.result.Result.unwrap, Slice.from_val]

/-- Reading an array's first `n` elements as an array, through a slice it copies. -/
theorem take_array_copy {T β : Type} {N n : Usize} (h : n.val ≤ N.val) (a : Std.Array T N)
    (c : core.marker.Copy T) (d : core.fmt.Debug core.array.TryFromSliceError)
    (k : Std.Array T n → Result β) :
    (do
      let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n } a.to_slice
      let r ← core.array.TryFromArrayCopySlice.try_from n c s
      let x ← core.result.Result.unwrap d r
      k x) = k (.from (a.val.take n.val) (by simp [h])) := by
  have hi : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n } a.to_slice =
      ok (.from (a.val.take n.val) (by have := a.to_slice.property; simp at this ⊢; omega)) := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, h, List.slice]
  simp only [hi, bind_ok]
  rw [try_from_copy c (by simp [h])]
  simp only [bind_ok, bind_tc_ok, core.result.Result.unwrap, Slice.from_val]

/-- Reading an array's elements from `m` on as an array, through a slice. -/
theorem drop_array {T β : Type} {N m n : Usize} (h : m.val + n.val = N.val) (a : Std.Array T N)
    (c : core.marker.Copy T) (d : core.fmt.Debug core.array.TryFromSliceError)
    (k : Std.Array T n → Result β) :
    (do
      let s ← core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := m } a.to_slice
      let r ← core.array.TryFromArrayCopySlice.try_from n c s
      let x ← core.result.Result.unwrap d r
      k x) = k (.from (a.val.drop m.val) (by simp; omega)) := by
  have hi : core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := m } a.to_slice =
      ok (a.to_slice.drop m) := by
    simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, show m.val ≤ N.val by omega]
  simp only [hi, bind_ok]
  rw [try_from_copy c (by simp; omega)]
  simp only [bind_ok, bind_tc_ok, core.result.Result.unwrap]
  congr 1
  apply Std.Array.ext
  simp

end rind.Loop
