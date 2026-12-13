module
public import Aeneas
public import Rind.Spec
public import Rind.Bytes
@[expose] public section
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

end rind.Loop
