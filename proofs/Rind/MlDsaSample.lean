import VerifiedGarbage.Spec.MlDsa

/-!
# FIPS 204's `RejNTTPoly`, in closed form

`RejNTTPoly` (Algorithm 30) keeps the first 256 coefficients its 3-byte
groups accept (`accepted`), or fails if its bytes hold fewer
(`rejNTTLoop_eq`). The groups of a longer output extend those of a shorter
one (`accepted_take_prefix`), so any output long enough gives the same
polynomial.
-/

open VG VG.Spec.MlDsa

namespace rind.spec.mldsa

/-- The coefficients `CoeffFromThreeBytes` accepts from `out`'s whole 3-byte
groups, in order. -/
def accepted : List Byte → List Zq
  | s₀ :: s₁ :: s₂ :: out => (coeffFromThreeBytes s₀ s₁ s₂).toList ++ accepted out
  | _ => []

theorem accepted_short (l : List Byte) (h : l.length < 3) : accepted l = [] := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl

theorem rejNTTLoop_short (a : List Zq) (out : List Byte) (h : out.length < 3) :
    rejNTTLoop a out = if a.length ≥ n then some a else none := by
  match out, h with
  | [], _ => simp [rejNTTLoop]
  | [_], _ => simp [rejNTTLoop]
  | [_, _], _ => simp [rejNTTLoop]

/-- `RejNTTPoly`'s loop, from `a` coefficients so far, keeps the first 256 of
those and the ones `out` adds, if there are that many. -/
theorem rejNTTLoop_eq : ∀ (out : List Byte) (a : List Zq), a.length ≤ 256 →
    rejNTTLoop a out = if 256 ≤ (a ++ accepted out).length then some ((a ++ accepted out).take 256) else none
  | s₀ :: s₁ :: s₂ :: out, a, ha => by
    rw [rejNTTLoop]
    by_cases h : a.length ≥ n
    · rw [ite_eq_left h]
      have h256 : a.length = 256 := by simp only [n] at h; omega
      rw [ite_eq_left (by simp; omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    · rw [ite_eq_right h, accepted]
      simp only [n] at h
      cases hcf : coeffFromThreeBytes s₀ s₁ s₂ with
      | none =>
        simp only [Option.toList_none, List.nil_append]
        exact rejNTTLoop_eq out a (by omega)
      | some c =>
        simp only [Option.toList_some, ← List.append_assoc]
        exact rejNTTLoop_eq out (a ++ [c]) (by simp; omega)
  | [], a, ha => by
    rw [rejNTTLoop_short a [] (by simp), accepted_short [] (by simp), List.append_nil]
    by_cases h : 256 ≤ a.length
    · rw [ite_eq_left (by simp only [n]; omega), ite_eq_left h, List.take_of_length_le (by omega)]
    · rw [ite_eq_right (by simp only [n]; omega), ite_eq_right h]
  | [x], a, ha => by
    rw [rejNTTLoop_short a [x] (by simp), accepted_short [x] (by simp), List.append_nil]
    by_cases h : 256 ≤ a.length
    · rw [ite_eq_left (by simp only [n]; omega), ite_eq_left h, List.take_of_length_le (by omega)]
    · rw [ite_eq_right (by simp only [n]; omega), ite_eq_right h]
  | [x, y], a, ha => by
    rw [rejNTTLoop_short a [x, y] (by simp), accepted_short [x, y] (by simp), List.append_nil]
    by_cases h : 256 ≤ a.length
    · rw [ite_eq_left (by simp only [n]; omega), ite_eq_left h, List.take_of_length_le (by omega)]
    · rw [ite_eq_right (by simp only [n]; omega), ite_eq_right h]

/-- Whole groups, then more bytes: the coefficients of each, in turn. -/
theorem accepted_append : ∀ (A B : List Byte), A.length % 3 = 0 →
    accepted (A ++ B) = accepted A ++ accepted B
  | s₀ :: s₁ :: s₂ :: A, B, h => by
    simp only [List.cons_append, accepted]
    rw [accepted_append A B (by simp at h; omega), List.append_assoc]
  | [], B, _ => by simp [accepted]
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h

/-- A shorter output's groups are the first of a longer one's. -/
theorem accepted_take_prefix : ∀ (S : List Byte) (L L' : Nat), L ≤ L' →
    accepted (S.take L) <+: accepted (S.take L')
  | s₀ :: s₁ :: s₂ :: S, L, L', h => by
    by_cases hL : L < 3
    · rw [accepted_short _ (by simp; omega)]
      exact List.nil_prefix
    · obtain ⟨M, rfl⟩ : ∃ M, L = M + 3 := ⟨L - 3, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', L' = M' + 3 := ⟨L' - 3, by omega⟩
      simp only [List.take_succ_cons, accepted]
      exact List.prefix_append_right_inj _ |>.2 (accepted_take_prefix S M M' (by omega))
  | [], _, _, _ => by simp [accepted]
  | [x], L, _, _ => by rw [accepted_short _ (by simp; omega)]; exact List.nil_prefix
  | [x, y], L, _, _ => by rw [accepted_short _ (by simp; omega)]; exact List.nil_prefix

/-- `RejNTTPoly`'s loop, run on enough output, is the first 256 coefficients of
any longer output. -/
theorem rejNTTLoop_take (S : List Byte) (bound L : Nat) (hL : bound ≤ L) (a : List Zq)
    (h : rejNTTLoop [] (S.take bound) = some a) :
    256 ≤ (accepted (S.take L)).length ∧ a = (accepted (S.take L)).take 256 := by
  rw [rejNTTLoop_eq _ [] (by simp), List.nil_append] at h
  by_cases h256 : 256 ≤ (accepted (S.take bound)).length
  · simp only [h256, ite_true, Option.some.injEq] at h
    subst h
    obtain ⟨T, hT⟩ := accepted_take_prefix S bound L hL
    rw [← hT]
    exact ⟨by simp; omega, by rw [List.take_append_of_le_length h256]⟩
  · simp only [h256, ite_false, reduceCtorEq] at h

/-- Any output with 256 accepted coefficients gives `RejNTTPoly`'s loop's
result, whether shorter or longer than the bound it ran within. -/
theorem rejNTTLoop_any (S : List Byte) (bound L : Nat) (a : List Zq)
    (h : rejNTTLoop [] (S.take bound) = some a) (hL : 256 ≤ (accepted (S.take L)).length) :
    a = (accepted (S.take L)).take 256 := by
  by_cases hbl : bound ≤ L
  · exact (rejNTTLoop_take S bound L hbl a h).2
  · rw [rejNTTLoop_eq _ [] (by simp), List.nil_append] at h
    by_cases h256 : 256 ≤ (accepted (S.take bound)).length
    · simp only [h256, ite_true, Option.some.injEq] at h
      subst h
      obtain ⟨T, hT⟩ := accepted_take_prefix S L bound (by omega)
      rw [← hT, List.take_append_of_le_length hL]
    · simp only [h256, ite_false, reduceCtorEq] at h

end rind.spec.mldsa
