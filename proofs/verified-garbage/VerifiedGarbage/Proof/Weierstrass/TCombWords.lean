module

public import VerifiedGarbage.Impl.Weierstrass.TCombWords
public import VerifiedGarbage.Proof.Weierstrass.Comb
public import VerifiedGarbage.Proof.Mont.Words
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# The comb's tables as words: their length and their entries

`tcombWords` of `J` tables of `H` entries each has `J H 2n` words
(`tcombWords_length`), and the words of entry `m` of table `j` are its
coordinates' (`tcombWords_getD`), on any target.
-/

@[expose] public section

namespace VG.Proof.Weierstrass

open VG VG.Proof.Mont VG.Impl.Weierstrass

theorem length_flatMap_uniform {α β : Type} (f : α → List β) (k : Nat) :
    ∀ (l : List α), (∀ x ∈ l, (f x).length = k) → (l.flatMap f).length = l.length * k
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, h x (List.mem_cons_self ..),
      length_flatMap_uniform f k l (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem tcombWords_entry_len (n R p : Nat) (xy : Nat × Nat) :
    ((List.range n).map (wordOf (xy.1 * R % p)) ++ (List.range n).map (wordOf (xy.2 * R % p))).length =
      2 * n := by simp; omega_using []

theorem tcombWords_length {n R p H J : Nat} {tbl : List (List (Nat × Nat))} (hJ : tbl.length = J)
    (hH : ∀ j < J, (tbl.getD j []).length = H) :
    (tcombWords n R p tbl).length = J * (H * (2 * n)) := by
  unfold tcombWords
  rw [length_flatMap_uniform _ (H * (2 * n)) _ (fun t ht => by
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht
    have := hH j' (by omega_using [hJ, hj'])
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at this
    simp only [Option.getD_some] at this
    rw [length_flatMap_uniform _ (2 * n) _ fun xy _ => tcombWords_entry_len n R p xy, this]), hJ]

/-- Element `q k + r` of a list of lists of `k` elements each. -/
theorem getD_flatMap_uniform {α β : Type} (f : α → List β) (k : Nat) (d : β) :
    ∀ (l : List α) (da : α), (∀ x ∈ l, (f x).length = k) → ∀ q < l.length, ∀ r < k,
      (l.flatMap f).getD (q * k + r) d = (f (l.getD q da)).getD r d
  | [], _, _, q, hq, _, _ => absurd hq (Nat.not_lt_zero _)
  | x :: l, da, h, q, hq, r, hr => by
    have hx := h x (List.mem_cons_self ..)
    rw [List.flatMap_cons]
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega_using [hr, hx]), ← List.getD_eq_getElem?_getD]
    | succ q =>
      simp only [List.getD_cons_succ, List.length_cons] at hq ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hx, Nat.succ_mul]; omega_using []), hx,
        show (q + 1) * k + r - k = q * k + r by rw [Nat.succ_mul]; omega_using [], ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_uniform f k d l da (fun y hy => h y (List.mem_cons_of_mem _ hy)) q (by omega_using [hq]) r hr

/-- Word `i < 2n` of entry `m` of table `j`: its `x`'s words, then its `y`'s. -/
theorem tcombWords_getD {n R p H J : Nat} {tbl : List (List (Nat × Nat))} (hJ : tbl.length = J)
    (hH : ∀ j < J, (tbl.getD j []).length = H) {j m i : Nat} (hj : j < J) (hm : m < H) (hi : i < 2 * n) :
    (tcombWords n R p tbl).getD (j * (H * (2 * n)) + m * (2 * n) + i) 0 =
      if i < n then wordOf ((combAt tbl j m).1 * R % p) i else wordOf ((combAt tbl j m).2 * R % p) (i - n) := by
  unfold tcombWords
  rw [Nat.add_assoc, getD_flatMap_uniform _ (H * (2 * n)) 0 tbl [] (fun t ht => by
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht
      have := hH j' (by omega_using [hJ, hj'])
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at this
      simp only [Option.getD_some] at this
      rw [length_flatMap_uniform _ (2 * n) _ fun xy _ => tcombWords_entry_len n R p xy, this]) j
      (by omega_using [hJ, hj]) _ (by
      refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) ?_
      have := Nat.mul_le_mul_right (2 * n) (show m + 1 ≤ H from hm)
      rwa [Nat.succ_mul] at this)]
  rw [getD_flatMap_uniform _ (2 * n) 0 _ (0, 0) (fun xy _ => tcombWords_entry_len n R p xy) m
    (by rw [hH j hj]; exact hm) i hi]
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < n
  · rw [List.getElem?_append_left (by simp; exact h), List.getElem?_map, List.getElem?_range h]
    simp [h, combAt]
  · rw [List.getElem?_append_right (by simp; omega_using [h]), List.getElem?_map, List.length_map,
      List.length_range, List.getElem?_range (by omega_using [hi])]
    simp [h, combAt]

/-- The `x` and `y` of entry `m` of table `j`, in Montgomery form, at
`16 n m` and `16 n m + 8 n` bytes into the table, at `T + 16 n H j`, in a
memory holding the tables' words at `T`. -/
theorem tcombWords_entry {mem : Mem} {T : Addr} {n R p H J : Nat} {tbl : List (List (Nat × Nat))}
    (hT : ∀ i < (tcombWords n R p tbl).length,
      mem.readW (T + BitVec.ofNat 64 (8 * i)) 64 = (tcombWords n R p tbl).getD i 0)
    (hJ : tbl.length = J) (hH : ∀ j < J, (tbl.getD j []).length = H) {j m : Nat} (hj : j < J)
    (hm : m < H) (hx : (combAt tbl j m).1 * R % p < 2 ^ (64 * n))
    (hy : (combAt tbl j m).2 * R % p < 2 ^ (64 * n)) :
    wordsVal mem (T + BitVec.ofNat 64 (j * (16 * n * H))) (16 * n * m) n = (combAt tbl j m).1 * R % p ∧
    wordsVal mem (T + BitVec.ofNat 64 (j * (16 * n * H))) (16 * n * m + 8 * n) n =
      (combAt tbl j m).2 * R % p := by
  have hlen := tcombWords_length (n := n) (R := R) (p := p) hJ hH
  have hidx : ∀ i < 2 * n, j * (H * (2 * n)) + m * (2 * n) + i < J * (H * (2 * n)) := fun i hi => by
    have h1 : j * (H * (2 * n)) + m * (2 * n) + i < j * (H * (2 * n)) + H * (2 * n) := by
      have := Nat.mul_le_mul_right (2 * n) (show m + 1 ≤ H from hm)
      rw [Nat.succ_mul] at this; omega_using [hi, this]
    have h2 : j * (H * (2 * n)) + H * (2 * n) ≤ J * (H * (2 * n)) := by
      have := Nat.mul_le_mul_right (H * (2 * n)) (show j + 1 ≤ J from hj)
      rwa [Nat.succ_mul] at this
    omega_using [h1, h2]
  have hw : ∀ i < 2 * n, word mem (T + BitVec.ofNat 64 (j * (16 * n * H))) (16 * n * m + 8 * i) =
      (tcombWords n R p tbl).getD (j * (H * (2 * n)) + m * (2 * n) + i) 0 := fun i hi => by
    rw [← hT _ (by rw [hlen]; exact hidx i hi), word, off, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
    grind
  constructor
  · refine wordsVal_of_shifts _ _ _ _ _ hx fun i hi => ?_
    rw [hw i (by omega_using [hi]), tcombWords_getD hJ hH hj hm (by omega_using [hi])]; simp only [hi, ↓reduceIte]; rfl
  · refine wordsVal_of_shifts _ _ _ _ _ hy fun i hi => ?_
    rw [show 16 * n * m + 8 * n + 8 * i = 16 * n * m + 8 * (n + i) by omega_using [], hw (n + i) (by omega_using [hi]),
      tcombWords_getD hJ hH hj hm (by omega_using [hi])]
    simp only [show ¬ n + i < n by omega_using [], ↓reduceIte, Nat.add_sub_cancel_left]; rfl

/-- `[T, T + L)` within a region holds the ranges at offsets of `T` within it. -/
theorem Region.contains_off {r : Region} {T : Addr} {L d n : Nat} (h : r.Contains T L)
    (hd : d + n ≤ L) : r.Contains (T + BitVec.ofNat 64 d) n := by
  unfold Region.Contains at *
  have e : T + BitVec.ofNat 64 d - r.base = (T - r.base) + BitVec.ofNat 64 d := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 d),
      ← BitVec.add_assoc]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le ((T - r.base).toNat + d % 2 ^ 64) (2 ^ 64)
  have := Nat.mod_le d (2 ^ 64)
  omega_using [h, hd]

/-- Element `i` of `evens l` is element `2 i` of `l`. -/
theorem evens_getD {α : Type} (d : α) : ∀ (l : List α) (i : Nat), (evens l).getD i d = l.getD (2 * i) d
  | [], i => by simp [evens]
  | [a], 0 => rfl
  | [a], i + 1 => by simp [evens, Nat.mul_add]
  | a :: b :: l, 0 => rfl
  | a :: b :: l, i + 1 => by simpa [evens, Nat.mul_add] using evens_getD d l i

theorem evens_length {α : Type} : ∀ l : List α, (evens l).length = (l.length + 1) / 2
  | [] => by simp [evens]
  | [a] => by simp [evens]
  | a :: b :: l => by simp only [evens, List.length_cons, evens_length l]; omega

/-- `oddRows tbl` is one table, of `(H + 1) / 2` entries for a first row of `H`. -/
theorem oddRows_rows {tbl : List (List (Nat × Nat))} {J H : Nat} (hJ : tbl.length = J)
    (hH : ∀ j < J, (tbl.getD j []).length = H) (hJ0 : 0 < J) :
    ∀ j < 1, ((oddRows tbl).getD j []).length = (H + 1) / 2 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  have h := hH 0 hJ0
  cases tbl with
  | nil => simp at hJ; omega
  | cons r _ => simp only [oddRows, List.headD_cons, List.getD_cons_zero, evens_length] at h ⊢; rw [h]

/-- Entry `m` of `oddRows tbl` is entry `2 m` of `tbl`'s first row. -/
theorem oddRows_combAt (tbl : List (List (Nat × Nat))) (m : Nat) :
    combAt (oddRows tbl) 0 m = combAt tbl 0 (2 * m) := by
  cases tbl with
  | nil => simp [oddRows, combAt, evens]
  | cons r _ => simp only [oddRows, combAt, List.headD_cons, List.getD_cons_zero, evens_getD]


end VG.Proof.Weierstrass
