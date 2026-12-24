module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Funs
public import Rind.KeccakStates
public import Rind.X86_64.KeccakLanesLayout
import Rind.X86_64.KeccakLanesBridge
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Interleaved Keccak states in Rust

`sha3_keccak8_f1600` and `mlkem_sample_poly_ntt_8x` hold eight states as rows
of words, word `j` of row `k` being lane `k` of state `j` (`grid`). This file
states the assembly blocks they call on those rows.
-/

namespace rind.x86_64.keccakLanes

/-- The row of `c` words `f`. -/
def row (c : Usize) (f : Nat → BitVec 64) : Std.Array U64 c :=
  Array.make c ((List.range c.val).map fun i => ⟨f i⟩) (by simp)

/-- The first `n` lanes of the `c` states `S`, interleaved. -/
def grid (c n : Usize) (S : Nat → List (BitVec 64)) : Std.Array (Std.Array U64 c) n :=
  Array.make n ((List.range n.val).map fun k => row c fun i => (S i)[k]!) (by simp)

theorem row_get {c : Usize} (f : Nat → BitVec 64) {i : Nat} (hi : i < c.val) :
    ((row c f).val[i]!).bv = f i := by
  rw [row, Array.make_val, getElem!_pos _ i (by simp; omega), List.getElem_map, List.getElem_range]

theorem u64_ext {a b : U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simp_all

theorem eq_row {c : Usize} {a : Std.Array U64 c} {f : Nat → BitVec 64}
    (h : ∀ i < c.val, (a.val[i]!).bv = f i) : a = row c f := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp [row])
  intro i h1 h2
  have hi : i < c.val := by simpa using h1
  apply u64_ext
  rw [← getElem!_pos a.val i h1, ← getElem!_pos (row c f).val i h2, h i hi, row_get f hi]

theorem row_congr {c : Usize} {f g : Nat → BitVec 64} (h : ∀ i < c.val, f i = g i) :
    row c f = row c g :=
  eq_row fun i hi => by rw [row_get f hi, h i hi]

theorem grid_get {c n : Usize} (S : Nat → List (BitVec 64)) {k : Nat} (hk : k < n.val) :
    (grid c n S).val[k]! = row c fun i => (S i)[k]! := by
  rw [grid, Array.make_val, getElem!_pos _ k (by simp; omega), List.getElem_map, List.getElem_range]

theorem eq_grid {c n : Usize} {a : Std.Array (Std.Array U64 c) n} {S : Nat → List (BitVec 64)}
    (h : ∀ k < n.val, a.val[k]! = row c fun i => (S i)[k]!) : a = grid c n S := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp [grid])
  intro k h1 h2
  have hk : k < n.val := by simpa using h1
  rw [← getElem!_pos a.val k h1, ← getElem!_pos (grid c n S).val k h2, h k hk, grid_get S hk]

theorem bits_get {c n : Usize} (a : Std.Array (Std.Array U64 c) n) {k j : Nat} (hk : k < n.val) (hj : j < c.val) :
    ((bits a)[k]!)[j]! = ((a.val[k]!).val[j]!).bv := by
  have hk' : k < a.val.length := by simpa using hk
  have hj' : j < (a.val[k]).val.length := by simpa using hj
  rw [bits, getElem!_pos _ k (by simpa using hk'), List.getElem_map, getElem!_pos _ j (by simpa using hj'),
    List.getElem_map, getElem!_pos a.val k hk', getElem!_pos _ j hj']

/-- A row the assembly writes is Rust's row of the same words. -/
theorem row_of_bits {c n : Usize} (a : Std.Array (Std.Array U64 c) n) {k : Nat} (hk : k < n.val)
    {f : Nat → BitVec 64} (h : (bits a)[k]! = (List.range c.val).map f) : a.val[k]! = row c f := by
  refine eq_row fun i hi => ?_
  rw [← bits_get a hk hi, h, getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range]

theorem state_grid {c : Usize} (S : Nat → List (BitVec 64)) {j : Nat} (hj : j < c.val) (hl : (S j).length = 25) :
    state (bits (grid c 25#usize S)) j = S j := by
  apply List.ext_getElem (by simp [state, hl])
  intro k h1 h2
  have hk : k < (25#usize : Usize).val := by rw [hl] at h2; exact h2
  simp only [state, List.getElem_map, List.getElem_range]
  rw [← getElem!_pos (S j) k h2, bits_get _ hk hj, grid_get S hk, row_get _ hj]

theorem length_keccak24 (L : List (BitVec 64)) : (keccak 24 L).length = 25 := by
  show (keccakRound _ (keccak 23 L)).length = 25
  simp only [keccakRound, keccakRoundWith, List.length_cons, List.length_nil]

/-- `CONSTANTS` is the table the assembly is proven against. -/
theorem constants_bv :
    low.x86_64.sha3_keccak_lanes.CONSTANTS.val.map (·.bv) = constants := by
  unfold low.x86_64.sha3_keccak_lanes.CONSTANTS
  rfl

/-! ## The blocks -/

theorem permute8_spec (S : Nat → List (BitVec 64)) (hS : ∀ j < 8, (S j).length = 25) :
    low.x86_64.sha3_keccak_lanes.permute8 (grid 8#usize 25#usize S) low.x86_64.sha3_keccak_lanes.CONSTANTS
      ⦃ r => r = grid 8#usize 25#usize fun j => keccak 24 (S j) ⦄ := by
  refine WP.spec_mono (permute8_rows _ _ constants_bv) fun r hr => eq_grid fun k hk => ?_
  rw [row_of_bits r hk (hr k hk)]
  exact row_congr fun j hj => by rw [state_grid S hj (hS j hj)]

theorem transpose_get (v : List (List (BitVec 64))) {c n i j : Nat} (hi : i < n) (hj : j < c) :
    ((transpose v c n)[j]!)[i]! = (v[i]!)[j]! := by
  rw [transpose, getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range,
    getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range]

/-- Eight states, interleaved. -/
theorem interleave_spec (out : Std.Array (Std.Array U64 8#usize) 25#usize)
    (a : Std.Array (Std.Array U64 25#usize) 8#usize) :
    low.x86_64.sha3_keccak_lanes.interleave out a
      ⦃ r => r = grid 8#usize 25#usize fun j => lanes (a.val[j]!) ⦄ := by
  refine WP.spec_mono (interleave_rows out a) fun r hr => ?_
  refine eq_grid fun k hk => eq_row fun j hj => ?_
  have hk' : k < (a.val[j]!).val.length := by simpa using hk
  rw [← bits_get r hk hj, hr, transpose_get (c := 25) (n := 8) _ hj hk, bits_get a hj hk, lanes,
    getElem!_pos _ k hk', getElem!_pos (List.map _ _) k (by simpa using hk'), List.getElem_map]

/-- Eight interleaved states, apart. -/
theorem deinterleave_spec (out : Std.Array (Std.Array U64 25#usize) 8#usize) (S : Nat → List (BitVec 64))
    (hS : ∀ j < 8, (S j).length = 25) :
    low.x86_64.sha3_keccak_lanes.deinterleave out (grid 8#usize 25#usize S)
      ⦃ r => ∀ j < 8, lanes (r.val[j]!) = S j ⦄ := by
  refine WP.spec_mono (deinterleave_rows out _) fun r hr j hj => ?_
  apply List.ext_getElem (by simp [hS j hj])
  intro k h1 h2
  have hk : k < 25 := by rw [hS j hj] at h2; exact h2
  have hk' : k < (r.val[j]!).val.length := by simpa using hk
  rw [List.getElem_map, ← getElem!_pos _ k hk', ← bits_get r (c := 25#usize) (n := 8#usize) hj hk, hr,
    transpose_get (c := 8) (n := 25) _ hk hj, bits_get _ hk hj, grid_get S hk, row_get _ hj, getElem!_pos _ k h2]

/-- `sha3_keccak8_f1600::permute`: Keccak-f on each of eight states. -/
theorem permute_states_spec (a : Std.Array (Std.Array U64 25#usize) 8#usize) :
    low.x86_64.sha3_keccak8_f1600.permute a ⦃ r => states8 r = (states8 a).map (keccak 24) ⦄ := by
  unfold low.x86_64.sha3_keccak8_f1600.permute
  step with interleave_spec as ⟨v, hv⟩
  subst hv
  step with permute8_spec (fun j => lanes (a.val[j]!)) (fun j _ => by simp) as ⟨w, hw⟩
  subst hw
  refine WP.spec_mono (deinterleave_spec a _ fun j _ => length_keccak24 _) fun r hr => ?_
  apply List.ext_getElem (by simp)
  intro j h1 h2
  have hj : j < 8 := by simpa using h1
  rw [← getElem!_pos _ j h1, states8_getElem! r j hj, hr j hj, List.getElem_map, ← getElem!_pos,
    states8_getElem! a j hj]

end rind.x86_64.keccakLanes
