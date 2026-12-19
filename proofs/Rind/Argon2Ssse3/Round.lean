module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Ssse3.Mixing
public import Rind.Argon2.Permutation
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.argon2ssse3.low.x86_64.argon2_ssse3_impl

namespace Rind.Argon2.Ssse3
open Pairs

abbrev Vectors := Std.Array (BitVec 128) 64#usize

def indices (pick : Nat → Usize) : Std.Array Usize 8#usize :=
  Std.Array.make 8#usize [pick 0, pick 1, pick 2, pick 3, pick 4, pick 5, pick 6, pick 7]

def pairAt (s : State) (j : Nat) := pair s.val[2 * j]! s.val[2 * j + 1]!

def scatter (v : Vectors) (pick : Nat → Usize) (s : State) :=
  (List.range 8).foldl (fun w j => w.set (pick j) (pairAt s j)) v

private theorem pick_index (pick : Nat → Usize) (i : Usize) (hi : i.val < 8) :
    (indices pick).index_usize i = ok (pick i.val) := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq, indices, Array.make_val]
  generalize i.val = n at hi ⊢
  interval_cases n <;> rfl

private theorem read (v : Vectors) (pick : Nat → Usize) (s : State)
    (hb : ∀ i < 8, (pick i).val < 64)
    (hr : ∀ i < 8, v.val[(pick i).val]! = pairAt s i) (i : Nat) (hi : i < 8) :
    v.index_usize (pick i) = ok (pairAt s i) := by
  have h : (pick i).val < v.val.length := by simpa using hb i hi
  rw [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem h,
    ← getElem!_pos v.val, hr i hi]

private theorem write (pick : Nat → Usize) (hb : ∀ i < 8, (pick i).val < 64)
    (v : Vectors) (i : Nat) (x : BitVec 128) (hi : i < 8) :
    v.update (pick i) x = ok (v.set (pick i) x) := by
  have h : (pick i).val < v.val.length := by simpa using hb i hi
  rw [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rfl

/-- Any eight in-bounds pairs gathered from a line are replaced with
the eight pairs of its scalar permutation, in the same order. -/
theorem round_spec (v : Vectors) (pick : Nat → Usize) (s : State)
    (hb : ∀ i < 8, (pick i).val < 64)
    (hr : ∀ i < 8, v.val[(pick i).val]! = pairAt s i) :
    ssse3_round v (indices pick) = ok (scatter v pick (permute s)) := by
  simp (maxSteps := 1000000) (disch := decide) only [ssse3_round, pick_index, bind_ok,
    Aeneas.Std.uncurry, read v pick s hb hr, pairAt, ssse3_g1, ssse3_g2, ssse3_diagonalize, ssse3_undiagonalize,
    core.core_arch.x86.sse2._mm_xor_si128, core.mem.swap, blamka_spec, turn32, turn24,
    turn16, turn63, align, write pick hb, permute_eq]
  rfl

end Rind.Argon2.Ssse3
