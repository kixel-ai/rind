module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Funs
public import Rind.Argon2.MixingSpec
@[expose] public section
open Aeneas Aeneas.Std Result
namespace Rind.Argon2

open rind.argon2 low.generic.argon2

theorem fbla_spec (x y : U64) : fbla x y = ok ⟨blaMka x.bv y.bv⟩ := by
  simp only [fbla, lift, bind_ok, blaMka, core.num.U64.wrapping_mul, core.num.U64.wrapping_add,
    UScalar.wrapping_add, UScalar.wrapping_mul, UScalar.cast]
  rfl

private theorem add_eq (x y : U64) : core.num.U64.wrapping_add x y = add x y := rfl

private theorem read_word (v : State) (i : Usize) (hi : i.val < 16) :
    v.index_usize i = ok (word v i) := by
  simp [Array.index_usize, word, hi, getElem!_pos]

private theorem write_word (v : State) (i : Usize) (x : U64) (hi : i.val < 16) :
    v.update i x = ok (v.set i x) := by
  simp [Array.update, hi]
  rfl

private theorem rotate_eq (x y : U64) (n : U32) :
    core.num.U64.rotate_right (x ^^^ y) n = rotateXor x y n := rfl

theorem gb_spec (v : State) (a b c d : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    gb v a b c d = ok (mix modifiedAdd modifiedAdd modifiedAdd v a b c d) := by
  simp (disch := assumption) only [gb, read_word, write_word, fbla_spec, lift, bind_ok,
    mix, modifiedAdd, rotate_eq]

theorem blake2b_g_spec (v : State) (a b c d : Usize) (x y : U64)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    mid.blake2b.g v a b c d x y = ok (mix (fun u w => add (add u w) x) add
      (fun u w => add (add u w) y) v a b c d) := by
  simp (disch := assumption) only [mid.blake2b.g, read_word, write_word, lift, bind_ok,
    mix, add_eq, rotate_eq]

theorem permute16_spec (v : State) : permute16 v = ok (permute v) := by
  simp (disch := decide) only [permute16, gb_spec, bind_ok, permute, schedule]

private theorem read_index (s : Sigma) (i : Usize) (hi : i.val < 16) :
    s.index_usize i = ok (index s i) := by
  simp [Array.index_usize, index, hi, getElem!_pos]

theorem blake2b_round_spec (v m : State) (s : Sigma)
    (hs : ∀ i : Usize, i.val < 16 → (index s i).val < 16) :
    mid.blake2b.round v m s = ok (blakeRound v m s) := by
  simp (disch := first | apply hs; decide | decide) only [mid.blake2b.round, read_index,
    read_word, blake2b_g_spec, bind_ok, blakeRound, schedule]

end Rind.Argon2
