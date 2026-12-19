module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Neon.Mixing
public import Rind.Argon2.Permutation
public import Rind.Argon2Neon.Access
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.argon2neon.low.aarch64.argon2

namespace Rind.Argon2.Neon
open Pairs

abbrev Registers := Std.Array (BitVec 128) 8#usize
abbrev Batch := Std.Array Registers 2#usize

def pack (s : State) : Registers :=
  Std.Array.make 8#usize [pair s.val[0]! s.val[1]!, pair s.val[2]! s.val[3]!,
    pair s.val[4]! s.val[5]!, pair s.val[6]! s.val[7]!, pair s.val[8]! s.val[9]!,
    pair s.val[10]! s.val[11]!, pair s.val[12]! s.val[13]!, pair s.val[14]! s.val[15]!]

def batch (a b : State) : Batch := Std.Array.make 2#usize [pack a, pack b]

def shuffleBoth (f : Registers → Result Registers) (v : Batch) : Result Batch := do
  let a ← v.index_usize 0#usize
  let b ← v.index_usize 1#usize
  let a ← f a
  let b ← f b
  ok (Std.Array.make 2#usize [a, b])

inductive Fill where
  | neon
  | sha3

def round (fill : Fill) (v : Batch) : Result Batch := do
  let g1 := match fill with | .neon => neon.g1 | .sha3 => sha3.g1
  let g2 := match fill with | .neon => neon.g2 | .sha3 => sha3.g2
  let v ← g1 v
  let v ← g2 v
  let v ← shuffleBoth diagonalize v
  let v ← g1 v
  let v ← g2 v
  shuffleBoth undiagonalize v

private theorem batches {x y a b : Registers} :
    ok (Std.Array.make 2#usize [x, y]) = ok (Std.Array.make 2#usize [a, b]) ↔
      x.val = a.val ∧ y.val = b.val := by
  rw [ok.injEq]
  constructor
  · intro h
    have h' := congrArg Std.Array.val h
    simp only [Array.make_val, List.cons.injEq] at h'
    exact ⟨congrArg Std.Array.val h'.1, congrArg Std.Array.val h'.2.1⟩
  · rintro ⟨h, k⟩
    rw [Std.Array.ext _ _ h, Std.Array.ext _ _ k]

set_option maxHeartbeats 1200000 in
theorem round_spec (fill : Fill) (a b : State) :
    round fill (batch a b) = ok (batch (permute a) (permute b)) := by
  have n32 : (⟨(32#i32).bv⟩ : U32) = 32#u32 := rfl
  have n24 : (⟨(24#i32).bv⟩ : U32) = 24#u32 := rfl
  have n16 : (⟨(16#i32).bv⟩ : U32) = 16#u32 := rfl
  have n63 : (⟨(63#i32).bv⟩ : U32) = 63#u32 := rfl
  cases fill <;>
    simp (maxSteps := 1000000) (disch := decide) only [round, batch, pack, shuffleBoth,
      neon.g1, neon.g2, sha3.g1, sha3.g2, diagonalize, undiagonalize, bind_ok, Aeneas.Std.uncurry,
      read, write, Array.set_val_eq, Array.make_val, index_val, List.set_cons_succ, List.set_cons_zero,
      List.getElem!_cons_zero, List.getElem!_cons_nzero', Nat.reduceSub, align, umull_spec, umlal_spec,
      turn32, turn24, turn16, turn63, sha3.xor_rotr32, sha3.xor_rotr24, sha3.xor_rotr16,
      sha3.xor_rotr63, xar, permute_eq, batches, line, quartet, n32, n24, n16, n63, and_self]

end Rind.Argon2.Neon
