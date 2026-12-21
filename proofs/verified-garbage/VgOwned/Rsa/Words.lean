-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.Spec.Rsa.Contract
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem

open VG

-- The postcondition reads only the output words. Offsets can wrap, so
-- bound the residue modulo 2^64 by the natural byte offset.
public theorem rind.vg.wordsAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat}
    (h : ∀ a, Region.Contains ⟨o, n * 8⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.wordsAt m₂ o n = Spec.Rsa.wordsAt m₁ o n :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have index := List.mem_range.mp hi
    rw [Offset.add_add]
    refine (h _ ?_).symm
    simp only [Region.Contains]
    rw [BitVec.add_comm o, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * i + t) (2 ^ 64)
    simp only [Nat.reduceDiv] at ht
    omega
