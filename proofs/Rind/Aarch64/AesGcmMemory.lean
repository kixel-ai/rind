module
public import Rind.Aarch64.Asm
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm

namespace rind.aarch64.aesGcm

/-!
# Whole blocks written in place

The memory after a loop writes its output blocks one at a time, and how each
reads back, for a buffer of any alignment.
-/

/-- Memory after the first `n` output blocks have been written. -/
def storeBlocks (m : Mem) (a : Addr) (o : Nat → BitVec 128) : Nat → Mem
  | 0 => m
  | i + 1 => (storeBlocks m a o i).write (a + BitVec.ofNat 64 (16 * i)) 16 (o i)

set_option maxRecDepth 12000 in
theorem read_block (m : Mem) (a : Addr) (v : BitVec 128) : (m.write a 16 v).read a 16 = v := by
  simp only [Mem.read, Mem.write, BitVec.add_assoc, BitVec.reduceAdd, add_sub_left,
    BitVec.sub_self, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat, Nat.reduceMul, BitVec.ofNat_eq_ofNat]
  bv_decide

theorem storeBlocks_other (m : Mem) (a : Addr) (o : Nat → BitVec 128) (x : Addr) :
    ∀ n, 16 * n < 2 ^ 64 → 16 * n ≤ (x - a).toNat → storeBlocks m a o n x = m x
  | 0, _, _ => rfl
  | n + 1, hb, hx => by
    rw [storeBlocks, write_other _ _ _ _ _ (by bv_omega), storeBlocks_other m a o x n (by omega) (by omega)]

theorem read_storeBlocks (m : Mem) (a : Addr) (o : Nat → BitVec 128) (n : Nat) (hb : 16 * n < 2 ^ 64)
    (i : Nat) (hi : i < n) : (storeBlocks m a o n).read (a + BitVec.ofNat 64 (16 * i)) 16 = o i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i; rw [storeBlocks, read_block]
    · refine Eq.trans ?_ (ih (by omega) (by omega))
      rw [storeBlocks]
      apply read_congr; intro q hq
      exact write_other _ _ _ _ _ (by bv_omega)

end rind.aarch64.aesGcm

/-- info: 'rind.aarch64.aesGcm.read_storeBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.aesGcm.read_storeBlocks
