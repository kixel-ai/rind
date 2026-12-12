module
public import Rind.Aarch64.AesGcm8x192MainLoop
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm

namespace rind.aarch64.gcm8x192

/-!
# In-place writes in the eight-way AES-192-GCM kernels

Every write is a whole block. The eight simultaneous outputs of a main
loop and the tail's individual stores can thus be read back with the
same lemma, including for unaligned buffers.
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
    (i : Nat) (hi : i < n) : block (storeBlocks m a o n) a i = o i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i; rw [block, storeBlocks, read_block]
    · refine Eq.trans ?_ (ih (by omega) (by omega))
      rw [block, block, storeBlocks]
      apply read_congr; intro q hq
      exact write_other _ _ _ _ _ (by bv_omega)

/-- A suffix of stores can use a rebased output index. -/
theorem storeBlocks_append (m : Mem) (a : Addr) (o : Nat → BitVec 128) (n l : Nat) :
    storeBlocks m a o (n + l) =
      storeBlocks (storeBlocks m a o n) (a + BitVec.ofNat 64 (16 * n)) (fun i => o (n + i)) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    conv => rhs; rw [storeBlocks]
    rw [← Nat.add_assoc, storeBlocks, ih, add_ofNat, Nat.mul_add]

theorem storeBlocks_congr (m : Mem) (a : Addr) {o o' : Nat → BitVec 128} {n : Nat}
    (h : ∀ i < n, o i = o' i) : storeBlocks m a o n = storeBlocks m a o' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [storeBlocks, storeBlocks, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem write8_eq (m : Mem) (a : Addr) (o : Nat → BitVec 128) :
    write8 m a o = storeBlocks m a o 8 := by
  simp only [write8, storeBlocks, Nat.reduceMul, add_zero64]

/-- All the full groups write the same stream as a block-at-a-time GCTR. -/
theorem memAfter_eq (s : S) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128) (j : Nat) :
    memAfter s.vg.mem (s.vg.gpr .x0) (outs s nonce c k) j =
      storeBlocks s.vg.mem (s.vg.gpr .x0)
        (fun i => block s.vg.mem (s.vg.gpr .x0) i ^^^ keystream nonce c k i) (8 * j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [memAfter, ih, Nat.mul_succ, storeBlocks_append, write8_eq, show 16 * (8 * j) = 128 * j by omega]
    apply storeBlocks_congr
    intro i _
    simp only [outs, block, add_128, keystream, Nat.add_assoc]

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.read_storeBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.read_storeBlocks

/-- info: 'rind.aarch64.gcm8x192.memAfter_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.memAfter_eq
