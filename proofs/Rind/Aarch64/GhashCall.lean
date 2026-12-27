module
public import Rind.Aarch64.AesFfi
public import Rind.Aarch64.AesBlockLayout
public import Rind.Aarch64.GhashNeonSail
@[expose] public section

/-!
# What the call rule gives both GHASHes' proofs

A GHASH routine takes its hash at x0, its table at x1 and its blocks at x2. The
rule's bytes are here the 128-bit values that the proofs read.
-/

open Aeneas Aeneas.Std Result VG VG.AArch64 rind.vale rind.simd rind.abi
open rind.aarch64.asm rind.aarch64.model rind.aarch64.aesFfi rind.aarch64.aesBlock rind.s2n

namespace rind.aarch64.ghashNeon

private theorem byte_bit {w : Nat} (x : BitVec w) (i : Nat) {j : Nat} (hj : j < 8) :
    (x.toLEBytes[i]!).getLsbD j = x.getLsbD (8 * i + j) := by
  have := BitVec.getElem!_toLEBytes x i j hj
  rwa [BitVec.getElem!_eq_testBit_toNat, BitVec.getElem!_eq_testBit_toNat] at this

/-- Pair `i` of a table's bytes. -/
theorem block_pairs (ps : List (Std.Array U64 2#usize)) {i : Nat} (hi : i < ps.length) :
    block (ps.flatMap bytes) i = pair ps[i]! := by
  rw [block, piece (fun p => by simp) ps i hi]
  obtain ⟨a, b, eq⟩ := List.length_eq_two.mp ps[i]!.property
  refine eq_of_byte_eq fun k hk => ?_
  rw [byte_leBytesToQuad32 _ hk, pair, show bytes ps[i]! = ps[i]!.val.flatMap bytes from rfl, eq]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bytes, List.getElem!_cons_zero, List.getElem!_cons_succ]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [byte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append (x := b.bv) (y := a.bv)]
  have len : a.bv.toLEBytes.length = 8 := by simp
  by_cases h : k < 8
  · rw [List.getElem!_append_left _ _ _ (h.trans_eq len.symm), byte_bit _ _ hj]
    simp [hj, show 8 * k + j < 64 by omega]
  · rw [List.getElem!_append_right _ _ _ (len.trans_le (by omega)), len, byte_bit _ _ hj]
    simp [hj, show ¬ 8 * k + j < 64 by omega, show 8 * k + j - 64 = 8 * (k - 8) + j by omega]

theorem block_pair (p : Std.Array U64 2#usize) : block (bytes p) 0 = pair p := by
  simpa using block_pairs [p] (i := 0) (by simp)

theorem read_write_self (m : Mem) (a : Addr) (v : BitVec (8 * 16)) : (m.write a 16 v).read a 16 = v :=
  Mem.read_eq_of_bytes fun i hi => by
    simp only [Mem.write, Mem.sub_ofNat_toNat a (show i < 2^64 by omega), hi, ite_true]

private theorem input_of {rs : List Region} {m : Mem} : ∀ (bs : List Block) (p : Addr),
    (∀ i < bs.length, InRegions rs (p + BitVec.ofNat 64 (16 * i)) 16 ∧
      m.read (p + BitVec.ofNat 64 (16 * i)) 16 = loadBytes bs[i]!.val) → Input rs m p (bs.map fun b => blockBE b.val)
  | [], _, _ => trivial
  | b :: bs, p, h => by
    have first := h 0 (by simp)
    rw [Nat.mul_zero, BitVec.add_zero, List.getElem!_cons_zero] at first
    refine ⟨first.1, congrArg reverseBytesQuad32 first.2, input_of bs _ fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    rwa [show 16 * (i + 1) = 16 + 16 * i by omega, BitVec.ofNat_add, ← BitVec.add_assoc, List.getElem!_cons_succ] at this

variable {d : CallDesc Block} {s : S} {xi : Block} {bs : Slice Block}

/-- The blocks at x2, as the routines read them. -/
theorem input_held (p : Points d .x2 (bytes bs)) (h : Entry d s) :
    Input (s.vg.rd ++ s.vg.wr) s.vg.mem (s.vg.gpr .x2) (bs.val.map fun b => blockBE b.val) := by
  refine input_of _ _ fun i hi => ?_
  have fit : 16 * i + 16 ≤ (bytes bs).length := by simp; omega
  exact ⟨p.readable h fit, by rw [read_block (p.held h).1 fit]; exact block_flat _ hi⟩

/-- A routine that stores the hash of its blocks at x0 returns it. -/
theorem folds {rust : Result Block} {code : Prog I} (sound : abi.Sound (d.sail rust code)) (w : Writes d .x0 1)
    (hash : Points d .x0 (bytes xi)) (H : BitVec 128) (xs : List (BitVec 128))
    (run : ∀ s, Entry d s → ∃ t u, ArmPilot.Routine.SailRun code s t u ∧
      u.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 16
        (reverseBytesQuad32 (nistGhash H (readBE s.vg.mem (s.vg.gpr .x0)) xs)) ∧ Frame s u ctrVectors volatile) :
    rust ⦃ r => blockBE r.val = nistGhash H (blockBE xi.val) xs ⦄ := by
  refine w.reads sound (fun _ _ => reverseBytesQuad32 (nistGhash H (blockBE xi.val) xs)) (fun s h => ?_)
    fun _ _ r _ hr => by rw [blockBE, ← block_one, hr 0 (by decide), reverseBytesQuad32_involutive]
  obtain ⟨t, u, run, mem, frame⟩ := run s h
  have start : readBE s.vg.mem (s.vg.gpr .x0) = blockBE xi.val := by
    have := read_block (i := 0) (hash.held h).1 (by simp)
    rw [Nat.mul_zero, BitVec.add_zero, block_one] at this
    exact congrArg reverseBytesQuad32 this
  rw [start] at mem
  refine ⟨t, u, run, fun i hi => ?_, fun x hx => ?_, frame⟩
  · obtain rfl : i = 0 := by omega
    rw [mem, Nat.mul_zero, BitVec.add_zero, read_write_self]
  · rw [mem, rind.asm.write_other _ _ _ _ _ (by simpa using hx)]

end rind.aarch64.ghashNeon
