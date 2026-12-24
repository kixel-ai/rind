module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Kraken.Calls
public import Rind.X86_64.RsazAsm
public import Rind.X86_64.Sha2Proof
@[expose] public section

/-! What Rust passes aws-lc's integer SHA-2 block functions meets their proof's entry condition. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.kraken Rind.X86_64.Ground Rind.X86_64.Sha2 rind.x86_64.asm
namespace rind.x86_64.sha2asm

theorem table_held {p : Path} {m : Mem} {b : Addr} {n : Nat}
    (h : memoryBytes m b n = (constants p).flatMap BitVec.toLEBytes) : TableAt p m b := by
  have len : (constants p).length = 4 * groups p := by cases p <;> decide +kernel
  have words : ∀ i < (constants p).length, m.readW (b + BitVec.ofNat 64 (8 * i)) 64 = (constants p)[i]! := fun i hi => by
    rw [getElem!_pos _ i hi]
    exact (BitVec.setWidth_eq _).trans (read_le (k := 8) (by decide) h i hi)
  intro j hj
  have low := words (4 * j) (by omega)
  have high := words (4 * j + 1) (by omega)
  rw [show 8 * (4 * j) = 32 * j by omega] at low
  rw [show 8 * (4 * j + 1) = 32 * j + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at high
  rw [pairAddr, rsaz.readW128_words, pair, ← low, ← high]

/-- The memory the code uses below the stack pointer is what Rust gave it. -/
theorem stack_within {p : Path} {s : S} (lo : s.lo.toNat + (16 * p.bytes + 143) = (s.vg.gpr .rsp).toNat)
    (top : (s.vg.gpr .rsp).toNat + 8 ≤ 2 ^ 64) :
    (stack p s).Sub ⟨s.vg.gpr .rsp - BitVec.ofNat 64 (16 * p.bytes + 143), 16 * p.bytes + 143⟩ := by
  have space := space_of p s.lo (s.vg.gpr .rsp) (by omega) top
  have low := space.low
  have size := space.size
  have : p.bytes = 4 ∨ p.bytes = 8 := by cases p <;> decide
  intro x
  simp only [stack, scratch, fp, Region.Contains]
  rcases this with b | b <;> simp only [b] at * <;> bv_omega

/-- Rust's call meets what the proof assumes. -/
theorem enter {α : Type} [abi.Layout α] {d : CallDesc α} {p : Path} {state : List (BitVec 8)} {blocks : Slice U8}
    (args : d.args = [(.reg .rdi, .refMut state), (.reg .rsi, .ref (bytes blocks)),
      (.reg .rdx, .imm (BitVec.ofNat 64 (blocks.length / (16 * p.bytes)))),
      (.symbol p.name, .ref ((constants p).flatMap BitVec.toLEBytes) 64)])
    (room : d.stack = 16 * p.bytes + 143) (width : state.length = 8 * p.bytes)
    (whole : blocks.length % (16 * p.bytes) = 0) (some : 16 * p.bytes ≤ blocks.length) (size : blocks.length < 2 ^ 63)
    {s : S} (e : Entered d s) : Pre p s ∧ count s = blocks.length / (16 * p.bytes) ∧
      memoryBytes s.vg.mem (s.vg.gpr .rdi) (8 * p.bytes) = state ∧
      memoryBytes s.vg.mem (s.vg.gpr .rsi) blocks.length = blocks.val.map (·.bv) := by
  obtain ⟨⟨regs, apart, shared⟩, lo, rd, wr, ret, fits⟩ := e
  have len : (bytes blocks).length = blocks.length := by simp
  have len' : ((constants p).flatMap BitVec.toLEBytes).length = 32 * groups p := by cases p <;> decide +kernel
  simp only [CallDesc.model, args, room, List.forall_mem_cons, Arg.At, len, len', width] at regs
  obtain ⟨⟨st, -⟩, ⟨blk, -⟩, blocks', ⟨tab, align⟩, -⟩ := regs
  simp only [CallDesc.model, args, room, Operands.owned, refs, refMuts, List.filterMap_cons, List.filterMap_nil, len, len',
    width, List.pairwise_cons, List.forall_mem_cons, List.cons_append, List.nil_append] at lo rd wr apart shared ret fits
  have pos : 0 < 16 * p.bytes := by cases p <;> decide
  have n : count s = blocks.length / (16 * p.bytes) := by
    change (place s (.reg .rdx)).toNat = _
    rw [blocks', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega))]
  have all : 16 * p.bytes * count s = blocks.length := by rw [n, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)]
  have input : src p s = ⟨place s (.reg .rsi), blocks.length⟩ := congrArg (Region.mk _) all
  have output : dst p s = ⟨place s (.reg .rdi), 8 * p.bytes⟩ :=
    congrArg (Region.mk _) (by rw [Nat.mul_div_cancel_left _ (by decide)])
  have below := stack_within lo fits.1.le
  refine ⟨⟨by rw [n]; exact (Nat.div_pos some pos).ne', by rw [all]; exact fits.2.1, ⟨0, by rw [wr, output]⟩,
    by rw [rd, input]; rfl, by omega, fits.1.le, ?_, table_held tab, ?_, ?_, ?_, ?_, ?_, ?_⟩, n, st,
    blk.trans (flatMap_u8 _)⟩
  · change (place s (.symbol p.name)).toNat % 16 = 0
    change (place s (.symbol p.name)).toNat % 64 = 0 at align
    omega
  · rw [output]; exact apart.1.1.symm.sub_right below
  · rw [input]; exact shared.1.1.sub_right below
  · exact shared.2.1.1.sub_right below
  · rw [input, output]; exact shared.1.2.1
  · rw [output]; exact shared.2.1.2.1
  · rw [output]; exact ret.2.1

end rind.x86_64.sha2asm
