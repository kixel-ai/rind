module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi.Sha1
public import Rind.X86_64.Kraken.Calls
public import Rind.X86_64.Kraken.Sha1
@[expose] public section

/-! The integer SHA-1 block function: its proof over Kraken covers what Rust
passes, and the words it leaves are Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.kraken Rind.X86_64.Ground Rind.X86_64.Sha1 rind.x86_64.asm
namespace rind.x86_64.sha1

/-- The kernel checks that the release's code is the text `Sha1.prog` proves. -/
theorem nohw_binds : binds { stack := true } prog kraken.Sha1Nohw.code = true := by decide +kernel

theorem nohw_allowed : kraken.Sha1Nohw.code.all (allowed ·.directive) = true := by decide +kernel

/-- Rust's call meets what the proof assumes. -/
theorem nohw_enter {h : Std.Array U32 5#usize} {b : Slice U8} (size : b.length < 2 ^ 63) (whole : b.length % 64 = 0)
    (some : 64 ≤ b.length) {s : S} (e : Rind.X86_64.Ground.Entered (sha1NohwCall h b size).desc s) :
    Pre s ∧ memoryBytes s.vg.mem (s.vg.gpr .rdi) 20 = bytes h ∧
      memoryBytes s.vg.mem (s.vg.gpr .rsi) (64 * count s) = b.val.map (·.bv) := by
  obtain ⟨⟨regs, apart, shared⟩, lo, rd, wr, -, -⟩ := e
  simp only [sha1NohwCall, List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨st, -⟩, ⟨blk, -⟩, blocks, -⟩ := regs
  simp only [sha1NohwCall, Operands.owned, refs, refMuts, List.filterMap_cons, List.filterMap_nil,
    bytes_length, size_array, size_u32, List.pairwise_cons, List.forall_mem_cons, List.mem_singleton, forall_eq] at lo rd wr apart shared
  have n : 64 * count s = b.length := by
    change 64 * (place s (.reg .rdx)).toNat = _
    rw [blocks, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have len : (bytes b).length = 64 * count s := by simpa using n.symm
  rw [len] at rd shared blk
  rw [bytes_length] at st
  exact ⟨⟨by omega, lo.le, wr,
    ⟨⟨s.vg.gpr .rsi, 64 * count s⟩, by rw [rd]; exact List.mem_singleton_self _, by simp [Region.Contains]⟩,
    apart.1.symm, shared.1, shared.2⟩, st, blk.trans (flatMap_u8 b.val)⟩

/-- The state's words become FIPS 180-4's compression of every block. -/
theorem compress_nohw_spec (h : Std.Array U32 5#usize) (b : Slice U8) (whole : b.length % 64 = 0)
    (some : 64 ≤ b.length) (size : b.length < 2 ^ 63) :
    low.x86_64.sha1.compress_nohw h b ⦃ h' => h'.val.map (·.bv) =
      (rind.spec.blocks 64 (b.val.map (·.bv))).foldl rind.spec.sha1.compress (h.val.map (·.bv)) ⦄ := by
  refine Rind.X86_64.Ground.sound (sysv_x86_64_call.sha1 (.sha1Nohw h b size some))
    Rind.X86_64.Ground.sha1_block_data_order_nohw rfl rfl nohw_allowed nohw_binds
    (fun s e => (nohw_enter size whole some e).1) fun s t e p => ⟨fun r saved => ?_, fun r out => ?_⟩
  · refine p.saved r ?_
    change .reg (reg r) ∉ kraken.volatile at saved
    cases r <;> first | decide | exact absurd (by decide) saved
  · obtain ⟨-, st, blk⟩ := nohw_enter size whole some e
    change bytes r = memoryBytes _ _ _ ++ [] at out
    rw [List.append_nil] at out
    rw [← words_held out.symm, ← words_held st, ← blk]
    exact p.state

/-- info: 'rind.x86_64.sha1.compress_nohw_spec' depends on axioms: [propext, Classical.choice, Quot.sound, sysv_x86_64_call.sha1] -/
#guard_msgs in
#print axioms compress_nohw_spec

end rind.x86_64.sha1
