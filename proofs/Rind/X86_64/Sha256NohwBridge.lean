module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi.Sha256Nohw
public import Rind.X86_64.Kraken.Calls
public import Rind.X86_64.Kraken.Sha2
public import Rind.X86_64.Sha256Bridge
@[expose] public section

/-! The integer SHA-256 block function: its proof over Kraken covers what Rust
passes, and the words it leaves are Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.kraken Rind.X86_64.Ground Rind.X86_64.Sha2 rind.x86_64.asm
namespace rind.x86_64.sha2asm

/-- The kernel checks that the release's code is the text `Sha2.prog` proves. -/
theorem sha256_binds : binds { symbols := ["K256"], stack := true } (prog .scalar256) kraken.Sha256Nohw.code = true := by
  decide +kernel

theorem sha256_allowed : kraken.Sha256Nohw.code.all (allowed ·.directive) = true := by decide +kernel

/-- Rust's call meets what the proof assumes. -/
theorem sha256_enter {state : Std.Array U32 8#usize} {blocks : Slice U8} (size : blocks.length < 2 ^ 63)
    (whole : blocks.length % 64 = 0) (some : 0 < blocks.length) {s : S}
    (e : Entered (sha256NohwCall state blocks size).desc s) : Pre .scalar256 s ∧ count s = blocks.length / 64 ∧
      memoryBytes s.vg.mem (s.vg.gpr .rdi) 32 = bytes state ∧
      memoryBytes s.vg.mem (s.vg.gpr .rsi) blocks.length = blocks.val.map (·.bv) := by
  obtain ⟨⟨args, apart, shared⟩, lo, rd, wr, ret, fits⟩ := e
  have len : (bytes blocks).length = blocks.length := by simp
  have table : kraken.Sha256Nohw.K256.flatMap BitVec.toLEBytes = table256.flatMap BitVec.toLEBytes := by decide +kernel
  have len' : (table256.flatMap BitVec.toLEBytes).length = 608 := by decide +kernel
  have len'' : (bytes state).length = 32 := by simp
  simp only [sha256NohwCall, List.forall_mem_cons, Arg.At, table, len, len', len''] at args
  obtain ⟨⟨st, -⟩, ⟨blk, -⟩, blocks', ⟨tab, align⟩, -⟩ := args
  simp only [sha256NohwCall, Operands.owned, refs, refMuts, List.filterMap_cons, List.filterMap_nil, table, len, len', len'',
    List.pairwise_cons, List.forall_mem_cons, List.cons_append, List.nil_append] at rd wr apart shared ret fits
  have n : count s = blocks.length / 64 := by
    change (place s (.reg .rdx)).toNat = _
    rw [blocks', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have input : src .scalar256 s = ⟨place s (.reg .rsi), blocks.length⟩ := by
    change (⟨_, 64 * count s⟩ : Region) = _
    rw [n, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)]; rfl
  have below := stack256_within (p := .scalar256) (by decide) lo.le fits.1.le
  refine ⟨⟨by omega, ?_, ⟨0, wr⟩, by rw [rd, input]; rfl, lo.le, fits.1.le, ?_, table256_held (by decide) tab, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    n, st, blk.trans (flatMap_u8 _)⟩
  · have := fits.2.1
    change (place s (.reg .rsi)).toNat + 64 * count s < _
    omega
  · change (place s (.symbol "K256")).toNat % 16 = 0
    change (place s (.symbol "K256")).toNat % 64 = 0 at align
    omega
  · exact apart.1.1.symm.sub_right below
  · rw [input]; exact shared.1.1.sub_right below
  · exact shared.2.1.1.sub_right below
  · rw [input]; exact shared.1.2.1
  · exact shared.2.1.2.1
  · exact ret.2.1

theorem compress256_nohw_spec (state : Std.Array U32 8#usize) (blocks : Slice U8) (whole : blocks.length % 64 = 0)
    (some : 0 < blocks.length) (size : blocks.length < 2 ^ 63) :
    low.x86_64.sha256.compress_nohw state blocks ⦃ r => r.val.map (·.bv) =
      (spec.blocks 64 (blocks.val.map (·.bv))).foldl spec.sha256.compress (state.val.map (·.bv)) ⦄ := by
  refine Rind.X86_64.Ground.sound (sysv_x86_64_call.sha256nohw (.sha256Nohw state blocks size some whole))
    Rind.X86_64.Ground.sha256_block_data_order_nohw rfl rfl sha256_allowed sha256_binds
    (fun s e => (sha256_enter size whole some e).1) fun s t e p => ⟨fun r saved => ?_, fun r out => ?_⟩
  · refine p.abi.1 r ?_
    change .reg (reg r) ∉ kraken.volatile at saved
    cases r <;> first | decide | exact absurd (by decide) saved
  · obtain ⟨-, n, st, blk⟩ := sha256_enter size whole some e
    change bytes r = memoryBytes _ _ _ ++ [] at out
    rw [List.append_nil] at out
    rw [← words32_held out.symm, ← words32_held st, ← (fold256 n blk _).1]
    exact p.state

/-- info: 'rind.x86_64.sha2asm.compress256_nohw_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.sha256nohw] -/
#guard_msgs in
#print axioms compress256_nohw_spec

end rind.x86_64.sha2asm
