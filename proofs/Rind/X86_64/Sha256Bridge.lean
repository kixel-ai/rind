module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.S2nSha256
public import Rind.X86_64.Abi
public import Rind.X86_64.Kraken.Sha2
public import Rind.X86_64.Sha1Block
public import Rind.X86_64.Sha2Bridge
@[expose] public section

/-! The integer SHA-256 block function: its proof over Kraken covers what Rust
passes, and the words it leaves are Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.kraken Rind.X86_64.Ground Rind.X86_64.Sha2 rind.x86_64.asm
namespace rind.x86_64.sha2asm

/-- The kernel checks that the release's code is the text `Sha2.prog` proves. -/
theorem sha256_binds : binds { symbols := ["K256"], stack := true } (prog .scalar256) kraken.Sha256Nohw.code = true := by
  decide +kernel

theorem sha256_allowed : kraken.Sha256Nohw.code.all (allowed ·.directive) = true := by decide +kernel

theorem sha256_static : kraken.Sha256Nohw.K256 = constants .scalar256 := by rw [constants_registered]; decide +kernel

/-- Rust's call meets what the proof assumes. -/
theorem sha256_enter {state : Std.Array U32 8#usize} {blocks : Slice U8} (size : blocks.length < 2 ^ 63)
    (whole : blocks.length % 64 = 0) (some : 64 ≤ blocks.length) {s : S}
    (e : Entered (sha256NohwCall state blocks size).desc s) : Pre .scalar256 s ∧ count s = blocks.length / 64 ∧
      memoryBytes s.vg.mem (s.vg.gpr .rdi) 32 = bytes state ∧
      memoryBytes s.vg.mem (s.vg.gpr .rsi) blocks.length = blocks.val.map (·.bv) :=
  enter (p := .scalar256) (by rw [← sha256_static]; rfl) rfl (by simp [Path.bytes]) whole some size e

/-- The words the code reads of a block are the standard's. -/
theorem message_held (m : Mem) (p : Addr) : blockWords .sha256 m p = spec.words (memoryBytes m p 64) := by
  have len : (memoryBytes m p 64).length / 4 = 16 := by simp [memoryBytes]
  rw [blockWords, spec.words, len]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 16 := List.mem_range.mp hi
  have word := sha1.message_word m p hi
  rw [spec.holSha1.msgSchedule_lt _ hi, getElem!_pos _ i (by simp [spec.words, memoryBytes]; omega)] at word
  exact word.trans (by simp only [spec.words, List.getElem_map, List.getElem_range])

/-- The state's words become FIPS 180-4's compression of every block. -/
theorem sha256_compress_nohw_spec (state : Std.Array U32 8#usize) (blocks : Slice U8) (whole : blocks.length % 64 = 0)
    (some : 64 ≤ blocks.length) (size : blocks.length < 2 ^ 63) :
    low.x86_64.sha256.compress_nohw state blocks ⦃ r => r.val.map (·.bv) =
      (spec.blocks 64 (blocks.val.map (·.bv))).foldl spec.sha256.compress (state.val.map (·.bv)) ⦄ := by
  refine Rind.X86_64.Ground.sound (sysv_x86_64_call.sha256 (.sha256Nohw state blocks size some whole))
    Rind.X86_64.Ground.sha256_block_data_order_nohw rfl rfl sha256_allowed sha256_binds
    (fun s e => (sha256_enter size whole some e).1) fun s t e p => ⟨p.abi.1, fun r out => ?_⟩
  obtain ⟨-, n, st, blk⟩ := sha256_enter size whole some e
  change bytes r = memoryBytes _ _ _ ++ [] at out
  rw [List.append_nil] at out
  have start : snapshot 32 s.vg.mem (s.vg.gpr .rdi) = state.val.map (·.bv) := words_held st
  have final : snapshot 32 t.vg.mem (s.vg.gpr .rdi) = r.val.map (·.bv) := words_held out.symm
  have post := p.state
  change snapshot 32 _ _ = List.foldl _ (snapshot 32 _ _) _ at post
  rw [final, start, n] at post
  have held : (List.range (blocks.length / 64)).map (inputBlocks .scalar256 s) =
      (spec.blocks 64 (blocks.val.map (·.bv))).map spec.words := by
    rw [spec.s2n.blocks_eq, List.length_map, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [inputBlocks, ite_eq_left (n ▸ hi)]
    exact (message_held ..).trans (congrArg spec.words (range_held (o := 64 * i) (k := 64) blk (by omega)))
  exact (post.trans (congrArg _ held)).trans List.foldl_map

/-- info: 'rind.x86_64.sha2asm.sha256_compress_nohw_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.sha256] -/
#guard_msgs in
#print axioms sha256_compress_nohw_spec

end rind.x86_64.sha2asm
