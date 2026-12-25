module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi
public import Rind.X86_64.Kraken.Sha2
public import Rind.X86_64.Sha2Bridge
public import Rind.VgPbkdf2
@[expose] public section

/-! The integer SHA-512 block function: its proof over Kraken covers what Rust
passes, and the words it leaves are Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.kraken Rind.X86_64.Ground Rind.X86_64.Sha2 rind.x86_64.asm
namespace rind.x86_64.sha2asm

/-- The kernel checks that the release's code is the text `Sha2.prog` proves. -/
theorem sha512_binds : binds { symbols := ["K512"], stack := true } (prog .scalar512) kraken.Sha512Nohw.code = true := by
  decide +kernel

theorem sha512_allowed : kraken.Sha512Nohw.code.all (allowed ·.directive) = true := by decide +kernel

theorem sha512_static : kraken.Sha512Nohw.K512 = constants .scalar512 := by rw [constants_registered]; decide +kernel

theorem word_held (m : Mem) (a : Addr) :
    VG.X86_64.bswap64 (m.readW a 64) = (BitVec.fromBEBytes (memoryBytes m a 8)).setWidth 64 := by
  rw [show memoryBytes m a 8 = [m a, m (a+1), m (a+2), m (a+3), m (a+4), m (a+5), m (a+6), m (a+7)] by
    simp [memoryBytes, List.range_succ], spec.vg.be64_eq]
  simp only [Mem.readW, Mem.read, Nat.reduceDiv, BitVec.add_assoc, BitVec.reduceAdd, VG.X86_64.bswap64]
  bv_decide

/-- The words the code reads of a block are the standard's. -/
theorem block_held {m : Mem} {p : Addr} {blocks : List U8} (h : memoryBytes m p blocks.length = blocks.map (·.bv))
    {i : Nat} (hi : i < blocks.length / 128) :
    blockWords .sha512 m (cursor .scalar512 p i) =
      (spec.blockWords ((blocks.drop (128 * i)).take 128)).map (·.bv) := by
  rw [blockWords, spec.blockWords, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have held := range_held (o := 128 * i + 8 * j) (k := 8) h (by omega)
  change VG.X86_64.bswap64 (m.readW (p + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 (8 * j)) 64) = _
  have same : ((blocks.map (·.bv)).drop (128 * i + 8 * j)).take 8 =
      ((((blocks.drop (128 * i)).take 128).drop (8 * j)).take 8).map (·.bv) := by
    rw [List.drop_take, List.take_take, List.drop_drop, List.map_take, List.map_drop,
      Nat.min_eq_left (show 8 ≤ 128 - 8 * j by omega)]
  rw [word_held, BitVec.add_assoc, ← BitVec.ofNat_add, held, same]
  rfl

theorem words64_held {m : Mem} {p : Addr} {n : Nat} {a : Std.Array U64 8#usize} (h : memoryBytes m p n = bytes a) :
    snapshot 64 m p = a.val.map (·.bv) := by
  refine List.ext_getElem (by simp [snapshot]) fun i h1 h2 => ?_
  simp only [snapshot, List.getElem_map, List.getElem_range]
  exact (BitVec.setWidth_eq _).trans (read_words h i (by simpa using h2))

/-- Rust's call meets what the proof assumes. -/
theorem sha512_enter {state : Std.Array U64 8#usize} {blocks : Slice U8} (size : blocks.length < 2 ^ 63)
    (whole : blocks.length % 128 = 0) (some : 128 ≤ blocks.length) {s : S}
    (e : Entered (sha512NohwCall state blocks size).desc s) : Pre .scalar512 s ∧ count s = blocks.length / 128 ∧
      memoryBytes s.vg.mem (s.vg.gpr .rdi) 64 = bytes state ∧
      memoryBytes s.vg.mem (s.vg.gpr .rsi) blocks.length = blocks.val.map (·.bv) :=
  enter (p := .scalar512) (by rw [← sha512_static]; rfl) rfl (by simp [Path.bytes]) whole some size e

theorem compress_nohw_spec (state : Std.Array U64 8#usize) (blocks : Slice U8) (whole : blocks.length % 128 = 0)
    (some : 128 ≤ blocks.length) (size : blocks.length < 2 ^ 63) :
    low.x86_64.sha512.compress_nohw state blocks ⦃ r => r.val.map (·.bv) =
      ((List.range (blocks.length / 128)).map fun i =>
        (spec.blockWords ((blocks.val.drop (128 * i)).take 128)).map (·.bv)).foldl (compress .scalar512)
          (state.val.map (·.bv)) ⦄ := by
  refine Rind.X86_64.Ground.sound (sysv_x86_64_call.sha512 (.sha512Nohw state blocks size some))
    Rind.X86_64.Ground.sha512_block_data_order_nohw rfl rfl sha512_allowed sha512_binds
    (fun s e => (sha512_enter size whole some e).1) fun s t e p => ⟨p.abi.1, fun r out => ?_⟩
  · obtain ⟨-, n, st, blk⟩ := sha512_enter size whole some e
    change bytes r = memoryBytes _ _ _ ++ [] at out
    rw [List.append_nil] at out
    have start : snapshot 64 s.vg.mem (s.vg.gpr .rdi) = state.val.map (·.bv) := words64_held st
    have final : snapshot 64 t.vg.mem (s.vg.gpr .rdi) = r.val.map (·.bv) := words64_held out.symm
    have post := p.state
    change snapshot 64 _ _ = List.foldl _ (snapshot 64 _ _) _ at post
    rw [final, start, n] at post
    refine post.trans (congrArg _ ?_)
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [inputBlocks, ite_eq_left (n ▸ hi)]
    exact block_held blk hi

/-- info: 'rind.x86_64.sha2asm.compress_nohw_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sysv_x86_64_call.sha512] -/
#guard_msgs in
#print axioms compress_nohw_spec

end rind.x86_64.sha2asm
