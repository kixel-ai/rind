module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi.Sha512
public import Rind.X86_64.Kraken.Calls
public import Rind.X86_64.Kraken.Sha2
public import Rind.X86_64.RsazAsm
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

theorem sha512_table {m : Mem} {b : Addr}
    (h : memoryBytes m b 1312 = kraken.Sha512Nohw.K512.flatMap BitVec.toLEBytes) : TableAt .scalar512 m b := by
  have same : kraken.Sha512Nohw.K512 = constants .scalar512 := by rw [constants_registered]; decide +kernel
  have words : ∀ i < 164, m.readW (b + BitVec.ofNat 64 (8 * i)) 64 = (constants .scalar512)[i]! := fun i hi => by
    have size : i < (constants .scalar512).length := by rw [← same]; exact hi
    rw [getElem!_pos _ i size]
    exact (BitVec.setWidth_eq _).trans (read_le (k := 8) (by decide) (same ▸ h) i size)
  intro j hj
  change j < 41 at hj
  have low := words (4 * j) (by omega)
  have high := words (4 * j + 1) (by omega)
  rw [show 8 * (4 * j) = 32 * j by omega] at low
  rw [show 8 * (4 * j + 1) = 32 * j + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at high
  rw [pairAddr, rsaz.readW128_words, pair, ← low, ← high]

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

/-- The memory the code uses below the stack pointer is what Rust gave it. -/
theorem stack_within {s : S} (lo : s.lo.toNat + 271 = (s.vg.gpr .rsp).toNat) (top : (s.vg.gpr .rsp).toNat + 8 ≤ 2 ^ 64) :
    (stack .scalar512 s).Sub ⟨s.vg.gpr .rsp - 271, 271⟩ := by
  have space := space_of .scalar512 s.lo (s.vg.gpr .rsp) (by change _ + 128 + 143 ≤ _; omega) top
  have low := space.low
  have size := space.size
  intro x
  simp only [stack, scratch, fp, Region.Contains]
  bv_omega

/-- Rust's call meets what the proof assumes. -/
theorem sha512_enter {state : Std.Array U64 8#usize} {blocks : Slice U8} (size : blocks.length < 2 ^ 63)
    (whole : blocks.length % 128 = 0) (some : 128 ≤ blocks.length) {s : S}
    (e : Entered (sha512NohwCall state blocks size).desc s) : Pre .scalar512 s ∧ count s = blocks.length / 128 ∧
      memoryBytes s.vg.mem (s.vg.gpr .rdi) 64 = bytes state ∧
      memoryBytes s.vg.mem (s.vg.gpr .rsi) blocks.length = blocks.val.map (·.bv) := by
  obtain ⟨⟨args, apart, shared⟩, lo, rd, wr, ret, fits⟩ := e
  have len : (bytes blocks).length = blocks.length := by simp
  have len' : (kraken.Sha512Nohw.K512.flatMap BitVec.toLEBytes).length = 1312 := by decide +kernel
  have len'' : (bytes state).length = 64 := by simp
  simp only [sha512NohwCall, List.forall_mem_cons, Arg.At, len, len', len''] at args
  obtain ⟨⟨st, -⟩, ⟨blk, -⟩, blocks', ⟨tab, align⟩, -⟩ := args
  simp only [sha512NohwCall, Operands.owned, refs, refMuts, List.filterMap_cons, List.filterMap_nil, len, len', len'',
    List.pairwise_cons, List.forall_mem_cons, List.cons_append, List.nil_append] at rd wr apart shared ret fits
  have n : count s = blocks.length / 128 := by
    change (place s (.reg .rdx)).toNat = _
    rw [blocks', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have input : src .scalar512 s = ⟨place s (.reg .rsi), blocks.length⟩ := by
    change (⟨_, 128 * count s⟩ : Region) = _
    rw [n, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)]; rfl
  have below := stack_within lo fits.1.le
  refine ⟨⟨by omega, ?_, ⟨0, wr⟩, by rw [rd, input]; rfl, lo.le, fits.1.le, ?_, sha512_table tab, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    n, st, blk.trans (flatMap_u8 _)⟩
  · have := fits.2.1
    change (place s (.reg .rsi)).toNat + 128 * count s < _
    omega
  · change (place s (.symbol "K512")).toNat % 16 = 0
    change (place s (.symbol "K512")).toNat % 64 = 0 at align
    omega
  · exact apart.1.1.symm.sub_right below
  · rw [input]; exact shared.1.1.sub_right below
  · exact shared.2.1.1.sub_right below
  · rw [input]; exact shared.1.2.1
  · exact shared.2.1.2.1
  · exact ret.2.1

theorem compress_nohw_spec (state : Std.Array U64 8#usize) (blocks : Slice U8) (whole : blocks.length % 128 = 0)
    (some : 128 ≤ blocks.length) (size : blocks.length < 2 ^ 63) :
    low.x86_64.sha512.compress_nohw state blocks ⦃ r => r.val.map (·.bv) =
      ((List.range (blocks.length / 128)).map fun i =>
        (spec.blockWords ((blocks.val.drop (128 * i)).take 128)).map (·.bv)).foldl (compress .scalar512)
          (state.val.map (·.bv)) ⦄ := by
  refine Rind.X86_64.Ground.sound (sysv_x86_64_call.sha512 (.sha512Nohw state blocks size some))
    Rind.X86_64.Ground.sha512_block_data_order_nohw rfl rfl sha512_allowed sha512_binds
    (fun s e => (sha512_enter size whole some e).1) fun s t e p => ⟨fun r saved => ?_, fun r out => ?_⟩
  · refine p.abi.1 r ?_
    change .reg (reg r) ∉ kraken.volatile at saved
    cases r <;> first | decide | exact absurd (by decide) saved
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
