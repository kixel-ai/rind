module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi.Sha256
public import Rind.X86_64.Sha2Proof
public import Rind.X86_64.SysVProof
public import Rind.X86_64.RsazAsm
import Rind.X86_64.Sha2Abi
public import Rind.S2nSha256
public import Rind.VgPbkdf2
@[expose] public section

/-! The generic call rule gives aws-lc's SSSE3 and AVX SHA-256 routines their
proof's entry state, and turns the words they leave into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.sysv Rind.X86_64.Sha2 rind.x86_64.asm
namespace rind.x86_64.sha2asm

/-- The table's bytes are the constants the proof reads. -/
theorem table256_held {p : Path} (small : p ≠ .scalar512) {m : Mem} {b : Addr}
    (h : memoryBytes m b 608 = table256.flatMap BitVec.toLEBytes) : TableAt p m b := by
  have same : constants p = table256 := by rw [constants_registered, ite_eq_right small]
  have words : ∀ i < 76, m.readW (b + BitVec.ofNat 64 (8 * i)) 64 = table256[i]! := fun i hi => by
    have size : i < table256.length := hi
    rw [getElem!_pos _ i size]
    exact (BitVec.setWidth_eq _).trans (read_le (k := 8) (by decide) h i size)
  intro j hj
  rw [groups, ite_eq_right small] at hj
  have low := words (4 * j) (by omega)
  have high := words (4 * j + 1) (by omega)
  rw [show 8 * (4 * j) = 32 * j by omega] at low
  rw [show 8 * (4 * j + 1) = 32 * j + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at high
  rw [pairAddr, rsaz.readW128_words, pair, same, ← low, ← high]

/-- The words the code reads of a block are the standard's. -/
theorem words256_held {m : Mem} {p : Addr} {blocks : List U8}
    (h : memoryBytes m p blocks.length = blocks.map (·.bv)) {i : Nat} (hi : i < blocks.length / 64) :
    blockWords .sha256 m (cursor .ssse3 p i) = spec.words ((blocks.map (·.bv)).drop (64 * i) |>.take 64) := by
  have held : memoryBytes m (cursor .ssse3 p i) 64 = ((blocks.map (·.bv)).drop (64 * i)).take 64 :=
    range_held (o := 64 * i) h (by omega)
  rw [← held, blockWords, spec.words, show (memoryBytes m (cursor .ssse3 p i) 64).length = 64 by simp [memoryBytes]]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  generalize cursor .ssse3 p i = a
  have byte (k : Nat) (hk : k < 64) : (memoryBytes m a 64)[k]! = m (a + BitVec.ofNat 64 k) := by
    rw [getElem!_pos _ k (by simpa [memoryBytes] using hk)]; simp [memoryBytes]
  rw [byte _ (by omega), byte _ (by omega), byte _ (by omega), byte _ (by omega), spec.vg.be32_eq]
  change VG.X86_64.bswap32 (m.readW (a + BitVec.ofNat 64 (4 * j)) 32) = _
  simp only [Mem.readW, Mem.read, Nat.reduceDiv, BitVec.ofNat_add, ← BitVec.add_assoc, VG.X86_64.bswap32]
  generalize a + BitVec.ofNat 64 (4 * j) = b
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  bv_decide

theorem words32_held {m : Mem} {p : Addr} {n : Nat} {a : Std.Array U32 8#usize} (h : memoryBytes m p n = bytes a) :
    snapshot 32 m p = a.val.map (·.bv) := words_held h

/-- The memory the code uses below the stack pointer is what Rust gave it. -/
theorem stack256_within {p : Path} (small : p ≠ .scalar512) {s : S} (lo : s.lo.toNat + 207 ≤ (s.vg.gpr .rsp).toNat)
    (top : (s.vg.gpr .rsp).toNat + 8 ≤ 2 ^ 64) : (stack p s).Sub ⟨s.vg.gpr .rsp - 207, 207⟩ := by
  have bytes : p.bytes = 4 := by cases p <;> first | rfl | exact absurd rfl small
  obtain ⟨low, size, -, -⟩ := space_of p (s.vg.gpr .rsp - 207) (s.vg.gpr .rsp) (by bv_omega) top
  rw [bytes] at size
  intro x
  simp only [stack, scratch, fp, Region.Contains]
  bv_omega

/-- Compressing the blocks the code reads is FIPS 180-4's compression of Rust's, on each path. -/
theorem fold256 {s : S} {blocks : List U8} (n : count s = blocks.length / 64)
    (h : memoryBytes s.vg.mem (s.vg.gpr .rsi) blocks.length = blocks.map (·.bv)) (H : List (BitVec 32)) :
    let want := (spec.blocks 64 (blocks.map (·.bv))).foldl spec.sha256.compress H
    ((List.range (count s)).map (inputBlocks .scalar256 s)).foldl (compress .scalar256) H = want ∧
    ((List.range (count s)).map (inputBlocks .ssse3 s)).foldl (compress .ssse3) H = want ∧
    ((List.range (count s)).map (inputBlocks .avx s)).foldl (compress .avx) H = want := by
  have same : ((List.range (count s)).map (inputBlocks .ssse3 s)).foldl (compress .ssse3) H =
      (spec.blocks 64 (blocks.map (·.bv))).foldl spec.sha256.compress H := by
    rw [spec.s2n.blocks_eq, List.length_map, ← n]
    have eq : (List.range (count s)).map (inputBlocks .ssse3 s) =
        (List.range (count s)).map fun i => spec.words (((blocks.map (·.bv)).drop (64 * i)).take 64) := by
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.mp hi
      rw [inputBlocks, ite_eq_left hi]
      exact words256_held h (n ▸ hi)
    erw [eq, List.foldl_map, List.foldl_map]
    rfl
  exact ⟨same, same, same⟩

/-- What both descriptions say. -/
structure Describes256 (d : CallDesc (Std.Array U32 8#usize)) (state : Std.Array U32 8#usize) (blocks : Slice U8) : Prop where
  args : d.args = [(.rdi, .refMut (bytes state)), (.rsi, .ref (bytes blocks)), (.rdx, .imm (BitVec.ofNat 64 (blocks.length / 64)))]
  statics : d.statics = [("K256", .ref (table256.flatMap BitVec.toLEBytes) 64)]
  pushed : d.pushed = []
  stack : d.stack = 207
  ret : d.ret = true
  limit : d.limit = some (2 ^ 64)
  clobbers : d.clobbers = volatile

variable {d : CallDesc (Std.Array U32 8#usize)} {state : Std.Array U32 8#usize} {blocks : Slice U8} {s : S}

/-- Rust's call meets what the proof assumes. -/
theorem enter256 {p : Path} (small : p ≠ .scalar512) (e : sysv.Entry d s) (h : Describes256 d state blocks)
    (size : blocks.length < 2 ^ 63) (whole : blocks.length % 64 = 0) (some : 0 < blocks.length) :
    Pre p s ∧ count s = blocks.length / 64 ∧ memoryBytes s.vg.mem (s.vg.gpr .rdi) 32 = bytes state ∧
      memoryBytes s.vg.mem (s.vg.gpr .rsi) blocks.length = blocks.val.map (·.bv) := by
  have clear := e.clear h.ret h.limit (by rw [h.stack]; decide)
  obtain ⟨⟨args, apart, shared⟩, lo, rd, wr, -, consts, clear', ret, -, -⟩ := e
  have symbol : p.name = "K256" := by cases p <;> first | rfl | exact absurd rfl small
  have width : p.bytes = 4 := by cases p <;> first | rfl | exact absurd rfl small
  have len : (bytes blocks).length = blocks.length := by simp
  have len' : (table256.flatMap BitVec.toLEBytes).length = 608 := by decide +kernel
  have len'' : (bytes state).length = 32 := by simp
  have cs : d.constants s = [(s.vg.syms "K256", .ref (table256.flatMap BitVec.toLEBytes) 64)] := by
    rw [CallDesc.constants, h.pushed, h.statics]; rfl
  rw [h.args] at args
  rw [cs] at consts clear' rd
  simp only [List.forall_mem_cons, Arg.At, len, len', len''] at args consts
  obtain ⟨⟨st, -⟩, ⟨blk, -⟩, blocks', -⟩ := args
  obtain ⟨⟨held, align⟩, -⟩ := consts
  simp only [Operands.owned, h.args, h.ret, h.stack, refs, refMuts, List.filterMap_cons, List.filterMap_nil, len, len', len'',
    List.pairwise_cons, List.forall_mem_cons, List.cons_append, List.nil_append, ↓reduceIte, id] at rd wr apart shared clear' ret lo
  rw [rd] at ret
  have n : count s = blocks.length / 64 := by
    rw [count, blocks', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have input : src p s = ⟨s.vg.gpr .rsi, blocks.length⟩ := by
    rw [src, buffer, n, width, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)]
  have output : dst p s = ⟨s.vg.gpr .rdi, 32⟩ := by rw [dst, stateRegion, width]
  have table : tab p s = ⟨s.vg.syms "K256", 608⟩ := by rw [tab, tableRegion, groups, ite_eq_right small, symbol]
  have top := clear.1
  have below := stack256_within small lo (by omega)
  rw [← input, ← output] at shared
  rw [← output] at apart
  rw [← table, ← output] at clear'
  refine ⟨⟨by omega, ?_, ⟨8, by rw [wr, output]⟩, by rw [rd, input, table], by rw [width]; omega, by omega, ?_,
    symbol ▸ table256_held small held, apart.1.1.symm.sub_right below, shared.1.1.sub_right below,
    clear'.1.1.sub_right below, shared.1.2.1, clear'.1.2.1, ?_⟩, n, st, blk.trans (flatMap_u8 _)⟩
  · have := (clear.2 ⟨s.vg.gpr .rsi, blocks.length⟩ (by rw [rd]; simp) some).1
    rw [width, n, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)]
    exact this
  · rw [symbol]
    change _ % 64 = 0 at align
    omega
  · rw [output]
    exact (ret trivial _ (by simp)).symm

/-- What the proof concludes is what Rust relies on. -/
theorem frame256 {p : Path} (small : p ≠ .scalar512) (h : Describes256 d state blocks) {u : S} {t : List Leak}
    (enter : Pre p s) (low : d.low = true) (high : d.high = true) (masks : d.masks = true)
    (lo : s.lo.toNat + 207 ≤ (s.vg.gpr .rsp).toNat) (run : Exec I (prog p) s t u) (post : Post p s u) : sysv.Frame d s u := by
  have width : p.bytes = 4 := by cases p <;> first | rfl | exact absurd rfl small
  refine ⟨fun r hr => ?_, by simp [low], by simp [high], by simp [masks], control_unchanged run, fun x hx => post.mem x ?_ ?_⟩
  · rw [h.clobbers] at hr
    exact post.abi.1 r (by cases r <;> first | decide | exact absurd (by decide) hr)
  · exact hx (dst p s) (by simp [Operands.owned, h.args, refMuts, dst, stateRegion, width])
  · exact fun hit => hx ⟨s.vg.gpr .rsp - 207, 207⟩ (by rw [Operands.owned, h.stack]; exact List.mem_cons_self)
      (stack256_within small lo enter.top x hit)

theorem compress_avx_spec (state : Std.Array U32 8#usize) (blocks : Slice U8) (token : low.x86_64.cpu.HaveAvx)
    (whole : blocks.length % 64 = 0) (some : 0 < blocks.length) (size : blocks.length < 2 ^ 63) :
    low.x86_64.sha256.compress_avx state blocks token ⦃ r => r.val.map (·.bv) =
      (spec.blocks 64 (blocks.val.map (·.bv))).foldl spec.sha256.compress (state.val.map (·.bv)) ⦄ := by
  refine sysv_x86_64_call.sha256 (.sha256Avx state blocks token size some whole) _ fun s e => ?_
  obtain ⟨pre, n, st, blk⟩ := enter256 (p := .avx) (by decide) e ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ size whole some
  obtain ⟨t, u, run, post⟩ := sha256_block_data_order_avx_correct.1 s pre
  refine ⟨t, u, run, frame256 (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ pre rfl rfl rfl e.stack run post, fun r out => ?_⟩
  change bytes r = memoryBytes _ _ _ ++ [] at out
  rw [List.append_nil] at out
  rw [← words32_held out.symm, ← words32_held st, ← (fold256 n blk _).2.2]
  exact post.state

theorem compress_ssse3_spec (state : Std.Array U32 8#usize) (blocks : Slice U8) (token : low.x86_64.cpu.HaveSsse3)
    (whole : blocks.length % 64 = 0) (some : 0 < blocks.length) (size : blocks.length < 2 ^ 63) :
    low.x86_64.sha256.compress_ssse3 state blocks token ⦃ r => r.val.map (·.bv) =
      (spec.blocks 64 (blocks.val.map (·.bv))).foldl spec.sha256.compress (state.val.map (·.bv)) ⦄ := by
  refine sysv_x86_64_call.sha256 (.sha256Ssse3 state blocks token size some whole) _ fun s e => ?_
  obtain ⟨pre, n, st, blk⟩ := enter256 (p := .ssse3) (by decide) e ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ size whole some
  obtain ⟨t, u, run, post⟩ := sha256_block_data_order_ssse3_correct.1 s pre
  refine ⟨t, u, run, frame256 (by decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ pre rfl rfl rfl e.stack run post, fun r out => ?_⟩
  change bytes r = memoryBytes _ _ _ ++ [] at out
  rw [List.append_nil] at out
  rw [← words32_held out.symm, ← words32_held st, ← (fold256 n blk _).2.1]
  exact post.state

end rind.x86_64.sha2asm
