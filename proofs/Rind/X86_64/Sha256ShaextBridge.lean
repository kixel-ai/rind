module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi
public import Rind.X86_64.Sha256ShaextAsm
public import Rind.X86_64.SysVProof
import Rind.X86_64.HolBindings
@[expose] public section

/-! The generic call rule gives the SHA extensions' compression its entry state
and turns the vectors it leaves into Rust's words. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.spec rind.abi rind.x86_64.sysv

/-- A big-endian word is its bytes, most significant first. -/
theorem rind.x86_64.shaext.be32_eq (a b c d : BitVec 8) : be32 a b c d = a ++ b ++ c ++ d := by
  ext i hi
  rw [be32, rind.exec.packBE_eq, BitVec.fromBEBytes, BitVec.getElem_cast, BitVec.fromLEBytes_getElem]
  interval_cases i <;> simp only [Byte.testBit, BitVec.testBit_toNat, Nat.reduceDiv, Nat.reduceMod,
    List.getElem_cons_zero, List.getElem_cons_succ, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] <;> bv_decide

namespace rind.x86_64.sha256shaext

/-- The 17 vectors of `K`: the round constants, then the byte-swap mask. -/
def vectors : List (BitVec (8 * 16)) :=
  (List.range 16).map (quad fun t => s2n.constants[t]!) ++ [Rind.X86_64.Sha256Shaext.swapMask]

theorem static_vectors : registered_static% "rind::low::x86_64::sha256::K" = le vectors := by decide +kernel

variable {m : Mem} {p : Addr} {n : Nat}

/-- A dword of a vector in memory is the 32-bit word there. -/
theorem dword_read (m : Mem) (p : Addr) {j : Nat} (hj : j < 4) :
    dword (m.readW p 128) j = m.read (p + BitVec.ofNat 64 (4 * j)) 4 := by
  refine (Mem.read_eq_of_bytes (n := 4) (v := dword (m.readW p 128) j) fun i hi => ?_).symm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Mem.extractLsb'_read m p (n := 16) (by omega)]
  apply BitVec.eq_of_getElem_eq
  intro k hk
  simp only [dword, Mem.readW, BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  simp only [show 8 * i + k < 32 by omega, show 32 * j + (8 * i + k) < 128 by omega, decide_true, Bool.true_and]
  congr 1
  omega

/-- The state's two vectors are Rust's eight words. -/
theorem state_held {a : Std.Array U32 8#usize} (h : memoryBytes m p n = bytes a) :
    stateWords (m.readW (p + 0#64) 128) (m.readW (p + 16#64) 128) = a.val.map (·.bv) := by
  have word := read_le (k := 4) (by decide) (h.trans (flatMap_le UScalar.bv a.val))
  refine List.ext_getElem (by simp [stateWords]) fun i h1 h2 => ?_
  rw [← word i h2]
  have hi : i < 8 := h1
  interval_cases i <;> simp [stateWords, dword_read, BitVec.add_assoc]

/-- Four bytes swapped are the big-endian word they spell. -/
theorem swap_read (m : Mem) (p : Addr) : swapWord (m.read p 4) =
    be32 (m p) (m (p + BitVec.ofNat 64 1)) (m (p + BitVec.ofNat 64 2)) (m (p + BitVec.ofNat 64 3)) := by
  have byte (i : Nat) (hi : i < 4) := Mem.extractLsb'_read m p (n := 4) (j := i) hi
  have b0 := byte 0 (by decide)
  rw [BitVec.add_zero] at b0
  rw [swapWord, shaext.be32_eq, ← b0, ← byte 1 (by decide), ← byte 2 (by decide), ← byte 3 (by decide)]

/-- The four vectors of a block are the big-endian words of its bytes. -/
theorem block_held {b : List (BitVec 8)} (h : memoryBytes m p n = b) {i : Nat} (hi : 64 * i + 64 ≤ n) :
    message (fun j => m.readW (p + BitVec.ofNat 64 (64 * i + 16 * j)) 128) =
      rind.spec.words ((b.drop (64 * i)).take 64) := by
  subst h
  refine List.ext_getElem (by simp [message, rind.spec.words, memoryBytes]; omega) fun k h1 h2 => ?_
  have hk : k < 16 := by simpa [message] using h1
  have byte (o : Nat) (ho : o < 64) : (((memoryBytes m p n).drop (64 * i)).take 64)[o]! =
      m (p + BitVec.ofNat 64 (64 * i + o)) := by
    rw [getElem!_pos _ _ (by simp [memoryBytes]; omega)]
    simp [memoryBytes]
  simp only [message, List.getElem_ofFn, rind.spec.words, List.getElem_map, List.getElem_range,
    byte _ (show 4 * k < 64 by omega), byte _ (show 4 * k + 1 < 64 by omega),
    byte _ (show 4 * k + 2 < 64 by omega), byte _ (show 4 * k + 3 < 64 by omega)]
  rw [dword_read _ _ (Nat.mod_lt _ (by decide)), swap_read]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add,
    show 64 * i + 16 * (k / 4) + 4 * (k % 4) = 64 * i + 4 * k by omega, Nat.add_assoc]

/-- `K`'s vectors, each aligned and readable. -/
theorem vector_held {s : S} (h : memoryBytes s.vg.mem (s.vg.gpr .rcx) n = le vectors)
    (align : (s.vg.gpr .rcx).toNat % 16 = 0) (rd : ⟨s.vg.gpr .rcx, 272⟩ ∈ s.vg.rd) {i : Nat} (hi : i < 17) :
    (s.vg.gpr .rcx + BitVec.ofNat 64 (16 * i)).toNat % 16 = 0 ∧
      s.vg.load128 (s.vg.gpr .rcx + BitVec.ofNat 64 (16 * i)) = some vectors[i]! := by
  have len : vectors.length = 17 := by simp [vectors]
  refine ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega, ?_⟩
  have within : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rcx + BitVec.ofNat 64 (16 * i)) 16 :=
    ⟨_, List.mem_append_left _ rd, by
      simp only [Region.Contains]; rw [Mem.sub_ofNat_toNat _ (by omega)]; omega⟩
  rw [State.load128, ite_eq_left within, getElem!_pos _ _ (by omega)]
  exact congrArg some ((BitVec.setWidth_eq _).trans (read_le (k := 16) (by decide) h i (by omega)))

/-- For whole blocks, including none, the state becomes s2n-bignum's
`sha256_hash_blocks` of their big-endian words. -/
theorem compress_spec (state : Std.Array U32 8#usize) (blocks : Slice U8) (token : low.x86_64.cpu.HaveSha256)
    (whole : blocks.length % 64 = 0) (size : blocks.length < 2 ^ 63) :
    low.x86_64.sha256.sha256_compress_blocks_shaext state blocks token ⦃ r => r.val.map (·.bv) =
      s2n.hashBlocks (fun i => rind.spec.words (((blocks.val.map (·.bv)).drop (64 * i)).take 64))
        (state.val.map (·.bv)) (blocks.length / 64) ⦄ := by
  refine sysv_x86_64_call.sha256shaext (.shaextCompress state blocks token (by omega) whole) _
    fun s ⟨⟨regs, apart, shared⟩, _, rd, wr⟩ => ?_
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨st, -⟩, ⟨blk, -⟩, blocksReg, ⟨tab, align⟩, -⟩ := regs
  simp only [refs, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u32,
    Rind.AssemblyAxiom.staticBytes_length] at rd wr
  have flat : bytes blocks = blocks.val.map (·.bv) :=
    (List.flatMap_congr fun x _ => by simp [bytes, BitVec.toLEBytes]).trans (List.map_eq_flatMap ..).symm
  have len : (bytes blocks).length = blocks.length := by simp [flat, Slice.length]
  have n : count s = blocks.length / 64 := by
    rw [count, blocksReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have vector := @vector_held _ s (tab.trans static_vectors) align (by rw [rd]; simp)
  have hash : inputHash s = state.val.map (·.bv) := state_held st
  have pre : Pre s := by
    refine ⟨⟨_, by rw [wr]; exact .head _, ?_⟩, ⟨_, by rw [wr]; exact .head _, ?_⟩, fun i hi j hj =>
      ⟨⟨s.vg.gpr .rsi, (bytes blocks).length⟩, List.mem_append_left _ (by rw [rd]; exact .head _), ?_⟩,
      fun d lo hi al => ?_, (vector (i := 16) (by decide)).1, (vector (i := 16) (by decide)).2⟩
    · simp [Region.Contains]
    · simp [Region.Contains]
    · rw [n] at hi
      simp only [Region.Contains, blockAddr, len]
      rw [Mem.sub_ofNat_toNat _ (by omega)]
      omega
    · obtain ⟨i, rfl⟩ : ∃ i : Nat, d = (16 * i : Nat) := ⟨(d / 16).toNat, by omega⟩
      have hi : i < 16 := by omega
      have v : vectors[i]! = quad (fun t => s2n.constants[t]!) i := by
        rw [getElem!_pos _ _ (by simp [vectors]; omega)]
        simp [vectors, List.getElem_append_left, hi]
      have := vector (i := i) (by omega)
      rw [v] at this
      simpa only [BitVec.ofInt_natCast, Int.toNat_natCast, Nat.mul_div_cancel_left i (show 0 < 16 by decide)] using this
  obtain ⟨t, u, run, p⟩ := sha256_compress_blocks_shaext_correct.1 s pre
  have rest := p.keep
  simp only [kept, Prod.mk.injEq] at rest
  refine ⟨t, u, run, ⟨fun r hr => p.gpr r ?_ ?_, nofun, fun _ => Prod.ext rest.2.2.2.2.1 rest.2.2.2.2.2.1,
    fun _ => rest.2.1, rest.2.2.2.2.2.2.1, fun a ha => p.mem a ?_⟩, fun r out => ?_⟩
  · rintro rfl; exact hr (.tail _ (.head _))
  · rintro rfl; exact hr (.head _)
  · have := ha ⟨s.vg.gpr .rdi, (bytes state).length⟩ (.tail _ (.head _))
    rwa [bytes_length] at this
  change bytes r = memoryBytes _ _ _ ++ [] at out
  rw [List.append_nil] at out
  have result := p.result
  rw [shaStateWords _ (s2n.length_hashBlocks _ _ (by simp [hash]) _), hash, n] at result
  rw [← state_held out.symm, ← p.gpr .rdi (by decide) (by decide)]
  refine result.trans (s2n.hashBlocks_congr _ fun i hi => ?_)
  exact block_held (blk.trans flat) (by rw [len]; omega)

end rind.x86_64.sha256shaext
