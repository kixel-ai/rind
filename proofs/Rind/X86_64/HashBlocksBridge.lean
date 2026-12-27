module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Loop
public import Rind.X86_64.Abi.GhashClmul
public import Rind.X86_64.GhashClmul
public import Rind.X86_64.HashBlocks
public import Rind.X86_64.KeyPowers
public import Rind.X86_64.SysVProof
@[expose] public section

/-!
# `ghash::hash_blocks` and `ghash::key_powers` as Rust calls them

The generic call rule gives each block's proof its entry state and turns the
final memory into what Rust reads: `Clmul::ghash` continues GHASH over any
blocks, and `ClmulTable::new` holds the key's powers.
-/

open Aeneas Aeneas.Std Result VG rind.vale rind.simd rind.abi rind.x86_64.sysv
open rind.x86_64.hashBlocks (Pre Powers row blocks hash_blocks_correct)

namespace rind.x86_64

local notation "P" => Polynomial (ZMod 2)

/-! ## Blocks in memory -/

theorem bytes_block (b : Std.Array U8 16#usize) : bytes b = (decodeKeyBlock b).toLEBytes := by
  have byte (x : U8) : bytes x = [x.bv] := by
    refine List.ext_getElem (BitVec.toLEBytes_length _) fun i h1 h2 => ?_
    obtain rfl : i = 0 := by simpa using h2
    refine BitVec.eq_of_getElem_eq fun j hj => ?_
    exact (BitVec.getElem_toLEBytes_eq_getElem x.bv 0 j h1 hj (by simpa using hj)).trans (by simp)
  have e : b.val.map U8.bv = leQuad32ToBytes (decodeKeyBlock b) :=
    (leQuad32ToBytes_leBytesToQuad32' (b.val.map U8.bv) (by simp)).symm
  rw [toLEBytes_eq, ← e, List.map_eq_flatMap]
  exact List.flatMap_congr fun x _ => byte x

/-- Memory that holds blocks' bytes holds each block. -/
theorem row_of {m : Mem} {a : Addr} {n : Nat} {xs : List (Std.Array U8 16#usize)}
    (h : memoryBytes m a n = xs.flatMap bytes) {i : Nat} (hi : i < xs.length) :
    row m a i = decodeKeyBlock xs[i] := by
  rw [List.flatMap_congr fun b _ => bytes_block b, flatMap_le decodeKeyBlock xs] at h
  have := read_le (k := 16) (by decide) h i (by simpa using hi)
  rwa [List.getElem_map] at this

/-! ## The block and `Clmul::ghash` -/

/-- One call, for a table that holds at least the powers its blocks take. -/
theorem hash_blocks_powers {H : P} (hH : Small H) (xi : Std.Array U8 16#usize) (t : low.x86_64.ghash.Clmul)
    (bs : Slice (Std.Array U8 16#usize)) (pos : 0 < bs.length) (small : 16 * bs.length < 2 ^ 63)
    (ht : ∀ i < min 8 bs.length,
      toPoly (decodeKeyBlock t.val[7 - i]!) = shiftKey1 128 gf128ModulusLowTerms (gPower H (i + 1))) :
    low.x86_64.ghash.hash_blocks xi t bs ⦃ r => toPoly (blockBE r.val) =
      ghashPoly H (toPoly (blockBE xi.val)) (bs.val.map fun b => toPoly (blockBE b.val)) ⦄ := by
  refine sysv_x86_64_call.ghashclmul (.hashBlocks xi t bs small pos) _ fun s e => ?_
  obtain ⟨rd, wr⟩ := Entry.plain e ⟨rfl, rfl, rfl⟩
  have regs := e.args
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨state, -⟩, ⟨table, -⟩, ⟨data, -⟩, len, -⟩ := regs
  have pre : Pre bs.length s := by
    refine ⟨?_, ?_, len, pos, by omega⟩
    · rw [rd]
      simp only [refs, List.filterMap_cons, List.filterMap_nil, slice_length, bytes_length, size_array, size_u8]
      rfl
    · rw [wr]
      simp only [refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8]
      rfl
  obtain ⟨tr, u, run, post⟩ := (hash_blocks_correct pos (by omega)).1 s pre
  have start : s.vg.mem.readW (s.vg.gpr .rdi) 128 = decodeKeyBlock xi := by
    have := row_of (xs := [xi]) (by simpa using state) (i := 0) (by simp)
    simpa [row] using this
  have power (i : Nat) (hi : i < 8) : row s.vg.mem (s.vg.gpr .rsi) i = decodeKeyBlock t.val[i]! := by
    rw [getElem!_pos t.val i (by simpa using hi)]
    exact row_of table (by simpa using hi)
  have input : blocks s.vg.mem (s.vg.gpr .rdx) bs.length = bs.val.map fun b => blockBE b.val := by
    refine List.ext_getElem (by simp [blocks]) fun i h1 h2 => ?_
    simp only [blocks, List.getElem_map, List.getElem_range]
    rw [row_of data (by simpa using h2)]
    rfl
  have hash := post.hash H hH fun i hi => by rw [power _ (by omega)]; exact ht i hi
  rw [start, input, List.map_map] at hash
  refine ⟨tr, u, run, ⟨fun r hr => post.gpr r fun m => hr (by simp at m ⊢; tauto), nofun,
      fun _ => ?_, fun _ => ?_, ?_, ?_⟩, fun r hr => ?_⟩
  · exact congrArg (fun r => (r.1, r.2.1)) post.rest
  · exact congrArg (·.2.2.2) post.rest
  · exact congrArg (·.2.2.1) post.rest
  · intro a ha
    exact post.mem a fun w hw => ha w (by
      simp only [List.mem_singleton] at hw
      subst hw
      simp [Operands.owned, refMuts])
  · change bytes r = memoryBytes _ _ _ ++ [] at hr
    rw [List.append_nil] at hr
    have out : u.vg.mem.readW (s.vg.gpr .rdi) 128 = decodeKeyBlock r := by
      have := row_of (xs := [r]) (by simpa using hr.symm) (i := 0) (by simp)
      simpa [row] using this
    rw [out] at hash
    exact hash

/-- `Clmul::ghash` continues the hash over any blocks a Rust object holds. -/
theorem clmul_ghash_spec {H : P} (hH : Small H) {t : low.x86_64.ghash.Clmul} (ht : TableFor H t)
    (xi : Std.Array U8 16#usize) (bs : Slice (Std.Array U8 16#usize)) (small : 16 * bs.length < 2 ^ 63) :
    low.x86_64.ghash.Clmul.ghash t xi bs ⦃ r => toPoly (blockBE r.val) =
      ghashPoly H (toPoly (blockBE xi.val)) (bs.val.map fun b => toPoly (blockBE b.val)) ⦄ := by
  rw [low.x86_64.ghash.Clmul.ghash]
  by_cases empty : bs.val = []
  · simp [core.slice.Slice.is_empty, Slice.length, empty, ghashPoly_nil]
  · have pos : 0 < bs.length := List.length_pos_iff.mpr empty
    have : core.slice.Slice.is_empty bs = ok false := by
      simp [core.slice.Slice.is_empty, empty]
    simp only [this, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact hash_blocks_powers hH xi t bs pos small fun i hi => ht i (by omega)

/-! ## `ClmulTable::new` -/

/-- One call fills the table from the H in its last row. -/
theorem key_powers_spec {H : P} (hH : Small H) (t : Std.Array (Std.Array U8 16#usize) 8#usize)
    (ht : toPoly (decodeKeyBlock t.val[7]!) = shiftKey1 128 gf128ModulusLowTerms (gPower H 1)) :
    low.x86_64.ghash.key_powers t ⦃ r => TableFor H r ⦄ := by
  refine sysv_x86_64_call.ghashclmul (.keyPowers t) _ fun s e => ?_
  obtain ⟨rd, wr⟩ := Entry.plain e ⟨rfl, rfl, rfl⟩
  have regs := e.args
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨table, -⟩, -⟩ := regs
  have pre : keyPowers.Pre s := by
    refine ⟨rd, ?_⟩
    rw [wr]
    simp only [refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8]
    rfl
  obtain ⟨tr, u, run, post⟩ := keyPowers.key_powers_correct.1 s pre
  have first : row s.vg.mem (s.vg.gpr .rdi) 7 = decodeKeyBlock t.val[7]! := by
    rw [getElem!_pos t.val 7 (by simp)]
    exact row_of table (by simp)
  have powers := post.powers H hH (by rw [first]; exact ht)
  refine ⟨tr, u, run, ⟨fun r hr => post.gpr r fun m => hr (by simp [m]), nofun,
      fun _ => ?_, fun _ => ?_, ?_, ?_⟩, fun r hr => ?_⟩
  · exact congrArg (fun r => (r.1, r.2.1)) post.rest
  · exact congrArg (·.2.2.2) post.rest
  · exact congrArg (·.2.2.1) post.rest
  · intro a ha
    refine post.mem a fun w hw => ?_
    obtain rfl := List.mem_singleton.mp hw
    have := ha ⟨s.vg.gpr .rdi, 128⟩ (by simp [Operands.owned, refMuts])
    simp only [Region.Contains] at this ⊢
    omega
  · change bytes r = memoryBytes _ _ _ ++ [] at hr
    rw [List.append_nil] at hr
    intro i hi
    rw [getElem!_pos r.val (7 - i) (by simp; omega), ← row_of hr.symm (by simp; omega)]
    exact powers i (by omega)

theorem clmul_new_eq (h : Std.U128) (hw : low.x86_64.cpu.HaveAesHardware) :
    low.x86_64.ghash.ClmulTable.new h hw = ok ⟨clmulPowers h.bv⟩ := by
  have built : low.x86_64.ghash.ClmulTable.new h hw ⦃ t => TableFor (toPoly h.bv) t.powers ⦄ := by
    rw [low.x86_64.ghash.ClmulTable.new, shift_key_eq]
    simp only [bind_ok, lift]
    step as ⟨t, ht⟩
    have first : decodeKeyBlock t.val[7]! = skBV h.bv := by
      rw [ht, Std.Array.set_val_eq, show (7#usize : Usize).val = 7 from rfl,
        rind.Loop.getElem!_set_self _ _ _ (by simp), to_le_bytes_eq, decode_store]
    step with key_powers_spec (small_toPoly h.bv) t (by rw [first]; exact toPoly_skBV h.bv) as ⟨r, hr⟩
    exact hr
  revert built
  cases low.x86_64.ghash.ClmulTable.new h hw with
  | ret t =>
    exact fun ht => congrArg (fun p => ok (low.x86_64.ghash.ClmulTable.mk p))
      (tableFor_eq h.bv t.powers (by simpa using ht))
  | _ => simp

theorem clmul_new_spec (h : Std.U128) (hw : low.x86_64.cpu.HaveAesHardware) :
    ∃ t, low.x86_64.ghash.ClmulTable.new h hw = ok t ∧ TableFor (toPoly h.bv) t.powers :=
  ⟨_, clmul_new_eq h hw, tableFor_clmulPowers h.bv⟩

end rind.x86_64
