module
public import Rind.X86_64.GhashSsse3
public import Rind.X86_64.Abi.Ghash
public import Rind.X86_64.GhashDispatch
import Rind.X86_64.Asm
public import Rind.X86_64.SysVProof
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# From the SSSE3 assembly entry to GCM's hash callback

The generic call rule gives the assembly's proof its entry state, the two
statics among it, and turns the state it writes into Rust's. An empty slice
never reaches the assembly.
-/

namespace rind.x86_64.ssse3
open Aeneas Aeneas.Std Result VG rind.abi rind.vale rind.simd rind.x86_64.asm rind.x86_64.sysv
open rind.x86_64.aes low.x86_64.ghash_ssse3_x86_64
open Rind.X86_64.GhashSsse3 Rind.X86_64.Ssse3

/-- Sixteen bytes that memory holds are the vector a load gives. -/
theorem vector_held {m : Mem} {p : Addr} {n : Nat} {b : List (BitVec 8)} (h : memoryBytes m p n = b) (len : n = 16) :
    m.readW p 128 = leBytesToQuad32 b := by
  subst len
  apply eq_of_byte_eq
  intro i hi
  rw [byte_leBytesToQuad32 _ hi, ← h, getElem!_pos _ i (by simpa [memoryBytes] using hi)]
  simp only [memoryBytes, List.getElem_map, List.getElem_range]
  exact (congrArg (BitVec.extractLsb' (8 * i) 8) (BitVec.setWidth_eq (m.read p 16))).trans (Mem.extractLsb'_read m p hi)

theorem block_held {m : Mem} {p : Addr} {n : Nat} {b : Std.Array U8 16#usize} (h : memoryBytes m p n = abi.bytes b)
    (len : n = 16) : m.readW p 128 = loadBytes b.val :=
  vector_held (h.trans (flatMap_u8 b.val)) len

/-- A block within a buffer the call may read. -/
theorem load {s : S} {p : Addr} {n i : Nat} (rd : ⟨p, n⟩ ∈ s.vg.rd) (fit : 16 * i + 16 ≤ n) {v : BitVec 128}
    (h : s.vg.mem.readW (p + BitVec.ofNat 64 (16 * i)) 128 = v) :
    s.vg.load128 (p + BitVec.ofNat 64 (16 * i)) = some v := by
  have : InRegions (s.vg.rd ++ s.vg.wr) (p + BitVec.ofNat 64 (16 * i)) 16 :=
    inR (List.mem_append_left _ rd) (by simp only [add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  rw [VG.X86_64.State.load128, ite_eq_left this, h]

theorem reads {s : S} : ∀ {xs : List (Std.Array U8 16#usize)} {p : Addr},
    (∀ i (hi : i < xs.length), s.vg.load128 (p + BitVec.ofNat 64 (16 * i)) = some (loadBytes xs[i].val)) →
    Reads s p (xs.map fun b => blockBE b.val)
  | [], _, _ => trivial
  | x :: xs, p, h => by
    refine ⟨?_, reads fun i hi => ?_⟩
    · have := h 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero, ← reverseBytesQuad32_involutive (loadBytes x.val)] at this
    · have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this

variable {h : Quad32} {t : Ssse3Table} {xi : Std.Array U8 16#usize} {bs : Slice (Std.Array U8 16#usize)}

/-- The call's one mutable buffer, all it may write. -/
theorem writes {hobj : 16 * bs.length < 2 ^ 63} {s : S} (e : (ghashCall xi t bs hobj).entry s) :
    s.vg.wr = [⟨s.vg.gpr .rdi, 16⟩] := e.wr.trans (by simp [refMuts])

/-- The state Rust calls the assembly in is one its proof covers. -/
theorem enters (hne : 0 < bs.length) {hobj : 16 * bs.length < 2 ^ 63} {s : S} (e : (ghashCall xi t bs hobj).entry s) :
    Call s (tableRow t) (blockBE xi.val) (bs.val.map fun b => blockBE b.val) := by
  obtain ⟨state, -⟩ := e.args (.rdi, .refMut (abi.bytes xi)) (by simp)
  obtain ⟨table, aligned, tableRd⟩ := e.ref (r := .rsi) (b := abi.bytes t) (align := 16) (by simp)
  obtain ⟨input, -, inputRd⟩ := e.ref (r := .rdx) (b := abi.bytes bs) (align := 1) (by simp)
  have count : s.vg.gpr .rcx = BitVec.ofNat 64 (16 * bs.length) := e.args (.rcx, .imm _) (by simp)
  obtain ⟨revs, revsAligned, revsRd⟩ := e.const (p := s.vg.syms reverseName) (b := le reverseBytes) (align := 16)
    (.head _)
  obtain ⟨low, lowAligned, lowRd⟩ := e.const (p := s.vg.syms maskName) (b := le low4Mask) (align := 16) (.tail _ (.head _))
  have writes := writes e
  have static {p : Addr} {words : List (BitVec 64)} (held : memoryBytes s.vg.mem p (le words).length = le words)
      (rd : ⟨p, (le words).length⟩ ∈ s.vg.rd) (two : words.length = 2) :
      s.vg.load128 p = some (leBytesToQuad32 (le words)) := by
    have len : (le words).length = 16 := by rw [le_length (k := 8), two]
    have := load (i := 0) rd (by omega) rfl
    rwa [Nat.mul_zero, BitVec.add_zero, vector_held held len] at this
  have size : (abi.bytes t).length = 256 := by simp
  have length : (abi.bytes bs).length = 16 * bs.length := by simp
  exact {
    xi := by
      rw [blockBE, reverseBytesQuad32_involutive, ← block_held state (by simp)]
      have : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) 16 :=
        inR (List.mem_append_right _ (by rw [writes]; exact .head _)) (by simp)
      rw [VG.X86_64.State.load128, ite_eq_left this]
    write := inR (by rw [writes]; exact .head _) (by simp)
    tab := fun i hi => by
      have row := row_of table (i := i) (by simpa using hi)
      rw [← getElem!_pos t.val i] at row
      refine ⟨?_, load tableRd (by rw [size]; omega) row⟩
      change _ % 16 = 0 at aligned
      simp only [Cursor.ptr, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    input := reads fun i hi => load inputRd (by rw [length]; change i < bs.val.length at hi; change _ ≤ 16 * bs.val.length; omega) (row_of input hi)
    len := by rw [count, BitVec.toNat_ofNat, List.length_map]; exact Nat.mod_eq_of_lt (by omega)
    nonempty := by simpa using List.ne_nil_of_length_pos hne
    reverse := ⟨revsAligned, (static revs revsRd rfl).trans (congrArg some (by decide +kernel))⟩
    lowMask := ⟨lowAligned, (static low lowRd rfl).trans (congrArg some (by decide +kernel))⟩ }

/-- On at least one whole block, the assembly continues GHASH. -/
theorem callback (ht : TableFor h t) (hne : 0 < bs.length) (hobj : 16 * bs.length < 2 ^ 63) :
    ghash_call xi t bs ⦃ r => toPoly (blockBE r.val) =
      ghashPoly (toPoly h) (toPoly (blockBE xi.val)) (bs.val.map fun b => toPoly (blockBE b.val)) ⦄ := by
  refine sysv_x86_64_call.ghash (.ghash xi t bs hobj hne) _ fun s e => ?_
  obtain ⟨tr, u, run, value, hu, hash⟩ := ghash_spec (enters hne e) ht.rows
  have mem : u.vg.mem = s.vg.mem.writeW (s.vg.gpr .rdi) (reverseBytesQuad32 value) := congrArg (fun z => z.vg.mem) hu
  refine ⟨tr, u, run, ⟨fun r hr => ?_, nofun, nofun, nofun, congrArg (fun z => z.vg.mxcsr) hu, fun x hx => ?_⟩, fun r hr => ?_⟩
  · have := congrArg (fun z => z.vg.gpr r) hu
    change r ∉ volatile at hr
    revert hr this
    cases r <;> intro this hr <;> first | exact this | exact absurd (by decide) hr
  · have out := hx ⟨s.vg.gpr .rdi, 16⟩ (List.mem_cons_of_mem _ (by simp [refMuts]))
    exact mem ▸ write_other _ _ 16 _ x (rind.asm.outside out)
  · change abi.bytes r = memoryBytes _ _ _ ++ [] at hr
    rw [List.append_nil] at hr
    have out := (block_held hr.symm (by simp)).symm
    rw [mem, Mem.readW_writeW_self _ _ 16 _ (by decide)] at out
    rw [blockBE, out, reverseBytesQuad32_involutive, hash, List.map_map]
    rfl

/-- The SSSE3 table hashes whole blocks. -/
theorem hashes {h : Quad32} {t : Ssse3Table} (ht : TableFor h t) : Hashes (toPoly h) (.Ssse3 t) := by
  rintro ⟨table, c⟩ blocks e small
  obtain rfl : table = _ := e
  simp only [low.x86_64.ghash.Ghash.add_blocks]
  apply WP.spec_bind (Pₘ := fun r => toPoly (blockBE r.val) =
    ghashPoly (toPoly h) (toPoly (blockBE c.val)) (blocks.val.map fun b => toPoly (blockBE b.val)))
  · simp only [Ssse3Table.ghash, core.slice.Slice.is_empty, bind_ok]
    by_cases empty : blocks.val = []
    · rw [ite_eq_left (by simp [Slice.length, empty]), WP.spec_ok]
      simp only [empty, List.map_nil, ghashPoly_nil]
    · rw [ite_eq_right (by simpa [Slice.length] using empty)]
      exact callback ht (List.length_pos_of_ne_nil empty) small
  · intro r hr
    exact (WP.spec_ok _).2 ⟨rfl, hr⟩

/-- Rust's key setup establishes the hash contract on this tier. -/
theorem new_hashes (h : Std.Array U8 16#usize) (cpu : low.x86_64.cpu.HaveSsse3) :
    Ssse3Table.new h cpu ⦃ t => Hashes (toPoly (blockBE h.val)) (.Ssse3 t) ⦄ := by
  step with table_new_spec h cpu as ⟨t, ht⟩
  exact hashes ht

end rind.x86_64.ssse3
