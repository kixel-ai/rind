module
public import Rind.X86_64.AesGcmAvx512Hash
public import Rind.X86_64.GhashDispatch
import Rind.X86_64.SysVProof
@[expose] public section
open Aeneas Aeneas.Std Result VG rind.vale rind.simd rind.abi Polynomial

/-!
# rind's AVX-512 GHASH, as Rust calls it

`hash_update_spec` gives `aesgcmavx512asm.hash_update_run` its entry state from
the call and turns the final memory into what Rust reads. `avx512_hashes` is
`Ghash::add_blocks` over an AVX-512 table: the 512-bit routine for the whole
groups of sixteen blocks, and PCLMULQDQ for the rest.
-/

local notation "P" => Polynomial (ZMod 2)

namespace rind.x86_64

open gcm_init_avx512 (pz)

/-- One call, for a table that holds the sixteen powers of `h`. -/
theorem hash_update_spec {h : BitVec 128} (xi : Std.Array U8 16#usize) (t : low.x86_64.aes_gcm_vaes.Htable)
    (bs : Slice (Std.Array U8 16#usize)) (pos : 0 < bs.length) (whole : bs.length % 16 = 0)
    (small : 16 * bs.length < 2 ^ 63) (ht : ∀ i < 16, decodeKeyBlock t.val[i]! = pz h (16 - i)) :
    low.x86_64.aes_gcm_vaes.hash_update_avx512 xi t bs ⦃ r => toPoly (blockBE r.val) =
      ghashPoly (toPoly h) (toPoly (blockBE xi.val)) (bs.val.map fun b => toPoly (blockBE b.val)) ⦄ := by
  refine sysv_x86_64_call.ghashclmul (.hashUpdateAvx512 xi t bs small) _ fun s e => ?_
  have regs := e.args
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨state, -⟩, -, -, len, -⟩ := regs
  obtain ⟨table, -, tableIn⟩ := e.ref (r := .rsi) (b := bytes t) (align := 64) (by simp)
  obtain ⟨data, -, dataIn⟩ := e.ref (r := .rdx) (b := bytes bs) (align := 1) (by simp)
  have sizeT : (bytes t).length = 256 := by simp
  have sizeD : (bytes bs).length = 16 * bs.length := by simp [Slice.length]
  rw [sizeT] at table tableIn
  rw [sizeD] at data dataIn
  have stateIn : ⟨s.vg.gpr .rdi, 16⟩ ∈ s.vg.wr := by
    rw [e.wr]
    simp [refMuts]
  have pre : aesgcmavx512asm.HashPre bs.length h s :=
    { state := ⟨_, stateIn, by simp [Region.Contains]⟩
      table := ⟨_, List.mem_append_left _ tableIn, by simp [Region.Contains]⟩
      data := ⟨_, List.mem_append_left _ dataIn, by simp [Region.Contains]⟩
      len, pos, whole
      small := by omega
      powers := fun k hk => by
        have := row_of table (i := k) (by simpa using hk)
        rw [hashBlocks.row] at this
        rw [this, ← getElem!_pos t.val k (by simpa using hk), ht k hk] }
  obtain ⟨tr, u, run, post⟩ := aesgcmavx512asm.hash_update_run pre
  obtain ⟨x, mem, hash⟩ := post.mem
  have start : s.vg.mem.readW (s.vg.gpr .rdi) 128 = decodeKeyBlock xi := by
    have := row_of (xs := [xi]) (by simpa using state) (i := 0) (by simp)
    simpa [hashBlocks.row] using this
  have input : hashBlocks.blocks s.vg.mem (s.vg.gpr .rdx) bs.length = bs.val.map fun b => blockBE b.val := by
    refine List.ext_getElem (by simp [hashBlocks.blocks]) fun i h1 h2 => ?_
    simp only [hashBlocks.blocks, List.getElem_map, List.getElem_range]
    rw [row_of data (by simpa using h2)]
    rfl
  rw [start, input, List.map_map] at hash
  refine ⟨tr, u, run, sysv.Frame.of (changed := [.rdx, .rcx]) rfl ⟨rfl, rfl, rfl⟩ post.gpr post.mxcsr
    fun y hy => ?_, fun r hr => ?_⟩
  · have away := hy ⟨s.vg.gpr .rdi, 16⟩ (List.mem_cons_of_mem _ (by simp [refMuts]))
    simp only [Region.Contains] at away
    rw [mem]
    exact rind.asm.write_other _ _ _ _ _ (by omega)
  · have held : bytes r = memoryBytes u.vg.mem (s.vg.gpr .rdi) 16 := by
      simpa [refMuts] using contents_one hr
    have out := row_of (xs := [r]) (by simpa using held.symm) (i := 0) (by simp)
    rw [mem] at out
    have value : decodeKeyBlock r = x := by
      simpa [hashBlocks.row, Mem.readW_writeW_self _ _ 16 _ (by decide)] using out.symm
    rw [← value] at hash
    exact hash

/-- The AVX-512 table holds the key's sixteen powers, highest first, as its
initializer leaves them (`gcm_init_avx512.pz`). -/
def Avx512Powers (H : P) (t : low.x86_64.ghash.GhashTableAvx512) : Prop :=
  ∃ h, toPoly h = H ∧ ∀ i < 16, decodeKeyBlock t.vaes.htable.val[i]! = pz h (16 - i)

/-- `Ghash::add_blocks` over an AVX-512 table continues GHASH. -/
theorem avx512_hashes {H : P} {t : low.x86_64.ghash.GhashTableAvx512} (powers : Avx512Powers H t)
    (eight : TableFor H t.vaes.lowPowers) : Hashes H (.Avx512 t) := by
  obtain ⟨h, rfl, ht⟩ := powers
  rintro ⟨table', c⟩ blocks e small
  obtain rfl : table' = _ := e
  simp only [low.x86_64.ghash.Ghash.add_blocks, lift, bind_ok, low_powers_eq]
  have cut : (blocks.len &&& ~~~15#usize).val = 16 * (blocks.length / 16) := by rw [and_not15_val, Slice.len_val]
  have fits : 16 * (blocks.length / 16) ≤ blocks.val.length := by simp only [Slice.length]; omega
  have split : core.slice.Slice.split_at blocks (blocks.len &&& ~~~15#usize) ⦃ p =>
      p.1.val = blocks.val.take (16 * (blocks.length / 16)) ∧ p.2.val = blocks.val.drop (16 * (blocks.length / 16)) ⦄ := by
    rw [core.slice.Slice.split_at, dite_eq_left (by rw [cut]; exact fits), WP.spec_ok]
    simp only [Slice.from_val, List.splitAt_eq, cut, and_self]
  apply WP.spec_bind split
  rintro ⟨bulk, rest⟩ ⟨hb, hr⟩
  simp only at hb hr
  have bulkLen : bulk.length = 16 * (blocks.length / 16) := by
    rw [Slice.length, hb, List.length_take, Nat.min_eq_left fits]
  have restLen : rest.length ≤ blocks.length := by
    rw [Slice.length, hr, List.length_drop]
    exact Nat.sub_le _ _
  have whole : blocks.val = bulk.val ++ rest.val := by rw [hb, hr, List.take_append_drop]
  have finish (a : Std.Array U8 16#usize) (ha : toPoly (blockBE a.val) =
      ghashPoly (toPoly h) (toPoly (blockBE c.val)) (bulk.val.map fun b => toPoly (blockBE b.val))) :
      (do
        let a ← low.x86_64.ghash.Clmul.ghash t.vaes.lowPowers a rest
        ok (⟨.Avx512 t, a⟩ : low.x86_64.ghash.Ghash)) ⦃ g => g.table = .Avx512 t ∧
          g.poly = ghashPoly (toPoly h) (toPoly (blockBE c.val)) (blocks.val.map fun b => toPoly (blockBE b.val)) ⦄ := by
    apply WP.spec_bind (clmul_ghash_spec (small_toPoly h) eight a rest (by omega))
    intro r hr
    refine (WP.spec_ok _).2 ⟨rfl, ?_⟩
    change toPoly (blockBE r.val) = _
    rw [hr, ha, whole, List.map_append, ghashPoly_append]
  by_cases empty : bulk.val = []
  · have none : core.slice.Slice.is_empty bulk = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length, empty]
    simp only [uncurry_apply_pair, none, bind_ok, ↓reduceIte]
    exact finish c (by rw [empty, List.map_nil, ghashPoly_nil])
  · have some : core.slice.Slice.is_empty bulk = ok false := by
      simp [core.slice.Slice.is_empty, empty]
    simp only [uncurry_apply_pair, some, bind_ok, Bool.false_eq_true, ↓reduceIte,
      low.x86_64.aes_gcm_vaes.VaesKernel.hash_avx512, Std.bind_assoc]
    apply WP.spec_bind (hash_update_spec c t.vaes.htable bulk (List.length_pos_iff.mpr empty) (by omega) (by omega) ht)
    intro r hr
    exact finish r hr

end rind.x86_64
