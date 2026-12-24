module
public import Rind.Aarch64.Aes.Funs
public import Rind.Aarch64.Abi
public import Rind.Aarch64.GhashPmullSail
public import Rind.Aarch64.VpaesFfi
public import Rind.GhashSpec
public import Rind.GcmSpec
public import Rind.Aarch64.AesGcmBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

/-!
# rind's PMULL GHASH

`PmullTable::new` and `PmullTable::ghash` call the assembly
`Rind.Aarch64.GhashPmullAsm` proves: the table is s2n-bignum's `htable8` of
the twisted key, which its AES-GCM kernels also take, and GHASH is SP
800-38D's. Short AES-GCM multiplies by the same table.
-/

local notation "P" => Polynomial (ZMod 2)

set_option maxRecDepth 20000

namespace rind.aarch64.pmull
open rind.aarch64.aes

/-! ## The table `PmullTable::new` builds -/

open VG rind.s2n rind.aarch64.asm rind.aarch64.ghashPmull
open rind.abi rind.aarch64.aesFfi
open rind.aarch64.ghashNeon (pair readBE block_pairs input_held folds)

/-- A table for the GHASH key `H`: the twelve entries of s2n-bignum's
`htable8`, H to H^8 and their middle terms. -/
def TableFor (H : P) (t : low.aarch64.ghash.PmullTable) : Prop :=
  ∃ h, toPoly h = H ∧ t.htable.val.map pair = htable8 (ghashTwist h)

theorem pair_wordsOf (x : BitVec 128) : pair (wordsOf x) = x := by
  change hi x ++ lo x = x
  simp only [hi, lo]
  bv_decide

theorem wordsOf_pair (w : Std.Array U64 2#usize) : wordsOf (pair w) = w := by
  have hl : w.val.length = 2 := w.property
  obtain ⟨a, b, h⟩ := List.length_eq_two.mp hl
  apply Std.Array.ext
  change [(⟨lo (pair w)⟩ : U64), ⟨hi (pair w)⟩] = w.val
  simp only [pair, h, List.getElem!_cons_succ, List.getElem!_cons_zero, lo_append, hi_append]

/-- A table written out in Lean, for hypothesis witnesses. -/
theorem table_exists (h : BitVec 128) (tok : low.aarch64.cpu.HaveCryptoExt) : ∃ t, TableFor (toPoly h) t :=
  ⟨⟨Std.Array.make 12#usize ((htable8 (ghashTwist h)).map wordsOf) (by simp [htable8, htable4]), none, ⟨none, tok⟩⟩,
    h, rfl, by rw [Std.Array.make_val, List.map_map]; exact List.map_id'' pair_wordsOf _⟩

theorem init_released : object release.ghash_pmull.gcm_init_pmull.body = ⟨Rind.AArch64.function Rind.AArch64.GhashPmull.init⟩ := by
  release_words

theorem ghash_released : object release.ghash_pmull.gcm_ghash_pmull.body = ⟨Rind.AArch64.function Rind.AArch64.GhashPmull.prog⟩ := by
  release_words

theorem init_spec (h : Block) :
    low.aarch64.ghash_pmull.init_asm (Std.Array.repeat 12#usize (Std.Array.repeat 2#usize 0#u64)) h
      ⦃ t => t.val.map pair = htable8 (ghashTwist (blockBE h.val)) ⦄ := by
  refine Writes.reads (dst := .x0) (n := 12) (by shape) ((aapcs64_call.ghashpmull (.ghashPmullInit _ h)).sail init_released)
    (fun _ i => (htable8 (ghashTwist (blockBE h.val)))[i]!) (fun s call => ?_) fun _ _ r _ hr => ?_
  · have key := Points.held (r := .x1) (bs := bytes h) (by shape) call
    have load := read_block (i := 0) key.1 (by simp)
    rw [Nat.mul_zero, BitVec.add_zero, block_one] at load
    have value : readBE s.vg.mem (s.vg.gpr .x1) = blockBE h.val := congrArg reverseBytesQuad32 load
    obtain ⟨t, u, run, post⟩ := init_sail.1 () s ⟨⟨_, key.2, by simp [Region.Contains]⟩,
      Writes.all (dst := .x0) (n := 12) (by shape) call⟩
    refine ⟨t, u, run, fun i hi => ?_, fun x hx => ?_, post.2.mono (by decide) (by decide)⟩
    · rw [post.powers i hi, getElem!_pos _ i hi]
      simp only [value]
      rfl
    · rw [post.1]
      exact ghashPmull.stores_other _ _ _ _ hx
  · apply List.ext_getElem (by simp [htable8, htable4])
    intro i hi hi'
    have hi : i < 12 := hi'
    have := hr i hi
    rw [show bytes r = r.val.flatMap bytes from rfl, block_pairs _ (by simpa using hi),
      getElem!_pos r.val i (by simpa using hi), getElem!_pos _ i hi'] at this
    rw [List.getElem_map]
    exact this

theorem pmull_new_spec (h : Std.U128) (tok : low.aarch64.cpu.HaveCryptoExt)
    (o : Option low.aarch64.cpu.HaveSha3) (ho : low.aarch64.cpu.HaveSha3.check = ok o) :
    ∃ t, low.aarch64.ghash.PmullTable.new h tok = ok t ∧ TableFor (toPoly h.bv) t ∧ t.eight_way = o ∧
      t.vg = ⟨none, tok⟩ := by
  obtain ⟨t, ht, hv⟩ := vpaes.ok_of_spec (init_spec (core.num.U128.to_be_bytes h))
  rw [blockBE_to_be] at hv
  exact ⟨⟨t, o, ⟨none, tok⟩⟩, by simp [low.aarch64.ghash.PmullTable.new, lift, ht, ho,
    low.aarch64.aes_gcm_vg.LazyVgKey.new], ⟨_, rfl, hv⟩, rfl, rfl⟩

/-- `GhashTable::new` on a CPU with the crypto extension builds a PMULL table
of the key's powers, with `eight_way` what the SHA3 check found and the cell
`LazyVgKey::new` makes. -/
theorem ghash_table_new_spec (h : Std.U128) (tok : low.aarch64.cpu.HaveCryptoExt)
    (htok : low.aarch64.cpu.HaveCryptoExt.check = ok (some tok))
    (o : Option low.aarch64.cpu.HaveSha3) (ho : low.aarch64.cpu.HaveSha3.check = ok o) :
    ∃ t, low.aarch64.ghash.GhashTable.new h = ok (.Pmull t) ∧ TableFor (toPoly h.bv) t ∧ t.eight_way = o ∧
      t.vg = ⟨none, tok⟩ := by
  obtain ⟨t, ht, hf, he, hc⟩ := pmull_new_spec h tok o ho
  exact ⟨t, by simp [low.aarch64.ghash.GhashTable.new, htok, ht], hf, he, hc⟩

/-- The wrapper returns the hash of no blocks unchanged. -/
theorem ghash_spec (h : BitVec 128) (t : low.aarch64.ghash.PmullTable)
    (ht : t.htable.val.map pair = htable8 (ghashTwist h)) (xi : Block) (bs : Slice Block)
    (hn : 16 * bs.length < 2 ^ 63) :
    low.aarch64.ghash.PmullTable.ghash t xi bs ⦃ r =>
      blockBE r.val = nistGhash h (blockBE xi.val) (bs.val.map fun b => blockBE b.val) ⦄ := by
  unfold low.aarch64.ghash.PmullTable.ghash
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i e
    have : bs.val = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.length] using e)
    simp [WP.spec_ok, this, nistGhash]
  · refine folds ((aapcs64_call.ghashpmull (.ghashPmull xi t.htable bs hn)).sail ghash_released) (by shape) (by shape) h _
      fun s call => ?_
    have table := Points.held (r := .x1) (bs := bytes t.htable) (by shape) call
    obtain ⟨t', u, run, mem, frame⟩ := ghash_sail.1 (h, _) s
      { wr := by simpa using Writes.out (dst := .x0) (n := 1) (by shape) call (i := 0) (by decide)
        table := ⟨_, table.2, by simp [Region.Contains]⟩
        powers := fun i hi => by
          rw [read_block table.1 (by simp; omega), show bytes t.htable = t.htable.val.flatMap bytes from rfl,
            block_pairs _ (by simpa using hi), getElem!_pos t.htable.val i (by simpa using hi)]
          simp only [← ht, List.getElem_map]
        input := input_held (bs := bs) (by shape) call
        count := by
          rw [call.args (.x3, .imm (BitVec.ofNat 64 bs.length)) (by simp [aapcs64.CallDesc.model, taint.regOf]),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.length_map] }
    exact ⟨t', u, run, mem, frame.mono (by decide) (by decide)⟩

/-- The table's words are the ones the kernels' theorems name. -/
theorem htable8_eq (h : BitVec 128) (t : low.aarch64.ghash.PmullTable) (ht : TableFor (toPoly h) t) :
    t.htable.val = (htable8 (ghashTwist h)).map wordsOf := by
  obtain ⟨h', e, ht⟩ := ht
  rw [← toPoly_inj e, ← ht, List.map_map]
  exact (List.map_id'' wordsOf_pair _).symm

end rind.aarch64.pmull
