module
public import Rind.Aarch64.Abi.GhashNeon
public import Rind.Aarch64.Aes.Funs
public import Rind.Aarch64.AesBlockProof
public import Rind.Aarch64.GhashCall
public import Rind.ValeBytes
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.spec
open VG rind.aarch64.asm

namespace rind.aarch64.ghashNeon
open rind.aarch64.aes.low.aarch64.ghash_neon_armv8 Rind.AArch64.GhashNeon rind.s2n
open rind.abi rind.aarch64.aesFfi

theorem init_released : object release.ghash_neon_armv8.gcm_init_neon.body = ⟨Rind.AArch64.function init⟩ := by
  release_words

theorem ghash_released : object release.ghash_neon_armv8.gcm_ghash_neon.body = ⟨Rind.AArch64.function prog⟩ := by
  release_words

theorem masks_released : release.ghash_neon_armv8.gcm_ghash_neon.statics.map (fun t => (t.symbol, t.bytes)) =
    [(masksName, (mask34 ++ mask12 : BitVec 256).toLEBytes)] := by decide +kernel

theorem init_spec (out w : Std.Array U64 2#usize) : init_asm out w ⦃ t => pair t = ghashTwist (swap (pair w)) ⦄ := by
  refine Writes.reads (dst := .x0) (n := 1) (by shape)
    ((aapcs64_call.ghashneon (.ghashNeonInit out w)).sail init_released) (fun _ _ => ghashTwist (swap (pair w)))
    (fun s h => ?_) fun _ _ r _ hr => by rw [← block_pair, hr 0 (by decide)]
  have key := Points.held (r := .x1) (bs := bytes w) (by shape) h
  have load := read_block (i := 0) key.1 (by simp)
  rw [Nat.mul_zero, BitVec.add_zero, block_pair] at load
  obtain ⟨t, u, run, post, f⟩ := init_sail.1 () s ⟨⟨_, key.2, by simp [Region.Contains]⟩,
    by simpa using Writes.out (dst := .x0) (n := 1) (by shape) h (i := 0) (by decide)⟩
  rw [load] at post
  refine ⟨t, u, run, fun i hi => ?_, fun x hx => ?_, f.mono (by decide) (by decide)⟩
  · obtain rfl : i = 0 := by omega
    rw [post, Nat.mul_zero, BitVec.add_zero, read_write_self]
  · rw [post, rind.asm.write_other _ _ _ _ _ (by simpa using hx)]

/-- `NeonTable::new` twists the key H, which it reads as a big-endian block. -/
theorem new_spec (h : Block) : NeonTable.new h ⦃ t => pair t = ghashTwist (blockBE h.val) ⦄ := by
  unfold NeonTable.new
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, show (64#i32).val ≥ 0 by decide,
    show (64#i32).toNat = 64 by decide, UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide,
    ↓reduceIte, lift, bind_ok]
  refine WP.spec_mono (init_spec _ _) fun t ht => ht.trans (congrArg ghashTwist ?_)
  rw [← from_be_blockBE]
  generalize core.num.U128.from_be_bytes h = x
  simp only [pair, Std.Array.make, swap, lo, hi]
  simp
  bv_decide

theorem clone_spec (t : NeonTable) : NeonTable.Insts.CoreCloneClone.clone t ⦃ c => c = t ⦄ := by
  unfold NeonTable.Insts.CoreCloneClone.clone
  apply WP.spec_bind (core.array.CloneArray.clone_spec core.clone.CloneU64 t fun _ _ => rfl)
  rintro _ rfl
  exact (WP.spec_ok _).mpr rfl

/-- The routine folds nonempty input; the wrapper returns empty input unchanged. -/
theorem ghash_spec (H : BitVec 128) (t : NeonTable) (ht : pair t = ghashTwist H) (xi : Block)
    (bs : Slice Block) (hn : 16 * bs.length < 2 ^ 63) :
    NeonTable.ghash t xi bs ⦃ r =>
      blockBE r.val = nistGhash H (blockBE xi.val) (bs.val.map fun b => blockBE b.val) ⦄ := by
  unfold NeonTable.ghash
  simp only [core.slice.Slice.is_empty, bind_ok]
  split
  · rename_i e
    have : bs.val = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.length] using e)
    simp [WP.spec_ok, this, nistGhash]
  · rename_i e
    have hne : 0 < bs.length := by
      have : ¬bs.length = 0 := by simpa using e
      omega
    refine folds ((aapcs64_call.ghashneon (.ghashNeon xi t bs hn hne)).sail ghash_released) (by shape) (by shape) H _ fun s h => ?_
    have table := Points.held (r := .x1) (bs := bytes t) (by shape) h
    have load := read_block (i := 0) table.1 (by simp)
    rw [Nat.mul_zero, BitVec.add_zero, block_pair] at load
    have masks := static_held (masks_released ▸ List.mem_singleton_self _) h
    obtain ⟨t', u, run, mem, frame⟩ := ghash_sail.1 (H, _) s
      { wr := by simpa using Writes.out (dst := .x0) (n := 1) (by shape) h (i := 0) (by decide)
        table := ⟨_, table.2, by simp [Region.Contains]⟩
        key := load.trans ht
        static := ⟨_, List.mem_append_left _ masks.2, by simp [Region.Contains]⟩
        m1 := by simpa using (read_block (i := 0) masks.1 (by decide +kernel)).trans (by decide +kernel)
        m2 := (read_block (i := 1) masks.1 (by decide +kernel)).trans (by decide +kernel)
        input := input_held (bs := bs) (by shape) h
        nonempty := by simpa [Slice.length] using Nat.pos_iff_ne_zero.mp hne
        count := by
          rw [h.args (.x3, .imm (BitVec.ofNat 64 (16 * bs.length))) (by simp [aapcs64.CallDesc.model, taint.regOf]),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.length_map] }
    exact ⟨t', u, run, mem, frame.mono (by decide) (by decide)⟩

end rind.aarch64.ghashNeon
