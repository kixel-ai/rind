module
public import Rind.Aarch64.Abi.GhashNeon
public import Rind.Aarch64.Aes.Funs
public import Rind.Aarch64.AesBlockProof
public import Rind.Aarch64.GhashNeonSail
public import Rind.ValeBytes
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd rind.spec
open VG rind.aarch64.asm

namespace rind.aarch64.ghashNeon
open rind.aarch64.aes.low.aarch64.ghash_neon_armv8 Rind.AArch64.GhashNeon rind.s2n
open rind.aarch64.vpaes (Block frame_abi)

/-- `NeonTable::new` twists the key H, which it reads as a big-endian block. -/
theorem new_spec (h : Block) : NeonTable.new h ⦃ t => pair t = ghashTwist (blockBE h.val) ⦄ := by
  unfold NeonTable.new
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, show (64#i32).val ≥ 0 by decide,
    show (64#i32).toNat = 64 by decide, UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide,
    ↓reduceIte, lift, bind_ok]
  refine aapcs64_call.ghashneon (.init _) _ ?_
  rintro s ⟨pre, key⟩
  obtain ⟨t, u, run, post, f⟩ := init_sail.1 () s pre
  refine ⟨t, u, run, ⟨frame_abi f (by decide) (by decide), f.x29, fun x hx => ?_⟩, fun r hr => ?_⟩
  · rw [post]
    exact rind.asm.write_other _ _ _ _ _ (rind.asm.outside (hx ⟨s.vg.gpr .x0, 16⟩ (by simp)))
  · rw [hr, post, read_write_self, key]
    refine congrArg ghashTwist ?_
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
    refine aapcs64_call.ghashneon (.ghash xi t bs hne hn) _ ?_
    intro s args
    have pre : Pre s H (bs.val.map fun b => blockBE b.val) :=
      { wr := args.wr, table := args.table, key := args.key.trans ht, static := args.static,
        m1 := args.m1, m2 := args.m2, input := args.input,
        nonempty := by simpa [Slice.length] using Nat.pos_iff_ne_zero.mp hne,
        count := by simpa [Slice.length] using args.count }
    obtain ⟨t', u, run, post, f⟩ := ghash_sail.1 (H, _) s pre
    refine ⟨t', u, run, ⟨frame_abi f (by decide) (by decide), f.x29, fun x hx => ?_⟩, fun r hr => ?_⟩
    · rw [post]
      exact rind.asm.write_other _ _ _ _ _ (rind.asm.outside (hx ⟨s.vg.gpr .x0, 16⟩ (by simp)))
    · rw [blockBE, hr, post, read_write_self, reverseBytesQuad32_involutive, readBE, args.xi]
      rfl

end rind.aarch64.ghashNeon
