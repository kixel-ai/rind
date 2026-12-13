module
public import Rind.Armv7.Generated.HolLight
public import Rind.Armv7.GhashNohw
public import Rind.S2nGcm
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.s2n

/-!
The generated HOL Light contracts cover the assembly calls for NeonTable.
Aeneas translates the key's big-endian split and the empty-input branch.
-/

namespace rind.armv7

open low.arm.ghash_armv4 (NeonTable)

/-- The table's two little-endian words read as one 128-bit value. -/
def neonTableValue (t : NeonTable) : BitVec 128 := t.val[1]!.bv ++ t.val[0]!.bv

/-- Key setup stores the table for the block's big-endian key. -/
@[step]
theorem neon_table_new_spec (h : Std.Array U8 16#usize) (token : low.arm.cpu.HaveNeon) :
    NeonTable.new h token ⦃ t => neonTableValue t = ghashTwist (blockBE h.val) ⦄ := by
  unfold NeonTable.new
  generalize hb : core.num.U128.from_be_bytes h = x
  have hkey : x.bv = blockBE h.val := hb ▸ from_be_blockBE h
  simp only [lift, bind_ok, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar,
    show (64#i32).val ≥ 0 by decide, ite_true, show (64#i32).toNat = 64 by decide,
    UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide]
  apply WP.spec_mono (gcm_init_neon_spec_generated token _ _)
  intro t hs
  simp only [Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ] at hs
  have hj : (UScalar.cast .U64 (⟨x.bv.ushiftRight 64⟩ : U128)).bv ++ (UScalar.cast .U64 x).bv = x.bv :=
    halves_eq x.bv
  rw [hj, hkey] at hs
  exact hs

/-- Empty input returns the original state. The assembly handles nonempty slices. -/
@[step]
theorem neon_table_ghash_spec (t : NeonTable) (h : BitVec 128)
    (ht : neonTableValue t = ghashTwist h) (xi : Std.Array U8 16#usize)
    (input : Slice (Std.Array U8 16#usize)) (hl : 16 * input.length < 2 ^ 32) :
    NeonTable.ghash t xi input ⦃ r =>
      blockBE r.val = nistGhash h (blockBE xi.val) (input.val.map fun b => blockBE b.val) ⦄ := by
  unfold NeonTable.ghash
  by_cases hn : input.length = 0
  · have he : input.val = [] := List.length_eq_zero_iff.mp hn
    simp [core.slice.Slice.is_empty, Slice.length, he, nistGhash]
  simp only [core.slice.Slice.is_empty, hn, decide_false, bind_ok, Bool.false_eq_true, ite_false]
  have hs := gcm_ghash_neon_spec_generated t.token xi t input h hn hl ht
  apply WP.spec_mono hs
  intro r hr
  simp only [blockBE, hr, reverseBytesQuad32_involutive, List.map_map, Function.comp_def]

end rind.armv7
