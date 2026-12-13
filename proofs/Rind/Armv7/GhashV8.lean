module
public import Rind.Armv7.Generated.HolLight
public import Rind.Armv7.GhashNohw
public import Rind.S2nGcm
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.s2n

/-!
The generated HOL Light contracts cover the assembly calls for GhashTable.
Aeneas translates the key's big-endian split and the empty-input branch.
-/

namespace rind.armv7

open low.arm.ghashv8_armx (GhashTable)

/-- The first three entries as read by `gcm_ghash_v8`. -/
def hwTableValue (t : GhashTable) : BitVec 128 × BitVec 128 × BitVec 128 :=
  let value (i : Nat) := t.val[i]!.val[1]!.bv ++ t.val[i]!.val[0]!.bv
  (value 0, value 1, value 2)

/-- The three values `gcm_init_v8` stores for the key `h`: the twisted key
and its square, halves swapped, and between them their Karatsuba middle
halves. -/
def v8Table (h : BitVec 128) : BitVec 128 × BitVec 128 × BitVec 128 :=
  (byteswap128 (hPower (ghashTwist h) 0),
   karatsubaMid (hPower (ghashTwist h) 1) ++ karatsubaMid (hPower (ghashTwist h) 0),
   byteswap128 (hPower (ghashTwist h) 1))

/-- Key setup stores the table for the block's big-endian key. -/
@[step]
theorem ghashv8_table_new_spec (h : Std.Array U8 16#usize) (token : low.arm.cpu.HaveCryptoExt) :
    GhashTable.new h token ⦃ t => hwTableValue t = v8Table (blockBE h.val) ⦄ := by
  unfold GhashTable.new
  generalize hb : core.num.U128.from_be_bytes h = x
  have hkey : x.bv = blockBE h.val := hb ▸ from_be_blockBE h
  simp only [lift, bind_ok, HShiftRight.hShiftRight, UScalar.shiftRight_IScalar,
    show (64#i32).val ≥ 0 by decide, ite_true, show (64#i32).toNat = 64 by decide,
    UScalar.shiftRight, show 64 < UScalarTy.U128.numBits by decide]
  apply WP.spec_mono (gcm_init_v8_spec_generated token _ _)
  intro t hs
  rw [hwTableValue, v8Table, Prod.mk.injEq, Prod.mk.injEq]
  simp only [Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ] at hs
  have hj : (UScalar.cast .U64 (⟨x.bv.ushiftRight 64⟩ : U128)).bv ++ (UScalar.cast .U64 x).bv = x.bv :=
    halves_eq x.bv
  rw [hj, hkey] at hs
  exact hs

/-- Empty input returns the original state. The assembly handles nonempty slices. -/
@[step]
theorem ghashv8_table_ghash_spec (t : GhashTable) (h : BitVec 128)
    (ht : hwTableValue t = v8Table h) (xi : Std.Array U8 16#usize)
    (input : Slice (Std.Array U8 16#usize)) (hl : 16 * input.length < 2 ^ 32) :
    GhashTable.ghash t xi input ⦃ r =>
      blockBE r.val = nistGhash h (blockBE xi.val) (input.val.map fun b => blockBE b.val) ⦄ := by
  unfold GhashTable.ghash
  by_cases hn : input.length = 0
  · have he : input.val = [] := List.length_eq_zero_iff.mp hn
    simp [core.slice.Slice.is_empty, Slice.length, he, nistGhash]
  simp only [core.slice.Slice.is_empty, hn, decide_false, bind_ok, Bool.false_eq_true, ite_false]
  simp only [hwTableValue, v8Table, Prod.mk.injEq] at ht
  have hs := gcm_ghash_v8_spec_generated t.token xi t input h hn hl ht.1 ht.2.1 ht.2.2
  apply WP.spec_mono hs
  intro r hr
  simp only [blockBE, hr, reverseBytesQuad32_involutive, List.map_map, Function.comp_def]

end rind.armv7
