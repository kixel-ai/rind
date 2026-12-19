module
public import Rind.Aarch64.GhashPmull
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

namespace rind.aarch64
open rind.aarch64.aes

local notation "P" => Polynomial (ZMod 2)

/-- A GHASH table for H on either backend. NEON stores one twisted key,
whereas PMULL also stores its powers. -/
def GhashFor (H : P) : low.aarch64.ghash.GhashTable → Prop
  | .Pmull t => pmull.TableFor H t
  | .Neon h => toPoly h = H

private theorem neon_fold (h x : Quad32) (xs : List Quad32) :
    toPoly (low.aarch64.ghash_neon_armv8.ghash h x xs) =
      ghashPoly (toPoly h) (toPoly x) (xs.map toPoly) := by
  rw [← rind.s2n.toPoly_nistGhash]
  cases xs <;> rfl

/-- The whole-block call and the optional zero-padded tail implement a
single GHASH on the padded input, including an empty input. -/
theorem add_dispatch (H : P) (hH : Small H) (t : low.aarch64.ghash.GhashTable) (ht : GhashFor H t)
    (x : Quad32) (bytes : Slice U8) :
    ∃ y, low.aarch64.ghash.Ghash.add ⟨t, x⟩ bytes = ok ⟨t, y⟩ ∧
      toPoly y = ghashPoly H (toPoly x) ((padBlocks bytes.val).map toPoly) := by
  cases t with
  | Pmull t => exact pmull.ghash_add_spec H hH t ht x bytes
  | Neon h =>
    change toPoly h = H at ht
    subst H
    have hbv : ∀ v : BitVec 128, (⟨v⟩ : Std.U128).bv = v := fun _ => rfl
    simp only [low.aarch64.ghash.Ghash.add, low.aarch64.ghash.Ghash.state, low.aarch64.ghash.to_u128,
      low.aarch64.ghash.neon_add, low.aarch64.ghash.Ghash.set_state, low.aarch64.ghash.from_u128, lift, bind_ok,
      ok.injEq, low.aarch64.ghash.Ghash.mk.injEq, true_and, exists_eq_left', from_be_blockBE, blockBE_to_be, hbv]
    by_cases e : chunksRest 16 bytes.val = [] <;>
      simp only [padBlocks, e, ↓reduceIte, List.append_nil, neon_fold, List.map_append, ghashPoly_append]

end rind.aarch64
