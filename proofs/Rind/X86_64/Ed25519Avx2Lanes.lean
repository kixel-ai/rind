module
public import Rind.X86_64.Funs
public import Rind.X86_64.Ed25519Avx2Vec
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

/-!
# The AVX2 multiplication's lane-wise field operations

`low::x86_64::edwards25519_msm_avx2`'s `Fe4` holds four field elements in
five vectors. Its `add`, `blend`, and `shuffle` loop over the five, applying
one intrinsic to each; these prove each returns the five vectors that
intrinsic gives, as `Rind.X86_64.Ed25519Avx2Vec` models it.
-/

namespace rind.x86_64

namespace Avx2Lanes

open low.x86_64.edwards25519_msm_avx2 Avx2Vec

/-- A loop over vectors `start` to 4 of `out` that replaces each with `f` of
it and the same vector of `other`. -/
def mapped (f : BitVec 256 → BitVec 256 → BitVec 256) (out other : Std.Array (BitVec 256) 5#usize)
    (lo hi j : Nat) : BitVec 256 :=
  if lo ≤ j ∧ j < hi then f out.val[j]! other.val[j]! else out.val[j]!

theorem mapped_succ (f : BitVec 256 → BitVec 256 → BitVec 256) (out other : Std.Array (BitVec 256) 5#usize)
    (cur : Std.Array (BitVec 256) 5#usize) (lo k : Nat) (hlo : lo ≤ k) (hk : k < 5)
    (h : ∀ j < 5, cur.val[j]! = mapped f out other lo k j) :
    ∀ j < 5, (cur.val.set k (f cur.val[k]! other.val[k]!))[j]! = mapped f out other lo (k + 1) j := by
  intro j hj
  have hlen : cur.val.length = 5 := cur.property
  have hset : (cur.val.set k (f cur.val[k]! other.val[k]!))[j]! =
      if k = j then f cur.val[k]! other.val[k]! else cur.val[j]! := by
    simp only [getElem!_def, List.getElem?_set, hlen]
    split_ifs <;> simp_all
  rw [hset]
  by_cases hjk : k = j
  · subst hjk
    simp only [↓reduceIte]
    rw [h k hk]
    simp [mapped, hlo]
  · simp only [hjk, ↓reduceIte]
    rw [h j hj]
    simp only [mapped]
    congr 1
    apply propext
    omega

/-- `_mm256_add_epi32`'s lanes. -/

theorem add_loop_spec (it : core.ops.range.Range Usize) (other out : Std.Array (BitVec 256) 5#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    Fe4.add_loop it other out ⦃ r => ∀ j < 5, r.val[j]! = mapped add32 out other it.start.val 5 j ⦄ := by
  unfold Fe4.add_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧ x.2.1 = other ∧
      ∀ j < 5, x.2.2.val[j]! = mapped add32 out other it.start.val x.1.start.val j)
  · rintro ⟨it1, other1, out1⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    subst h3
    unfold Fe4.add_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [core.core_arch.x86.avx2._mm256_add_epi32]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst, a_post, mi_post, mi1_post]
      intro j hj
      rw [← mapped_succ add32 out other1 out1 it.start.val it1.start.val h0 hk h4 j hj]
      have hl1 : out1.val.length = 5 := out1.property
      have hl2 : other1.val.length = 5 := other1.property
      simp only [Std.Array.set_val_eq, add32, ← getElem!_pos out1.val it1.start.val (by omega),
        ← getElem!_pos other1.val it1.start.val (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
  · exact ⟨le_refl _, hle, hend, rfl, fun j hj => by simp [mapped]⟩

/-- `_mm256_blend_epi32::<LANES>`'s lanes. -/
theorem blend_loop_spec (LANES : Std.I32) (it : core.ops.range.Range Usize) (other out : Std.Array (BitVec 256) 5#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    Fe4.blend_loop LANES it other out ⦃ r => ∀ j < 5, r.val[j]! = mapped (blend32 LANES) out other it.start.val 5 j ⦄ := by
  unfold Fe4.blend_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧ x.2.1 = other ∧
      ∀ j < 5, x.2.2.val[j]! = mapped (blend32 LANES) out other it.start.val x.1.start.val j)
  · rintro ⟨it1, other1, out1⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    subst h3
    unfold Fe4.blend_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [core.core_arch.x86.avx2._mm256_blend_epi32]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst, a_post, mi_post, mi1_post]
      intro j hj
      rw [← mapped_succ (blend32 LANES) out other1 out1 it.start.val it1.start.val h0 hk h4 j hj]
      have hl1 : out1.val.length = 5 := out1.property
      have hl2 : other1.val.length = 5 := other1.property
      simp only [Std.Array.set_val_eq, blend32, ← getElem!_pos out1.val it1.start.val (by omega),
        ← getElem!_pos other1.val it1.start.val (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
  · exact ⟨le_refl _, hle, hend, rfl, fun j hj => by simp [mapped]⟩

/-- `_mm256_permutevar8x32_epi32`'s lanes, by `c`. -/
theorem shuffle_loop_spec (c : BitVec 256) (it : core.ops.range.Range Usize) (out : Std.Array (BitVec 256) 5#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    Fe4.shuffle_loop it c out ⦃ r => ∀ j < 5, r.val[j]! = mapped (fun x _ => perm32 x c) out out it.start.val 5 j ⦄ := by
  unfold Fe4.shuffle_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧
      ∀ j < 5, x.2.val[j]! = mapped (fun x _ => perm32 x c) out out it.start.val x.1.start.val j)
  · rintro ⟨it1, out1⟩ ⟨h0, h1, h2, h4⟩
    simp only at h0 h1 h2 h4 ⊢
    unfold Fe4.shuffle_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [core.core_arch.x86.avx2._mm256_permutevar8x32_epi32]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst, a_post, mi_post]
      intro j hj
      rw [← mapped_succ (fun x _ => perm32 x c) out out out1 it.start.val it1.start.val h0 hk h4 j hj]
      have hl1 : out1.val.length = 5 := out1.property
      simp only [Std.Array.set_val_eq, perm32, ← getElem!_pos out1.val it1.start.val (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
  · exact ⟨le_refl _, hle, hend, fun j hj => by simp [mapped]⟩

/-! ## The operations -/

@[step]
theorem add_spec (x y : Fe4) :
    Fe4.add x y ⦃ r => ∀ j < 5, r.val[j]! = add32 x.val[j]! y.val[j]! ⦄ := by
  unfold Fe4.add
  have h := add_loop_spec ⟨0#usize, 5#usize⟩ y x (by simp) (by simp)
  simp only [Std.bind_pure]
  apply WP.spec_mono h
  intro r hr j hj
  rw [hr j hj]
  simp [mapped, hj]

@[step]
theorem blend_spec (LANES : Std.I32) (x y : Fe4) :
    Fe4.blend LANES x y ⦃ r => ∀ j < 5, r.val[j]! = blend32 LANES x.val[j]! y.val[j]! ⦄ := by
  unfold Fe4.blend
  have h := blend_loop_spec LANES ⟨0#usize, 5#usize⟩ y x (by simp) (by simp)
  simp only [Std.bind_pure]
  apply WP.spec_mono h
  intro r hr j hj
  rw [hr j hj]
  simp [mapped, hj]

end Avx2Lanes
