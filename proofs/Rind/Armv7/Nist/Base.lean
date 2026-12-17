module
public import Rind.Armv7.Nist.Generator
public import Rind.Armv7.Nist.Invert
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.armv7.nist
open low.generic.limb32

private theorem affine (a : XYZ) (hc : p256OnCurve a.point) :
    p256AffineZ ((a.x * a.z⁻¹ ^ 2).val, (a.y * (a.z⁻¹ ^ 2 * a.z⁻¹)).val) a.point := by
  by_cases hz : a.z = 0
  · simp [rind.spec.nist.Jacobian.point, hz, p256AffineZ]
  rw [rind.spec.nist.Jacobian.point, ite_eq_right hz] at hc ⊢
  rw [p256AffineZ, ← pow_succ, inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]
  split
  · rename_i h
    simp only at h
    rw [h.1, h.2] at hc
    simp [p256OnCurve, rind.spec.nist.OnCurve, p256, b256] at hc
  · simp [Nat.mod_eq_of_lt (ZMod.val_lt _)]

theorem p256_scalarmulbase_spec (out : AffineWords) (k : Words) (t : Table)
    (ht : p256Tabulates p256G t) (hk : wordsNat k.val < n256) :
    p256.p256_scalarmulbase out k t ⦃ r => p256AffineZ (pairNat r.val) (p256Pow p256G (wordsNat k.val)) ⦄ := by
  unfold p256.p256_scalarmulbase
  step as ⟨u, hu⟩
  rw [Nat.mod_eq_of_lt hk] at hu
  simp only [lift, bind_ok, core.slice.Slice.iter]
  step as ⟨it, hi, hj⟩
  step with generator_loop t ht it u (hu ▸ hk) (by simp [hi]) (by simp [hi, hj]) (by simp [hj]) as ⟨p, hp⟩
  obtain ⟨a, ha, hp⟩ := hp
  rw [hu] at hp
  have hc : p256OnCurve a.point := by rw [hp]; exact p256Laws.zpow_onCurve _ p256OnCurve_G (wordsNat k.val)
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  obtain ⟨ex, ey, ez⟩ := ha
  rw [← getElem!_pos] at hx hy hz
  rw [← hx] at ex
  rw [← hy] at ey
  rw [← hz] at ez
  step with fe_invert_spec ez as ⟨zi, ezi⟩
  step with fe_sqr ezi as ⟨z2, ez2⟩
  step with fe_mul ex ez2 as ⟨xx, exx⟩
  step with fe_mul ez2 ezi as ⟨z3, ez3⟩
  step with fe_mul ey ez3 as ⟨yy, eyy⟩
  have hx' := exx.bound
  have hy' := eyy.bound
  step*
  rw [s4_post2, s6_post, s1_post2, s3_post, Array.val_to_slice, Array.val_to_slice]
  have hl : a2.val.length = 4 := a2.property
  have hr : a4.val.length = 4 := a4.property
  have ho : out.val.length = 8 := out.property
  rw [← hp]
  suffices h : pairNat ((out.val.setSlice! 0 a2.val).setSlice! 4 a4.val) = (wordsNat a2.val, wordsNat a4.val) by
    rw [h, a2_post, a4_post, a1_post, a3_post, exx.decoded pInv, eyy.decoded pInv]
    exact affine a hc
  generalize a2.val = xs at hl ⊢
  generalize a4.val = ys at hr ⊢
  generalize out.val = os at ho ⊢
  match xs, hl, ys, hr, os, ho with
  | [_,_,_,_], _, [_,_,_,_], _, [_,_,_,_,_,_,_,_], _ => rfl

end rind.armv7.nist
