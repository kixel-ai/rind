module

public import VerifiedGarbage.Impl.P256.VerifyDouble
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.OptimizeOk
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
public import VerifiedGarbage.Proof.Weierstrass.Jac
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacWindowDouble
import VerifiedGarbage.Proof.Weierstrass.JacMul

/-! # The doubling of P-256 verification's exceptional additions, whose products are calls -/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Forward
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont VG.Proof.Mont.AArch64 Spec.Weierstrass

/-- The doubling computes `dblJMul`. -/
theorem field_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m]
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hAl : Aligned M Sl) (hnc : Mont.callOf M = none)
    (hm : UnitMod m (2^(64*M.n))) {S : RcbSlots} {p o : Pt} (hA : RcbApart S p p o)
    (hSl : ∀ x∈rcbW S o ++ rcbR S p p,Sl x)
    {V : List Nat} {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s)
    (hV : ∀ x∈rcbR S p p,x∈V) :
    WP isa (VG.Impl.P256.VerifyDouble.double M S p o) s fun t =>
      ProgKeep M base (rcbW S o) s t ∧
      Inv M base size m Sl ([o.x,o.y,o.z]++V) (runOps (dblJMul S p o) E) t := by
  rw [VG.Impl.P256.VerifyDouble.double, show dblJMul S p o=ofN (dblJChoiceN true) S p p o from dblJChoice_eq true S p o]
  exact WP.mono (ofN_progs_ok (fun ops {_ _ _} hI hS hLo hR => fprogL_ok (by decide) hL hAl hm ops hI hS hLo hR)
    (dblJChoiceN_ok true) hA hSl (.inl hnc) hI hV) fun _ ⟨hk,hi,_⟩ => ⟨hk,hi⟩

theorem double_ok {M : Mod} {base : Addr} {size : Nat} {C : Curve}
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hAl : Aligned M Sl) (hnc : Mont.callOf M = none)
    (hm : UnitMod C.p (2^(64*M.n))) (hC : Law C) (ha : AM3 C)
    {S : RcbSlots} {p o : Pt} (hA : RcbApart S p p o)
    (hSl : ∀ x ∈ rcbW S o ++ rcbR S p p, Sl x)
    {V : List Nat} {E : Nat → Fe C} {s : State} (hI : Inv M base size C.p Sl V E s)
    (hV : ∀ x ∈ rcbR S p p, x ∈ V) {P : Point C}
    (hP : onCurve C P = true) (hJ : InvJ C (E p.x) (E p.y) (E p.z) P) :
    WP isa (VG.Impl.P256.VerifyDouble.double M S p o) s fun t =>
      ProgKeep M base (rcbW S o) s t ∧
      Inv M base size C.p Sl ([o.x,o.y,o.z]++V) (runOps (dblJMul S p o) E) t ∧
      InvJ C (runOps (dblJMul S p o) E o.x) (runOps (dblJMul S p o) E o.y)
        (runOps (dblJMul S p o) E o.z) (Spec.Weierstrass.add P P) := by
  obtain ⟨_, _, _, _, _, hj⟩ := jacDouble_ok hL hAl hm hC ha hA hSl (.inl hnc) hI hV hP hJ
  exact WP.mono (field_ok hL hAl hnc hm hA hSl hI hV) fun _ ⟨hk,hi⟩ => ⟨hk,hi,hj⟩

end VG.Proof.Weierstrass.AArch64.Forward
