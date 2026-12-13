module
public import Rind.HypothesisWitness
public import Rind.X86_64.HashToCurve
@[expose] public section

open Aeneas Aeneas.Std Result rind.x86_64.nist
namespace rind.x86_64.witness

private abbrev F := ZMod 7
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def field : mid.hash_to_curve.Curve F where
  L := ok 1#usize
  ZERO := ok 0
  ONE := ok 1
  A := ok 1
  B := ok 0
  Z := ok (-1)
  SQRT_MINUS_Z := ok 1
  coremarkerCopyInst := ⟨{ clone := ok }⟩
  from_wide _ := ok 0
  mul a b := ok (a * b)
  sqr a := ok (a ^ 2)
  add a b := ok (a + b)
  neg a := ok (-a)
  pow_c1 a := ok (a ^ ((7 - 3) / 4 : Nat))
  sgn0 a := ok ⟨BitVec.ofNat 8 (a.val % 2)⟩
  ct_eq a b := ok (decide (a = b))
  select a b c := ok (if c then b else a)
  add_points a _ := ok a
  double_point a := ok a

private theorem modelsField : SwuField field 7 id 1 0 (-1) 1 :=
  ⟨⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩,
    rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem swuSqrtRatio : hypotheses_of% sqrt_ratio_spec :=
  ⟨F, field, 7, inferInstance, by decide, id, -1, 1, by decide, modelsField.toSqrtRatioField,
    0, 1, by decide, trivial⟩

theorem swuMap : hypotheses_of% map_to_curve_spec :=
  ⟨F, field, 7, inferInstance, by decide, id, 1, 0, -1, 1, by decide, by decide, by decide,
    ⟨0, by simp [rind.spec.swu.g]⟩, modelsField, 0, trivial⟩

theorem swuSum : hypotheses_of% sum_spec :=
  ⟨F, field, 7, inferInstance, id, 1, 0, -1, 1, modelsField, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1,
    by decide, by decide, rfl, rfl, trivial⟩

theorem swuAffine : hypotheses_of% affine_or_small_order_spec :=
  ⟨F, Unit, Unit, field, ⟨fun _ _ => ok ()⟩, (), 7, inferInstance, id, 1, 0, -1, 1, modelsField,
    0, 0, 1, trivial⟩

end rind.x86_64.witness
