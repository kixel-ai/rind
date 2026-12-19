module
public import Rind.NistMixAdd
public import Rind.X86_64.MixAddRun
@[expose] public section

/-! The unequal-point theorem accepts arbitrary reduced coordinates. Apply
it at a different affine y with the same x, whose sum is infinity. The
two full executions have identical Z limbs by the checked core proof. -/

open Aeneas Aeneas.Std rind.spec
namespace rind.x86_64.mixAdd

theorem Seen.zero {w f jac} {p inv n : Nat} {m : Usize} {P Q : nist.Point}
    {a : Std.Array U64 m} {z : List U64}
    (seen : Seen w f jac ((a.val.take n).map (·.bv)) (z.map (·.bv)))
    (hc : ok w f) (hm : m.val = 2*n) (hn : 0 < n) (hi : 0 < inv) (hlt : inv < p)
    (hQ : some (inv * wordsNat (a.val.take n) % p, inv * wordsNat ((a.val.drop n).take n) % p) = Q)
    (he : P = Q ∨ P = nist.neg p Q)
    (run : ∀ (b : Std.Array U64 m) (R : nist.Point), b.val.take n = a.val.take n →
      wordsNat ((b.val.drop n).take n) < p →
      some (inv * wordsNat (b.val.take n) % p, inv * wordsNat ((b.val.drop n).take n) % p) = R →
      P ≠ R → nist.add p P R = none →
      ∃ z' : List U64, Seen w f jac ((b.val.take n).map (·.bv)) (z'.map (·.bv)) ∧ wordsNat z' = 0) :
    wordsNat z = 0 := by
  obtain ⟨b, R, hx, hy, hR, ne, sum⟩ := nist.different_y hm hn hi hlt a hQ he
  obtain ⟨z', seen', hz⟩ := run b R hx hy hR ne sum
  rw [hx] at seen'
  have e := congrArg (List.map (@BitVec.toNat 64)) (seen.unique seen' hc)
  simp only [List.map_map, Function.comp_def, U64.bv_toNat] at e
  rw [← hz]
  unfold wordsNat
  rw [e]

end rind.x86_64.mixAdd
