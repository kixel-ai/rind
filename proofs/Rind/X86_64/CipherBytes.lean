module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

namespace rind.x86_64

/-- A byte array's bytes. -/
abbrev bvs (l : List U8) : List (BitVec 8) := l.map (·.bv)

theorem bvs_inj (x y : List U8) : bvs x = bvs y ↔ x = y := by
  constructor
  · intro h
    exact List.map_injective_iff.mpr (fun a b hab => by cases a; cases b; simp_all) h
  · intro h; rw [h]

theorem bvs_length (x : List U8) : (bvs x).length = x.length := by simp [bvs]

end rind.x86_64
