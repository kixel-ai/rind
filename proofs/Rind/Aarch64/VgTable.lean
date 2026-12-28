module
public import Rind.Aarch64.Aapcs64
@[expose] public section

namespace rind.aarch64

/-- A table's room, from how many words it holds. -/
theorem table_near {d : List aapcs64.Static} {s : String} {ws : List (BitVec 64)} {a : ℕ+} {stack : Nat}
    (table : d = [⟨s, ws.flatMap BitVec.toLEBytes, a⟩]) (fits : stack + (8 * ws.length + (a - 1)) ≤ 2 ^ 31) :
    d = [] ∨ stack + (d.map (·.arg.room)).sum ≤ 2 ^ 31 := by
  have len : (ws.flatMap BitVec.toLEBytes).length = 8 * ws.length := by
    clear table fits
    induction ws with
    | nil => rfl
    | cons w ws ih => simp_all [BitVec.toLEBytes]; omega
  subst table
  refine .inr ?_
  rwa [← len] at fits

end rind.aarch64
