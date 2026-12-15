module
public import RindIsa.Zero
@[expose] public section

/-! The range calls lifted by admin/drop-glue, in execution order.
Each call has exactly the memory effect proved by the two Zero.correct
theorems. The same certificate must match both release objects. -/

namespace Rind.Drop
open VG Rind.Zero

structure Glue where
  name : String
  size : Nat
  calls : List (Nat × Nat)

def cases : List Glue :=
  [⟨"private", 240, [(0, 240)]⟩,
   ⟨"secret", 67, [(0, 67)]⟩,
   ⟨"hmac", 160, [(0, 160)]⟩,
   ⟨"ed25519", 304, [(200, 104), (0, 200)]⟩]

def run (p : Addr) (m : Mem) (calls : List (Nat × Nat)) : Mem :=
  calls.foldl (fun acc c => wipe acc (p + BitVec.ofNat 64 c.1) c.2) m

/-- No callee can touch a neighbour, and no byte, including padding, is skipped. -/
def Covers (g : Glue) : Prop :=
  g.calls.all (fun c => c.1 + c.2 ≤ g.size) ∧
    ∀ i < g.size, g.calls.any (fun c => c.1 ≤ i && i < c.1 + c.2)

theorem covers : ∀ g ∈ cases, Covers g := by
  simp [cases, Covers, List.any_cons, List.all_cons, -List.any_eq_true, -List.all_eq_true]
  omega

-- The public field ends one byte early. The same checker must refuse it.
example : ¬ Covers ⟨"ed25519", 304, [(200, 103), (0, 200)]⟩ := by
  intro h
  have := h.2 303 (by decide)
  simp at this

theorem correct (g : Glue) (hg : g ∈ cases) (p : Addr) (m : Mem) :
    run p m g.calls = wipe m p g.size := by
  simp only [cases, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  all_goals funext a; simp [run, wipe]
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

end Rind.Drop
