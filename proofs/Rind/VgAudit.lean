module
public import VerifiedGarbage.TCB.Registration

/-!
The registration supplies the implementation, its contract and every proof
argument (including instances such as X25519's DivstepInv). Look up the
emitted name in that target's actual list before projecting the proof.
-/

public section
namespace rind.vg

variable {target : VG.Target}

def Registered (artifacts : List (VG.Artifact target)) (name : String) : Prop :=
  ∃ a ∈ artifacts, a.name = name ∧
    VG.VerifiedScrubbed target a.code a.contract (a.api.sig.retBits target.abi.ptrBits)

theorem registered (artifacts : List (VG.Artifact target)) (name : String)
    (found : (artifacts.find? (·.name == name)).isSome) : Registered artifacts name := by
  obtain ⟨a, h⟩ := Option.isSome_iff_exists.mp found
  have named := List.find?_some h
  exact ⟨a, List.mem_of_find?_eq_some h, eq_of_beq named, a.verified⟩

end rind.vg
