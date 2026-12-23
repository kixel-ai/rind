module
public import Rind.X86_64.Kraken.Grounded
public import RindIsa.X86_64.Compare

/-!
# One block bound through every part of the contract

It names a static, moves the stack, shifts by CL and reads the static. Its
site puts the static at 64, so the linked text holds the displacements 57
and 44. Broken texts of the byte comparison show what the checker refuses.
-/

@[expose] public section
namespace Rind.X86_64.Ground.Sample

def items : List Instr :=
  [.leaSym .r11 ⟨"k", 0⟩, .push .rax, .vg (.shiftCl .shl .rax), .pop .rax,
    .rip (.movdqa .xmm0) "k" [1, 2]]

def needs : Needs := { symbols := ["k"], statics := [("k", [1, 2])], stack := true }

theorem runs : (text (.block items)).runs needs (.block items) = true := by decide +kernel

/-- The text at 0 beside its static at 64. -/
def site : Site needs (text (.block items)) where
  start := 0
  addr _ := 64
  sound := by decide +kernel
  near n i size here a ha := by
    match n with
    | 0 | 4 => cases here; cases ha; decide +kernel
    | 1 | 2 | 3 => cases here; cases ha
    | n + 5 => cases here
  aligned i size here a ha := by
    rcases here with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩ <;> cases ha <;> rfl

/-- The program the linker writes there. -/
example : site.program =
    [.instr (.regular .W64 .W64 (.lea (g .r11) (rip 57))),
      .instr (.regular .W64 .W64 (.push (.reg (g .rax)))),
      .instr (shiftCl .shl .rax),
      .instr (.regular .W64 .W64 (.pop (.reg (g .rax)))),
      .instr (movdqaRip.ast .xmm0 44)] := by decide +kernel

/-- Kraken runs it from any machine a source state describes. -/
example {s t : State} {l : List VG.Leak} {k : MachineData} (same : Matches s.vg k)
    (link : site.linkage.Holds k.dmem s) (calm : ∀ n, s.vg.unknowns n = 0)
    (e : VG.Exec isa (.block items) s l t) :
    Eventually (step1 site.program.toExecutable) (Result k t 20) ⟨k, 0⟩ :=
  Text.correct runs site same link rfl (.inr calm) e

/-- A displacement that reaches elsewhere is not a binding. -/
example : ¬ Linked (span site.program 0) 57 80 := by unfold Linked; decide +kernel

/-- Its shift keeps a proof over VG's traces from standing in for one over `observed`. -/
example : items.all quiet = false := rfl

/-- Whether the byte comparison still runs with its text changed by `f`. -/
def survives (f : Text → Text) : Bool := (f (text Compare.bytes)).runs {} Compare.bytes

example : survives id = true := by decide +kernel

/-- Its exit taken when the count is not zero. -/
example : survives (·.map fun | .jcc _ to n => .jcc (.vg .ne) to n | p => p) = false := by decide +kernel

/-- Its back edge past the test at its head. -/
example : survives (fun t => t.set 0 (t.getD 1 (.nop 1)) |>.set 1 (t.getD 0 (.nop 1))) = false := by
  decide +kernel

/-- A step left out, and one too many. -/
example : survives (·.eraseIdx 3) = false := by decide +kernel
example : survives (fun t => t.insertIdx 3 (t.getD 3 (.nop 1))) = false := by decide +kernel

/-- A label that two places carry. -/
example : survives (fun t => t ++ t.take 1) = false := by decide +kernel

end Rind.X86_64.Ground.Sample
