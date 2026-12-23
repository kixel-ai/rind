module
public import Rind.X86_64.Kraken.Routine

/-!
# One block bound through every part of the contract

It names a static, moves the stack, shifts by CL and reads the static, which
the linker put at 64. The same text placed against another address has no
binding.
-/

@[expose] public section
namespace Rind.X86_64.Ground.Sample

def items : List Instr :=
  [.leaSym .r11 ⟨"k", 0⟩, .push .rax, .vg (.shiftCl .shl .rax), .pop .rax,
    .rip (.movdqa .xmm0) "k" [1, 2]]

def text : Program :=
  [.instr (.regular .W64 .W64 (.lea (g .r11) (rip 57))),
    .instr (.regular .W64 .W64 (.push (.reg (g .rax)))),
    .instr (shiftCl .shl .rax),
    .instr (.regular .W64 .W64 (.pop (.reg (g .rax)))),
    .instr (movdqaRip.ast .xmm0 44)]

instance : Kraken.WellFormedLayout text where
  start := 0
  instrSize n := match n with
    | 0 => 7
    | 2 => 3
    | 4 => 8
    | _ => 1
  instrSize_pos n := by split <;> decide
  no_overflow := by decide
  unique_labels := by decide

def link : Linkage where
  addr _ := 64
  symbols := ["k"]
  statics := [("k", [1, 2])]
  stack := true

theorem block : Block link text 0 items 20 :=
  .cons (n := 0) (.symbol (offset := 57) rfl rfl (.head _) (by unfold Linked; decide +kernel)) rfl <|
  .cons (n := 1) (.stack rfl rfl) rfl <|
  .cons (n := 2) (.plain rfl) rfl <|
  .cons (n := 3) (.stack rfl rfl) rfl <|
  .cons (n := 4) (.static (offset := 44) rfl (.head _) (by unfold Linked; decide +kernel) rfl) rfl .nil

/-- A displacement that reaches elsewhere is not a binding. -/
example : ¬ Linked (span text 0) 57 80 := by unfold Linked; decide +kernel

/-- Its shift keeps a proof over VG's traces from standing in for one over `observed`. -/
example : items.all quiet = false := rfl

end Rind.X86_64.Ground.Sample
