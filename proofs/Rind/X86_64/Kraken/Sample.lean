module
public import Rind.X86_64.Kraken.Grounded
public import Kraken.X64.Parser

/-!
# One block bound through every part of the contract

It names a static, moves the stack, shifts by CL and reads the static. Its
site puts the static at 64 and the linked text names it by label.
Broken texts of a loop over bytes and of a small caller show what the
checker refuses.
-/

@[expose] public section
namespace Rind.X86_64.Ground.Sample

def items : List Instr :=
  [.leaSym .r11 ⟨"k", 0⟩, .push .rax, .vg (.shiftCl .shl .rax), .pop .rax,
    .rip (.movdqa .xmm0) "k" [1, 2]]

def needs : Needs := { symbols := ["k"], statics := [("k", [1, 2])], stack := true }

theorem runs : (text (.block items)).runs needs [] (.block items) = true := by decide +kernel

/-- Its static, its text and its return. -/
def directives : List (Directive × Nat) :=
  [(.label "k", 0), (.word 8 (.int64 1), 8), (.word 8 (.int64 2), 8)] ++
    (text (.block items)).map (fun p => (p.directive, p.size)) ++ [(.instr (.regular .W64 .W64 .ret), 1)]

theorem fits : ∀ d ∈ directives, Fits d := by decide +kernel

/-- The static at 64 and the text after it, at 80. -/
@[implicit_reducible]
def layout : Kraken.WellFormedLayout (lay directives) := lay.layout 64 fits (by decide +kernel) (by decide +kernel)

theorem own {n p} (h : (text (.block items))[n]? = some p) : directives[3 + n]? = some (p.directive, p.size) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => cases h; rfl
  | n + 5 => cases h

def site : Site needs [] (text (.block items)) where
  program := lay directives
  layout := layout
  index := 3
  sits :=
    letI := layout
    { here := fun h => (lay.here (start := 64) fits (own h)).1
      size := fun h => (lay.here (start := 64) fits (own h)).2
      aligned := by
        have k : (addresses (lay directives) "k").toNat = 64 := by
          rw [← named (n := 0) rfl]; decide +kernel
        intro i size here m hm
        rcases here with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩⟩ <;> cases hm <;> rw [k] <;> rfl }
  library := fun _ h => nomatch h

/-- The code reaches its static by name, as Kraken's parser reads it. -/
example : site.program.drop 3 =
    [⸨dir| lea k(%rip), %r11 ⸩, ⸨dir| push %rax ⸩, ⸨dir| shl %cl, %rax ⸩, ⸨dir| pop %rax ⸩,
      ⸨dir| movdqa k(%rip), %xmm0 ⸩, ⸨dir| retq ⸩] := by decide +kernel

/-- Kraken runs it from any machine a source state describes. -/
example {Post : State → State → Prop} {s : State} {k : MachineData} (same : Matches s.vg k)
    (link : site.linkage.Holds k.dmem s)
    (proven : ∀ U, ∃ l t, VG.Exec isa (.block items) (fed s U) l t ∧ Post (fed s U) t) :
    ∃ U, Eventually (step1 site.program.toExecutable) (fun out => ∃ t, Post (fed s U) t ∧ Result k t 100 out) ⟨k, 80⟩ :=
  Text.correct runs site same link (leaf rfl) proven

/-- A displacement that reaches elsewhere is not a binding. -/
example : letI := site.program.toExecutable.labels
    ¬ Linked (span site.program 3) (offsetTo "k" 8) (site.linkage.addr "k") := by
  intro h
  have k := (offsetTo_linked (prog := site.program) (span site.program 3) "k" 8).symm.trans h
  simp at k

/-- Its shift keeps a proof over VG's traces from standing in for one over `observed`. -/
example : items.all quiet = false := rfl

/-! ## What the checker refuses of a text -/

/-- One byte from each of two slices, folded into RAX. -/
def step : VG.Prog isa := .block [
  .vg (.movzx8 .rcx { base := .rdi, disp := 0 }),
  .vg (.movzx8 .r8 { base := .rsi, disp := 0 }),
  .vg (.alu32 .xor .rcx (.reg .r8)), .vg (.alu32 .or .rax (.reg .rcx)),
  .vg (.alu .add .rdi (.imm 1)), .vg (.alu .add .rsi (.imm 1)),
  .vg (.alu .sub .rdx (.imm 1))]

/-- A comparison of slices, with the test at the entry and tail. -/
def bytes : VG.Prog isa :=
  let test : VG.Prog isa := .block [.vg (.alu .cmp .rdx (.imm 0))]
  .seq test (.ite (.vg .ne) (.loop (.seq step test) (.vg .ne)) (.block []))

/-- Whether the loop still runs with its text changed by `f`. -/
def survives (f : Text → Text) : Bool := (f (text bytes)).runs {} [] bytes

example : survives id = true := by decide +kernel

/-- Its exit taken when the count is not zero. -/
example : survives (·.map fun | .jcc _ to n => .jcc (.vg .e) to n | p => p) = false := by decide +kernel

/-- Its back edge enters at the test instead of the first step. -/
example : survives (·.map fun | .jcc c "h" n => .jcc c "t" n | p => p) = false := by
  decide +kernel

/-- A step left out, and one too many. -/
example : survives (·.eraseIdx 3) = false := by decide +kernel
example : survives (fun t => t.insertIdx 3 (t.getD 3 (.nop 1))) = false := by decide +kernel

/-- A step between its end and its return. -/
example : survives (fun t => t ++ [t.getD 2 (.nop 1)]) = false := by decide +kernel

/-! ## What it refuses of a call -/

def callee : VG.Prog isa := .block [.vg (.alu .add .rax (.imm 1)), .vg (.alu .add .rax (.imm 2))]

/-- It calls `f` twice, once behind a branch. -/
def caller : VG.Prog isa :=
  .seq (.call "f" callee) (.ite (.vg .e) (.call "f" callee) (.block [.vg (.alu .add .rax (.imm 3))]))

/-- Whether the caller still runs with its text changed by `f` and its library by `g`. -/
def calls (f : Text → Text) (g : Library → Library) (N : Needs := { stack := true }) : Bool :=
  (f (text caller)).runs N (g (library caller)) caller

example : calls id id = true := by decide +kernel
example : (text caller).links { stack := true } (library caller) = true := by decide +kernel

/-- One copy of the function serves both calls. -/
example : (library caller).map Prod.fst = ["f"] := by decide +kernel

/-- No such function, and a call of another name. -/
example : calls id (fun _ => []) = false := by decide +kernel
example : calls id (·.map fun F => ("g", F.2)) = false := by decide +kernel
example : calls (·.map fun | .call _ n => .call "g" n | p => p) (fun L => L ++ L.map fun F => ("g", F.2)) = false := by
  decide +kernel

/-- A function with a step left out, one too many, or another step. -/
example : calls id (·.map fun F => (F.1, F.2.drop 1)) = false := by decide +kernel
example : calls id (·.map fun F => (F.1, F.2 ++ F.2)) = false := by decide +kernel
example : calls id (·.map fun F => (F.1, F.2.reverse)) = false := by decide +kernel

/-- A stack the routine never said it needs. -/
example : calls id id {} = false := by decide +kernel

/-- Texts that share a label or a name cannot be linked together, and
`Kraken.WellFormedLayout` admits no program with a label twice. -/
example : (text bytes).links {} [("f", text bytes)] = false := by decide +kernel
example : (text caller).links {} [("f", text callee), ("f", text callee)] = false := by decide +kernel

end Rind.X86_64.Ground.Sample
