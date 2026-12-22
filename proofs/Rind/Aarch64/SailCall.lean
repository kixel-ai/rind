module
public import Rind.Aarch64.RindPlacement
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.SailCallLayout
public import Rind.Aarch64.SailRun

/-!
# Calls to call-free functions on Arm's Sail model

A terminating RindIsa run of a placed function supplies the `SailRun` that
its ABI rule reads. `SailContract` states a whole routine's result and leakage
over those runs.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

variable {im : Image} {c : Prog isa} {a b : Machine} {s u v w : State} {t : List Leak}

/-- Two model runs with one trace are the machines' own word-by-word runs
from the loaded function through RET, with one list of fetched PCs and
one list of appended data addresses. -/
theorem LoadedCode.paired (h : LoadedCode im c a.pc) (fits : placed c) (ok : supportedCode c)
    (flat : callFree c) (run : Exec isa c s t v) (run' : Exec isa c u t w)
    (lr : v.vg.gpr .x30 = s.vg.gpr .x30) (lr' : w.vg.gpr .x30 = u.vg.gpr .x30) (pc : b.pc = a.pc)
    (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols)
    {P Q : State → Prop} (post : P v) (post' : Q w) : Paired im.Runs a b P Q := by
  have direct : LoadedCode im.direct c a.pc := ⟨h.plain, h.address⟩
  obtain ⟨_, layout, ret⟩ := direct.function fits
  have preserve : PreservesX30 c (fun q => q = s ∨ q = u) := by
    rintro q _ _ (rfl | rfl) e
    · rw [(e.det run).2]; exact lr
    · rw [(e.det run').2]; exact lr'
  obtain ⟨_, unique, go⟩ := (layout.lifted ok flat).returned preserve ret
  obtain ⟨_, _, _, path, rx, px, obs, log⟩ := go (.inl rfl) run rel sym rfl
  obtain ⟨_, _, _, path', ry, py, obs', log'⟩ := go (.inr rfl) run' rel' sym' pc
  obtain ⟨rfl, rfl, _⟩ := unique obs obs' (a := []) (b := []) rfl
  exact ⟨_, _, _, _, v, w, path.run, path'.run, rx, ry, post, post', px, py, log, log'⟩

theorem sailRun (fits : placed c) (ok : supportedCode c) (flat : callFree c)
    (run : Exec isa c s t v) (lr : v.vg.gpr .x30 = s.vg.gpr .x30) : SailRun c s t v := by
  intro im a h rel sym
  obtain ⟨pcs, _, x, _, _, _, path, _, rx, _, rfl, _, px, _⟩ :=
    h.paired fits ok flat run run lr lr rfl rel rel sym sym (P := (· = v)) (Q := (· = v)) rfl rfl
  exact ⟨pcs, x, path, rx, px.trans (rel.gpr .x30)⟩

/-- From every entry `Pre` admits, the loaded function's own runs reach
`Post`. Two such entries related by `Pub` fetch the same PCs and append the
same data addresses, each reaching its own `Post`. -/
def SailContract (c : Prog isa) (Pub : State → State → Prop) {α : Type} (Pre : α → State → Prop)
    (Post : α → State → State → Prop) : Prop :=
  (∀ x s, Pre x s → ∃ t v, SailRun c s t v ∧ Post x s v) ∧
  ∀ {im : Image} {a b : Machine} {x y s u}, LoadedCode im c a.pc → b.pc = a.pc → Pre x s → Pre y u →
    Pub s u → RindRelated s a → RindRelated u b → s.vg.syms = im.symbols → u.vg.syms = im.symbols →
    Paired im.Runs a b (Post x s) (Post y u)

/-- The model's total correctness, link register and leakage theorems give
the contract over the machine's own runs. -/
theorem sailContract {Pub : State → State → Prop} {α : Type} {Pre : α → State → Prop}
    {Post : α → State → State → Prop} (fits : placed c) (ok : supportedCode c) (flat : callFree c)
    (correct : ∀ x s, Pre x s → ∃ t v, Exec isa c s t v ∧ Post x s v)
    (link : ∀ x s v, Post x s v → v.vg.gpr .x30 = s.vg.gpr .x30)
    (leak : ConstantTime isa (fun _ => True) Pub c) : SailContract c Pub Pre Post := by
  constructor
  · intro x s pre
    obtain ⟨t, v, run, post⟩ := correct x s pre
    exact ⟨t, v, sailRun fits ok flat run (link _ _ _ post), post⟩
  · intro im a b x y s u loaded pc pre pre' pub rel rel' sym sym'
    obtain ⟨_, _, run, post⟩ := correct x s pre
    obtain ⟨_, _, run', post'⟩ := correct y u pre'
    obtain rfl := leak _ _ _ _ _ _ trivial trivial pub run run'
    exact loaded.paired fits ok flat run run' (link _ _ _ post) (link _ _ _ post') pc rel rel' sym sym' post post'

end ArmPilot.Routine
