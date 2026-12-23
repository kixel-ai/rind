module
public import Rind.CallDescProof
public import Rind.Aarch64.Aapcs64
public import Rind.Aarch64.Asm
public import Rind.Aarch64.SailCall
public import Rind.Aarch64.SailWitness
@[expose] public section

/-! Every description has a possible entry state and a possible result, and
every Sail call a machine loaded with its code in that state. A proof's own
register frame gives the rule's, and its Sail contract the constant time that
`AssemblyBoundary` asks of a call. -/

open VG VG.AArch64 ArmPilot ArmPilot.Routine rind.abi
open rind.aarch64.asm (S I)
namespace rind.aarch64.aapcs64

variable {α : Type} [Layout α] (d : CallDesc α)

/-- `imageOf` puts every symbol at address 0. -/
theorem entry_satisfiable : ∃ s, Entry d s ∧ s.vg.syms = fun _ => 0 := by
  obtain ⟨g, m, passed⟩ := d.passed_satisfiable
  exact ⟨{ x29 := 0, vg := { gpr := g, sp := BitVec.ofNat 64 d.stack, mem := m
                             rd := refs d.args g, wr := refMuts d.args g } }, ⟨passed, rfl, rfl⟩, rfl⟩

theorem possible {rust : Aeneas.Std.Result α} {code : Prog I} :
    (∃ s, (d.call rust code).entry s) ∧ ∀ s u, ∃ r, (d.call rust code).output s u r :=
  ⟨(entry_satisfiable d).imp fun _ => And.left, fun _ _ => d.returned_satisfiable _ _⟩

theorem sail_possible {rust : Aeneas.Std.Result α} {code : Prog I} {loads : Loads code} :
    (∃ s, (d.sail rust code loads).entry s ∧ ∃ im a, LoadedCode im code a.pc ∧ RindRelated s a ∧
      s.vg.syms = im.symbols) ∧ ∀ s u, ∃ r, (d.sail rust code loads).output s u r := by
  obtain ⟨s, entry, syms⟩ := entry_satisfiable d
  obtain ⟨⟨ws, rs⟩, emitted, plain⟩ := (Option.any_eq_true ..).mp loads
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at plain
  obtain ⟨rfl, fit⟩ := plain
  exact ⟨⟨s, entry, imageOf ws, machineOf s, imageOf_loaded emitted fit, machineOf_related s, syms⟩,
    fun _ _ => d.returned_satisfiable _ _⟩

variable {d} in
/-- The code may change every register its proof says it does. -/
theorem Frame.of {s u : S} {vs : List VReg} {gs : List Reg} (h : asm.Frame s u vs gs) (hg : ∀ r ∈ gs, r ∈ d.clobbers)
    (hv : ∀ r ∈ vs, r ∈ d.vectors) (low : ∀ r ∈ preservedV, r ∉ vs)
    (mem : Outside (d.owned s.vg.gpr s.vg.sp) s.vg.mem u.vg.mem) : Frame d s u where
  gpr r hr := h.gpr r fun m => hr (hg r m)
  v r hr := h.v r fun m => hr (hv r m)
  low r hr := by rw [h.v r (low r hr)]
  rest := Prod.ext h.sp (Prod.ext h.x29 (congrArg Prod.fst h.others))
  mem := mem

/-- The two runs may differ in what `Pre` quantifies, such as a key. -/
theorem _root_.ArmPilot.Routine.SailContract.constant_time {code : Prog I} {Pub : S → S → Prop} {β : Type}
    {Pre : β → S → Prop} {Post : β → S → S → Prop} (h : SailContract code Pub Pre Post) :
    SailCT code (fun s => ∃ x, Pre x s) Pub := by
  intro im a b s u loaded pc ⟨x, pre⟩ ⟨y, pre'⟩ pub rel rel' sym sym'
  obtain ⟨pcs, data, x, y, _, _, run, run', _, _, _, _, link, link', log, log'⟩ :=
    h.2 loaded pc pre pre' pub rel rel' sym sym'
  exact ⟨pcs, data, x, y, run, run', link.trans (rel.gpr .x30), link'.trans (rel'.gpr .x30), log, log'⟩

end rind.aarch64.aapcs64
