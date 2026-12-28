module
public import Rind.X86_64.Kraken.Balanced
public import Rind.X86_64.Kraken.Grounded
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Semantics

/-!
# A routine from its entry through its return

`Grounded` ends where a routine's own text does. Here Kraken goes on through
the return after it, to the caller's next instruction. `Text.runs` has the text
end there, for a routine as for each function it calls, and `Site.Returns` has
the program hold the `ret`. The caller's side is `Called`: the return address is
on top of the stack, where the routine may not write.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open VG (Region)

variable {N : Needs} {code : VG.Prog isa} {Pre : State → Prop} {Post : State → State → Prop}

/-- The call that entered `s` left `ra` on the stack, out of the routine's reach. -/
structure Called (s : State) (k : MachineData) (ra : Int64) : Prop where
  saved : s.vg.mem.readW (s.vg.gpr .rsp) 64 = ra.toBitVec
  mapped : Backed k.dmem (s.vg.gpr .rsp) 8
  apart : ∀ r ∈ reach s, Region.Disjoint ⟨s.vg.gpr .rsp, 8⟩ r

/-- The state a call from `s` that ends in `t` returns: `rsp` is back above the return address. -/
def popped (s t : State) : State := { t with vg := t.vg.setReg .rsp (s.vg.gpr .rsp + 8) }

/-- A routine's contract with its return, of the machine rather than of the source's model. -/
structure Returns (N : Needs) (code : VG.Prog isa) (Pre : State → Prop) (Post : State → State → Prop) : Prop
    extends Grounded N code Pre Post where
  balanced : ∀ {s l t}, Pre s → VG.Exec isa code s l t → t.vg.gpr .rsp = s.vg.gpr .rsp
  called : ∃ (S : Site N (library code) (text code)) (s : State) (k : MachineData) (ra : Int64),
    S.Returns ∧ Enters S code s k ∧ Called s k ra ∧ Pre s
  returns : ∀ (S : Site N (library code) (text code)), S.Returns → ∀ {s k ra}, Enters S code s k → Called s k ra →
    Pre s → Eventually (step1 S.program.toExecutable) (fun out => ∃ t, Post s t ∧ Result k (popped s t) ra out)
      ⟨k, S.start⟩

/-- From where the text ends, the return of a call from `s` goes back to `ra`. -/
theorem Called.back {s t : State} {k : MachineData} {ra : Int64} (c : Called s k ra) {lib : Library} {T : Text}
    {S : Site N lib T} (back : S.Returns) (sp : t.vg.gpr .rsp = s.vg.gpr .rsp)
    (mem : VG.Frame (reach s) s.vg.mem t.vg.mem) :
    Path k.dmem S.program S.stop t [.addr (s.vg.gpr .rsp), .addr ra.toBitVec] ra (popped s t) := by
  refine .one back.ret ?_ (Wrote.keeps (.still rfl) rfl)
  letI := S.program.toExecutable.labels
  have saved : t.vg.mem.readW (s.vg.gpr .rsp) 64 = ra.toBitVec :=
    (mem.readW (r := ⟨s.vg.gpr .rsp, 8⟩) (by simp [Region.Contains]) c.apart (by decide)).trans c.saved
  apply Edge.returns
  intro l ext h
  have b : Backed l.dmem (s.vg.gpr .rsp) 8 := ⟨c.mapped.bound, fun i hi => ext _ (c.mapped.mapped i hi)⟩
  have sp : l.regs.get64 .rsp = s.vg.gpr .rsp := (h.gpr .rsp).trans sp
  simp only [run, Instr.interp, Operation.interp, sp, MachineData.load, Width.bytes, h.bytes.load b, readBits]
  apply transfer (.inl rfl) b.bound
  have reg' := h.write .rsp (s.vg.gpr .rsp + 8)
  refine ⟨?_, rfl, fun _ => id, { reg' with }, h.bytes, h.regions⟩
  change Int64.ofBitVec (t.vg.mem.readW (s.vg.gpr .rsp) 64) = ra
  rw [saved, Int64.ofBitVec_toBitVec]

/-- The way of a whole call, on the unknowns the machine picks. -/
theorem Called.path {s : State} {k : MachineData} {ra : Int64} (c : Called s k ra) (g : Grounded N code Pre Post)
    (balanced : ∀ {s l t}, Pre s → VG.Exec isa code s l t → t.vg.gpr .rsp = s.vg.gpr .rsp)
    {lib : Library} {T : Text} {S : Site N lib T} (back : S.Returns) (h : Enters S code s k) (pre : Pre s)
    (d : Places S.linkage S.program code S.start S.stop) :
    ∃ U l m t, d.run (fed s U) l m t ∧ Post (fed s U) t ∧ Path k.dmem S.program S.start (fed s U)
      (m ++ [.addr (s.vg.gpr .rsp), .addr ra.toBitVec]) ra (popped s t) := by
  obtain ⟨U, l, m, t, run, post, sp⟩ := d.follows
    (Post := fun U t => Post (fed s U) t ∧ t.vg.gpr .rsp = s.vg.gpr .rsp) h.clear fun U =>
      have pre := g.blind.pre U pre
      have ⟨l, t, e, post⟩ := g.source _ pre
      ⟨l, t, e, post, balanced (s := fed s U) pre e⟩
  exact ⟨U, l, m, t, run, post,
    .seq (d.path (h.link.fed U) run) (c.back back sp (Exec.keeps (d.source run)).mem)⟩

/-- A routine's proof reaches its caller if it gives the stack pointer back,
because no instruction of its own moves it or because the contract says so, and
if some entry state keeps the caller's slot out of its reach. -/
theorem returns (checked : checks N code = true) (plain : N.statics = []) (blind : Blind Pre Post) {start : State}
    (starts : Starts Pre start) (clear : code.calls ≠ [] → Clear start)
    (slot : (start.vg.gpr .rsp).toNat + 8 ≤ 2 ^ 64 ∧ ∀ r ∈ reach start, Region.sep ⟨start.vg.gpr .rsp, 8⟩ r = true)
    (proven : ∀ s, Pre s → ∃ l t, VG.Exec isa code s l t ∧ Post s t)
    (balanced : code.all stays = true ∨ ∀ {s t}, Post s t → t.vg.gpr .rsp = s.vg.gpr .rsp) :
    Returns N code Pre Post := by
  have balanced {s l t} (pre : Pre s) (e : VG.Exec isa code s l t) : t.vg.gpr .rsp = s.vg.gpr .rsp :=
    balanced.elim (Exec.balanced · e) fun given => by
      obtain ⟨_, _, e', post⟩ := proven s pre
      exact (e.det e').2 ▸ given post
  have g := grounded checked plain blind starts clear proven
  refine ⟨g, balanced, ?_, fun S back s k ra h c pre => ?_⟩
  · -- The routine may not read its caller's slot, but the machine maps it.
    obtain ⟨k, same, mapped⟩ := machine_exists
      { start with vg := { start.vg with rd := ⟨start.vg.gpr .rsp, 8⟩ :: start.vg.rd } }
      (List.forall_mem_cons.mpr ⟨slot.1, starts.fits⟩)
    have inner : Matches start.vg k :=
      { same.toRelated with
        bytes := same.bytes
        regions := fun a n ⟨r, hr, c⟩ => same.regions a n ⟨r, .tail _ hr, c⟩ }
    obtain ⟨S, back, enters⟩ := enters_exists (Bool.and_eq_true_iff.mp checked).2 plain inner
      ⟨fun r hr => mapped.bytes r (.tail _ hr), fun r hr => mapped.fits r (.tail _ hr)⟩ clear
    exact ⟨S, start, k, .ofBitVec (start.vg.mem.readW (start.vg.gpr .rsp) 64), back, enters,
      ⟨(Int64.toBitVec_ofBitVec _).symm, same.regions _ _ ⟨_, .head _, by simp [Region.Contains]⟩,
        fun r hr => VG.Region.disjoint_of_sep (slot.2 r hr)⟩, starts.pre⟩
  · obtain ⟨d⟩ := Text.places g.runs S
    obtain ⟨U, _, _, _, _, post, path⟩ := c.path g balanced back h pre d
    exact eventually_weaken _ _ _ _ (fun _ ⟨pc, df, ext, same⟩ =>
      ⟨_, blind.post U post, pc, df, ext, same.fed _⟩) (path.functional (fun _ => id) (h.same.fed U))

/-- info: 'Rind.X86_64.Ground.returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returns

end Rind.X86_64.Ground
