module
public import Rind.X86_64.Kraken.Call
public import Rind.X86_64.Kraken.Path

/-!
# A path writes only the memory its code may

`Path.functional` says where a path ends. Here every step of it also writes
only what `reach` allowed at its start, as `rind.x86_64.kraken.step` asks.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.abi (Buffer)
open rind.x86_64.kraken (Writes step)

variable {own : List Buffer}

/-- Each byte of `a` is one of `b`. -/
def Inside (a b : List VG.Region) : Prop := ∀ x, (∃ r ∈ a, r.Contains x 1) → ∃ r ∈ b, r.Contains x 1

/-- Each byte of `a` is one of the calling rule's buffers. -/
def Lent (a : List VG.Region) (own : List Buffer) : Prop := ∀ x, (∃ r ∈ a, r.Contains x 1) → ∃ b ∈ own, b.Has x

theorem Inside.lent {a b : List VG.Region} (x : Inside a b) (y : Lent b own) : Lent a own :=
  fun p h => y p (x p h)

theorem Inside.wr (s : State) : Inside s.vg.wr (reach s) := fun _ ⟨r, hr, c⟩ => ⟨r, wr_reach hr, c⟩

theorem Accesses.writes {rs post l e} (h : Accesses rs post l e) (sub : Lent rs own) : Writes own e := by
  induction h with
  | done => trivial
  | flag _ ih => exact ih
  | read _ _ ih => exact ih
  | write _ within _ ih => exact ⟨fun x lo hi => sub x (within x lo hi), ih⟩

theorem Transfers.writes {rs p e l post} (h : Transfers rs p e l post) (sub : Lent rs own) : Writes own e := by
  obtain ⟨_, rfl, h⟩ := h
  exact h.writes sub

/-! ## Register instructions write nothing -/

section Registers
variable [Kraken.Labels] (k : MachineData) (p : Std.Rco Int64)

theorem alu_writes (op : VG.X86_64.AluOp) (w : Width) (d : Gpr) (src : Input) :
    Writes own (run (alu op w d src) k p) := by
  cases src <;> cases op <;>
    simp only [run, alu, aluOp, Input.operand, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.set, Writes, implies_true]

theorem shift_writes (w : Width) (op : VG.X86_64.ShiftOp) (d : Gpr) (n : Nat) :
    Writes own (run (shift w op d n) k p) := by
  cases op <;>
    simp only [run, shift, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, Writes] <;>
    repeat' first | split | intro _ | trivial

theorem shiftCl_writes (op : VG.X86_64.VarShiftOp) (d : Gpr) : Writes own (run (shiftCl op d) k p) := by
  cases op <;>
    simp only [run, shiftCl, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, Writes] <;>
    repeat' first | split | intro _ | trivial

set_option maxHeartbeats 2000000 in
theorem registers_writes {i : Instr} {j} (tr : registers i = some j) : Writes own (run j.val k p) := by
  rcases Option.or_eq_some_iff.mp tr with tr | ⟨_, tr⟩
  all_goals
    first | unfold legacyRegisters at tr | unfold avxRegisters at tr
    split at tr
  all_goals try split at tr
  all_goals
    simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at tr
    try contradiction
    try obtain ⟨w, _, rfl⟩ := tr
    try subst j
    try trivial
  all_goals first
    | exact alu_writes k p _ _ _ _
    | exact shift_writes k p _ _ _ _
    | exact shiftCl_writes k p _ _
    | (simp only [run, Instr.interp, Operation.interp, Operand.interp, AvxOperation.interp, RegOrMem.interp, Reg.interp,
        MachineData.set, Writes]
       repeat' first | split | intro _ | trivial)

end Registers

variable [Kraken.Labels] {base : DataMem} {p : Std.Rco Int64} {j : _root_.Instr} {s t : State}
  {tr : List VG.Leak} {pc : Int64} {k : MachineData}

theorem Witness.writes {i} (w : Witness i j) (h : Matches s.vg k) (e : exec i s = some t) (p : Std.Rco Int64)
    (sub : Lent s.vg.wr own) : Writes own (run j k p) := by
  cases w with
  | register eq => exact registers_writes k p eq
  | memory form hs =>
    simp only [exec, Option.map_eq_some_iff] at e
    obtain ⟨_, e, rfl⟩ := e
    obtain ⟨_, _, access⟩ := form.access hs h e p
    exact access.writes sub
  | isaMemory form hs | extension form hs =>
    obtain ⟨_, _, access⟩ := form.access hs h e p
    exact access.writes sub

theorem Edge.writes (edge : Edge base p j s tr t pc) (keeps : Keeps s t) (d : Extends base k.dmem)
    (h : Matches s.vg k) (sub : Lent (reach s) own) : Writes own (run j k p) := by
  have after : Lent t.vg.wr own := (Inside.wr t).lent (Inside.lent keeps.reach sub)
  cases edge with
  | straight w e => exact w.writes h e p ((Inside.wr s).lent sub)
  | access _ step | update _ step => exact (step k d h).writes after
  | returns step => exact (step k d h).writes fun _ ⟨_, hr, _⟩ => nomatch hr
  | moves op =>
    cases op with
    | alu op v => exact alu_writes k p op .W64 .rsp (.imm v)
    | _ => trivial
  | branch | zero =>
    simp only [run, Instr.interp, Operation.interp, Writes]
    split <;> trivial
  | symbol | jump | nop => trivial

/-- One instruction of a program is one guarded step. -/
theorem guarded_of_run {prog : Program} [Kraken.WellFormedLayout prog] {n : Nat} {post : MachineState → Prop}
    (here : prog[n]? = some (.instr j)) (runs : letI := prog.toExecutable.labels; (run j k (span prog n)).All post)
    (writes : letI := prog.toExecutable.labels; Writes own (run j k (span prog n))) :
    Eventually (step prog.toExecutable own) post ⟨k, (span prog n).lower⟩ := by
  letI := prog.toExecutable.labels
  have next : prog.toExecutable.program[n]? = some ⟨.instr j, Kraken.Layout.size (p := prog) n⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, here, Option.map_some]
  have pos : 0 < Kraken.Layout.size (p := prog) n := by
    simp only [Kraken.Layout.size, here]
    exact Kraken.Layout.instrSize_pos (p := prog) n
  have one : Executable.step prog.toExecutable ⟨k, (span prog n).lower⟩ .done = run j k (span prog n) := by
    unfold Executable.step
    dsimp only [span]
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
      (Kraken.Program.directivesAtAddress_addrOf prog here pos)]
    simp [Directives.interp, Directive.interp, prog.toExecutable.addrOf_succ next, Nat.ne_of_gt pos, run]
  refine .step _ post ⟨?_, ?_⟩ fun _ => .done _
  · rw [step1, one]; exact runs
  · rw [one]; exact writes

omit [Kraken.Labels]

theorem Path.keeps {prog : Program} [Kraken.WellFormedLayout prog] {start}
    (path : Path base prog start s tr pc t) : Keeps s t := by
  induction path with
  | nil => exact .refl _
  | one _ _ keeps => exact keeps
  | seq _ _ left right => exact left.trans right

/-- Every step of a path writes only what its start may. -/
theorem Path.guarded {prog : Program} [Kraken.WellFormedLayout prog] {start} (path : Path base prog start s tr pc t)
    (d : Extends base k.dmem) (h : Matches s.vg k) (sub : Lent (reach s) own) :
    Eventually (step prog.toExecutable own) (Result k t pc) ⟨k, start⟩ := by
  induction path generalizing k with
  | nil => exact .done _ ⟨rfl, rfl, fun _ => id, h⟩
  | one atPC edge keeps =>
    letI := prog.toExecutable.labels
    exact guarded_of_run atPC (edge.step d h) (edge.writes keeps d h sub)
  | seq first _ left right =>
    refine eventually_trans _ _ _ _ (left d h sub) ?_
    rintro ⟨mid, _⟩ ⟨rfl, df, ext, rel⟩
    refine eventually_weaken _ _ _ _ ?_ (right (fun x hx => ext x (d x hx)) rel (Inside.lent first.keeps.reach sub))
    rintro out ⟨endPC, df', ext', rel'⟩
    exact ⟨endPC, df'.trans df, fun x hx => ext' x (ext x hx), rel'⟩

/-- info: 'Rind.X86_64.Ground.Path.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Path.guarded

end Rind.X86_64.Ground
