module
public import Rind.X86_64.Kraken.Routine
public import Rind.X86_64.Kraken.Table
public import Foundations.Isa.Observer

@[expose] public section
namespace Rind.X86_64.Ground
open X86Observer

def event : VG.Leak → Event
  | .addr a => .word a
  | .branch b => .branch b

/-- Even an aliasing destination must not hide the source from the observer. -/
theorem popcnt_sources [Kraken.Labels] (k : MachineData) (p : Std.Rco Int64) :
    let i := _root_.Instr.regular .W64 .W64 (.popcnt .rax (.reg .rax))
    let a := k.setReg .rax 1
    let b := k.setReg .rax 2
    (a.regs.get Reg.rax).cpop = (b.regs.get Reg.rax).cpop ∧
      before a p i ≠ before b p i := by
  refine ⟨?_, by intro h; cases h⟩
  change (1#64).cpop = (2#64).cpop
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- For every translated register instruction the only observations are
exactly those in the model, for every Kraken choice of undefined bits. -/
theorem observations [Kraken.Labels] {i : Instr} {j} (tr : registers i = some j)
    {s : State} {k : MachineData} (h : Related s.vg k) (p : Std.Rco Int64)
    (post : List Event → MachineState → Prop) :
    observe j.val k p post ↔
    (j.val.interp k p (fun a => .done ⟨a, p.upper⟩) (fun pc a => .done ⟨a, pc⟩)).All
      (post ((addrs i s).map .word)) := by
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
    try rfl
  all_goals
    first
    | simp only [observe, before, all, Instr.interp, Operation.interp, Kraken.Effects.All,
        RegOrMem.interp, Reg.interp] <;> (repeat' split) <;> rfl
    | rename_i op _ _ _; cases op <;> rfl
    | rename_i op _ _ _
      cases op <;> simp only [observe, shift, before, Instr.interp, Operation.interp,
        RegOrMem.interp, all, Kraken.Effects.All] <;> (repeat' split) <;> rfl
    | rw [prefetch_address h _ _ w.property p]; rfl
    | simp only [observe, before, all, Instr.interp, Operation.interp, Kraken.Effects.All,
        RegOrMem.interp, h.read64, BitVec.zeroExtend, BitVec.setWidth_eq]
      rfl

private theorem observedTransfer {e a p P} (t : Transfer p e a P)
    (post : List Event → MachineState → Prop) :
    all post e ↔ e.All (post [.word a]) := by
  obtain ⟨span, tail, start, finish, access⟩ := t
  have quiet {f} (ok : Finish P f) (Q : List Event → MachineState → Prop) :
      all Q f ↔ f.All (Q []) := by
    induction ok with
    | done => rfl
    | flag _ ih => exact forall_congr' ih
  rcases access with rfl | rfl <;>
    simp only [all, Kraken.Effects.All, start, quiet finish] <;>
    rw [show BitVec.ofNat 64 a.toFin.castSucc.val = a from
      BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt a.isLt)]

private theorem all_congr {e : Effects} {R P Q : MachineState → Prop} (h : e.All R)
    (f : ∀ a, R a → (P a ↔ Q a)) : e.All P ↔ e.All Q := by
  induction e <;> simp only [Kraken.Effects.All] at * <;> first
    | exact f _ h
    | exact h.elim
    | rename_i ih; exact forall_congr' fun v => ih v (h v)
    | rename_i ih; exact ih () h

/-- Kraken's effects for a transfer reach at least one outcome. -/
private theorem Transfer.outcome {p e a P} (t : Transfer p e a P) {Q : MachineState → Prop}
    (h : e.All Q) : ∃ out, P out ∧ Q out := by
  obtain ⟨_, tail, _, finish, rfl | rfl⟩ := t <;>
  · simp only [Kraken.Effects.All] at h
    induction finish with
    | done ok => exact ⟨_, ok, h⟩
    | flag _ ih => exact ih true (h true)

theorem Witness.observe [Kraken.Labels] {i j} (w : Witness i j) {s t : State} {k}
    (h : Matches s.vg k) (e : exec i s = some t) (p : Std.Rco Int64)
    (post : List Event → MachineState → Prop) :
    X86Observer.observe j k p post ↔ (run j k p).All (post ((addrs i s).map .word)) := by
  cases w with
  | register eq => exact observations eq h.toRelated p post
  | memory form hs =>
    simp only [exec, Option.map_eq_some_iff] at e
    obtain ⟨_, e, rfl⟩ := e
    obtain ⟨a, ha, access⟩ := form.access hs h e p
    have pre : before k p j = some [] := by
      cases form with
      | move f => cases f <;> rfl
      | evMove f => cases f <;> rfl
      | read f =>
        cases f <;> try rfl
        all_goals rename_i op _; cases op <;> rfl
    have last : (fun t out => post (after j t out) out) = post := by
      cases form with
      | move f => cases f <;> rfl
      | evMove f => cases f <;> rfl
      | read f =>
        cases f <;> try rfl
        all_goals rename_i op _; cases op <;> rfl
    simp only [X86Observer.observe, pre, addrs, ha, List.nil_append, List.map]
    rw [last]
    exact observedTransfer access post
  | isaMemory form hs =>
    obtain ⟨a, ha, access⟩ := form.access hs h e p
    have pre : before k p j = some [] := by
      cases form with
      | move f | packed f => cases f <;> rfl
      | vload f => cases f <;> rfl
    have last : (fun t out => post (after j t out) out) = post := by
      cases form with
      | move f | packed f => cases f <;> rfl
      | vload f => cases f <;> rfl
    simp only [X86Observer.observe, pre, List.nil_append, List.map]
    rw [ha]
    rw [last]
    exact observedTransfer access post
  | extension form hs =>
    obtain ⟨a, ha, access⟩ := form.access hs h e p
    have pre : before k p j = some [] := by
      cases form <;> rfl
    have last : (fun t out => post (after j t out) out) = post := by
      cases form <;> rfl
    simp only [X86Observer.observe, pre, List.nil_append, List.map]
    rw [ha]
    rw [last]
    exact observedTransfer access post

theorem Edge.observations [Kraken.Labels] {p base j s tr t pc k}
    (edge : Edge base p j s tr t pc) (h : Matches s.vg k) (d : Extends base k.dmem)
    (post : List Event → MachineState → Prop) :
    observe j k p post ↔ (run j k p).All (post (tr.map event)) := by
  cases edge with
  | straight w e =>
    rw [w.observe h e]
    simp [List.map_map, Function.comp_def, event]
  | @branch c code label target s b hc hl test =>
    simp only [observe, before, run, Instr.interp, Operation.interp, h.cc _ _ hc _ test]
    cases b <;> rfl
  | jump | symbol => rfl
  | zero s hl =>
    have rcx : k.regs.get (.low .rcx .W64) = s.vg.gpr .rcx := h.read64 .rcx
    simp only [observe, before, run, Instr.interp, Operation.interp, rcx]
    split <;> rfl
  | @access j s a t pc op step =>
    have pre : before k p j = some [] := by
      cases op <;> try rfl
      case packed f => cases f <;> rfl
    have last : (fun t out => post (after j t out) out) = post :=
      funext fun _ => funext fun _ => by
        cases op <;> try rfl
        case packed f => cases f <;> rfl
    simp only [observe, pre, List.nil_append, List.map, event]
    rw [last]
    exact observedTransfer (step k d h) post
  | @returns s a t pc step =>
    have transfer := step k d h
    simp only [observe, before, List.map, event]
    refine (observedTransfer transfer _).trans (all_congr transfer.functional fun out result => ?_)
    simp only [after, List.nil_append, List.cons_append, result.1]

/-- Kraken reports the full address even though VG reports only a table offset.
The same symbol address and source trace suffice for every choice of flags. -/
theorem TableRead.constantTime [Kraken.Labels] {i} (read : TableRead i) (p : Std.Rco Int64)
    {s u t v : State} {k l : MachineData} (h : Matches s.vg k) (g : Matches u.vg l)
    (x : exec i s = some t) (y : exec i u = some v)
    (a : TableAt s.vg read.name read.words) (b : TableAt u.vg read.name read.words)
    (base : s.vg.syms read.name = u.vg.syms read.name) (off : addrs i s = addrs i u) :
    ∃ trace, observe read.ast k p (fun tr out => tr = trace ∧ Result k t p.upper out) ∧
      observe read.ast l p (fun tr out => tr = trace ∧ Result l v p.upper out) := by
  have left := read.edge (base := k.dmem) (p := p) x a
  have right := read.edge (base := l.dmem) (p := p) y b
  rw [off, base] at left
  refine ⟨((addrs i u).map fun off => VG.Leak.addr (off + u.vg.syms read.name)).map event,
    (left.observations h (fun _ => id) _).mpr ?_, (right.observations g (fun _ => id) _).mpr ?_⟩
  · exact weaken (left.step (fun _ => id) h) fun _ r => ⟨rfl, r⟩
  · exact weaken (right.step (fun _ => id) g) fun _ r => ⟨rfl, r⟩

/-- info: 'Rind.X86_64.Ground.TableRead.constantTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TableRead.constantTime

/-- Execution at the instruction in Kraken's layout, accumulating observations. -/
def observedStep (prog : Program) [Kraken.WellFormedLayout prog]
    (initial : MachineState × List Event) (post : MachineState × List Event → Prop) : Prop :=
  letI := prog.toExecutable.labels
  ∃ n j, prog[n]? = some (.instr j) ∧ initial.1.pc = (span prog n).lower ∧
    observe j initial.1.data (span prog n) (fun tr out => post (out, initial.2 ++ tr))

theorem Path.observed {prog : Program} [Kraken.WellFormedLayout prog]
    {base start s tr pc t k} (path : Path base prog start s tr pc t)
    (d : Extends base (MachineData.dmem k)) (h : Matches s.vg k) (seen : List Event) :
    Eventually (observedStep prog)
      (fun out => Result k t pc out.1 ∧ out.2 = seen ++ tr.map event) (⟨k, start⟩, seen) := by
  induction path generalizing k seen with
  | nil => exact .done _ ⟨⟨rfl, rfl, fun _ => id, h⟩, (List.append_nil _).symm⟩
  | @one n j s tr t pc atPC edge =>
    letI := prog.toExecutable.labels
    refine .step _ _ ?_ (fun _ ok => .done _ ok)
    refine ⟨n, j, atPC, rfl, ?_⟩
    rw [edge.observations h d]
    exact weaken (edge.step d h) (fun _ result => ⟨result, rfl⟩)
  | seq _ _ left right =>
    apply eventually_trans _ _ _ _ (left d h seen)
    rintro ⟨⟨mid, _⟩, trace⟩ ⟨⟨rfl, df, ext, rel⟩, eq⟩
    apply eventually_weaken _ _ _ _ _ (right (fun x hx => ext x (d x hx)) rel trace)
    rintro out ⟨⟨endPC, df', ext', rel'⟩, obs⟩
    refine ⟨⟨endPC, df'.trans df, fun x hx => ext' x (ext x hx), rel'⟩, ?_⟩
    dsimp only at eq
    rw [obs, eq, List.map_append, List.append_assoc]

def Observes (prog : Program) [Kraken.WellFormedLayout prog] (start stop : Int64)
    (k : MachineData) (t : State) (trace : List Event) : Prop :=
  Eventually (observedStep prog) (fun out => Result k t stop out.1 ∧ out.2 = trace)
    (⟨k, start⟩, [])

/-- The two executions need not agree on any undefined Kraken choices.
The same program, entry and exit are public. Return targets agree because
each return reaches the successor of a call at the same layout position. -/
theorem Bound.constantTime {prog : Program} [Kraken.WellFormedLayout prog]
    {start stop code s₁ s₂ t₁ t₂ l r k₁ k₂}
    {pre : State → Prop} {pub : State → State → Prop}
    (ct : VG.ConstantTime isa pre pub code) (p₁ : pre s₁) (p₂ : pre s₂) (eq : pub s₁ s₂)
    (x : Bound (MachineData.dmem k₁) prog code start s₁ l stop t₁)
    (y : Bound (MachineData.dmem k₂) prog code start s₂ r stop t₂)
    (h₁ : Matches s₁.vg k₁) (h₂ : Matches s₂.vg k₂) :
    ∃ trace, Observes prog start stop k₁ t₁ trace ∧ Observes prog start stop k₂ t₂ trace := by
  have same := ct _ _ _ _ _ _ p₁ p₂ eq x.source y.source
  subst r
  obtain ⟨m₁, path₁, shape₁⟩ := x.machine
  obtain ⟨m₂, path₂, shape₂⟩ := y.machine
  obtain ⟨-, rfl, -⟩ := shape₁.agree (r₁ := []) (r₂ := []) shape₂ rfl rfl
  exact ⟨m₁.map event, path₁.observed (fun _ => id) h₁ [], path₂.observed (fun _ => id) h₂ []⟩

/-- info: 'Rind.X86_64.Ground.Bound.constantTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bound.constantTime

/-- info: 'Rind.X86_64.Ground.Path.functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Path.functional

/-- The observer distinguishes two returns that read the same stack slot
but pop different targets, even when they later reach the same code. -/
theorem ret_targets_observed [Kraken.Labels] {p : Std.Rco Int64} {k₁ k₂ : MachineData}
    {a : VG.Addr} {P₁ P₂ : MachineState → Prop} {pc₁ pc₂ : Int64}
    (x : Transfer p (run (.regular .W64 .W64 .ret) k₁ p) a P₁) (to₁ : ∀ out, P₁ out → out.pc = pc₁)
    (y : Transfer p (run (.regular .W64 .W64 .ret) k₂ p) a P₂) (to₂ : ∀ out, P₂ out → out.pc = pc₂)
    (differ : pc₁ ≠ pc₂) (trace : List Event) :
    ¬ (observe (.regular .W64 .W64 .ret) k₁ p (fun t _ => t = trace) ∧
       observe (.regular .W64 .W64 .ret) k₂ p (fun t _ => t = trace)) := by
  rintro ⟨first, second⟩
  simp only [observe, before, List.nil_append] at first second
  obtain ⟨out₁, h₁, e₁⟩ := x.outcome ((observedTransfer x _).1 first)
  obtain ⟨out₂, h₂, e₂⟩ := y.outcome ((observedTransfer y _).1 second)
  simp only [after, List.cons_append, List.nil_append] at e₁ e₂
  rw [← e₂] at e₁
  simp only [List.cons.injEq, Event.word.injEq, true_and, and_true] at e₁
  exact differ ((to₁ _ h₁).symm.trans ((Int64.toBitVec_inj.mp e₁).trans (to₂ _ h₂)))

/-- The observer distinguishes both hints even when execution erases them. -/
theorem prefetch_observed [Kraken.Labels] (k : MachineData) (p : Std.Rco Int64) :
    let a : MemOp := { base := .rdi, disp := 512 }
    let b : MemOp := { base := .rdi, disp := 576 }
    before k p (prefetch (address a .W8)) ≠ before k p (prefetch (address b .W8)) := by
  simp [before, prefetch, address, AddrExpr.interp, ConstExpr.interp!, BitVec.ofInt_add]

end Rind.X86_64.Ground
