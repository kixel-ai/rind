module
public import Rind.X86_64.Kraken.Stack
public import Rind.X86_64.Kraken.Symbol

@[expose] public section
namespace Rind.X86_64.Ground

/-- Physical placement of a translated straight-line block. -/
inductive Block (prog : Program) [Kraken.WellFormedLayout prog] :
    Int64 → List Instr → Int64 → Prop
  | nil {pc} : Block prog pc [] pc
  | cons {n : Nat} {i j tail stop}
      (tr : translate i = some j) (atPC : prog[n]? = some (.instr j.val))
      (rest : Block prog (span prog n).upper tail stop) :
      Block prog (span prog n).lower (i :: tail) stop

/-- A direct conditional branch with its target resolved by Kraken. -/
structure Test (prog : Program) [Kraken.WellFormedLayout prog] (c : Cond)
    (start taken fall : Int64) : Prop where
  placed : ∃ n code label, prog[n]? = some (.instr (.regular .W64 .W64 (.jcc code label))) ∧
    cc c = some code ∧ prog.toExecutable.labels.label? label = some taken ∧
    start = (span prog n).lower ∧ fall = (span prog n).upper

/-- Where an execution of `code` runs in the layout, apart from its states.
The first trace is the source's. The second, the path's, adds after each
return's stack read its target: the address just past its call. -/
inductive Shape (prog : Program) [Kraken.WellFormedLayout prog] :
    VG.Prog isa → Int64 → List VG.Leak → List VG.Leak → Int64 → Prop
  | block {items start stop l} (place : Block prog start items stop)
      (run : ∃ s t, VG.execBlock isa items s = some (t, l)) :
      Shape prog (.block items) start l l stop
  | seq {a b start mid stop l m r n} (x : Shape prog a start l m mid)
      (y : Shape prog b mid r n stop) :
      Shape prog (.seq a b) start (l ++ r) (m ++ n) stop
  | ite {c a b start yes no stop l m} (bit : Bool) (test : Test prog c start yes no)
      (arm : Shape prog (if bit then a else b) (if bit then yes else no) l m stop) :
      Shape prog (.ite c a b) start (.branch bit :: l) (.branch bit :: m) stop
  | exit {a c start mid stop l m} (body : Shape prog a start l m mid)
      (test : Test prog c mid start stop) :
      Shape prog (.loop a c) start (l ++ [.branch false]) (m ++ [.branch false]) stop
  | again {a c start mid stop l m r n} (body : Shape prog a start l m mid)
      (test : Test prog c mid start stop) (rest : Shape prog (.loop a c) start r n stop) :
      Shape prog (.loop a c) start (l ++ .branch true :: r) (m ++ .branch true :: n) stop
  | call {n e : Nat} {off : Int64} {name a l m} {push pop : VG.Addr}
      (site : prog[n]? = some (.instr (.regular .W64 .W64 (.call (.rel (.int64 off))))))
      (body : Shape prog a ((span prog n).upper + off) l m (span prog e).lower) :
      Shape prog (.call name a) (span prog n).lower ([.addr push] ++ l ++ [.addr pop])
        ([.addr push] ++ m ++ [.addr pop, .addr (span prog n).upper.toBitVec]) (span prog n).upper

/-- A source execution bound to a particular program, entry and exit.
Neither a byte comparison nor an instruction count supplies this proof. -/
structure Bound (base : DataMem) (prog : Program) [Kraken.WellFormedLayout prog]
    (code : VG.Prog isa) (start : Int64) (s : State) (trace : List VG.Leak)
    (stop : Int64) (t : State) : Prop where
  source : VG.Exec isa code s trace t
  machine : ∃ m, Path base prog start s m stop t ∧ Shape prog code start trace m stop

variable {prog : Program} [Kraken.WellFormedLayout prog] {base : DataMem}
    {start mid stop : Int64} {s u t : State} {a b : VG.Prog isa} {l r : List VG.Leak}

theorem Block.path {items} (block : Block prog start items stop)
    (e : VG.execBlock isa items s = some (t, l)) : Path base prog start s l stop t := by
  letI := prog.toExecutable.labels
  induction block generalizing s l with
  | nil =>
    simp only [VG.execBlock, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact .nil
  | @cons n i j tail stop tr atPC rest ih =>
    cases step : exec i s with
    | none => simp [VG.execBlock, isa, step] at e
    | some v =>
      change isa.exec i s = some v at step
      rw [VG.execBlock, step] at e
      obtain ⟨⟨t', l'⟩, rest', eq⟩ := Option.map_eq_some_iff.mp e
      cases eq
      exact .seq (.one atPC (.straight j.property step)) (ih rest')

theorem Block.bind {items} (block : Block prog start items stop)
    (e : VG.execBlock isa items s = some (t, l)) :
    Bound base prog (.block items) start s l stop t :=
  ⟨.block e, l, block.path e, .block block ⟨s, t, e⟩⟩

theorem Bound.seq (x : Bound base prog a start s l mid u) (y : Bound base prog b mid u r stop t) :
    Bound base prog (.seq a b) start s (l ++ r) stop t := by
  obtain ⟨m, p, f⟩ := x.machine
  obtain ⟨n, q, g⟩ := y.machine
  exact ⟨.seq x.source y.source, m ++ n, .seq p q, .seq f g⟩

theorem Test.path {c taken fall bit} (test : Test prog c start taken fall)
    (e : eval c s.vg = some bit) :
    Path base prog start s [.branch bit] (if bit then taken else fall) s := by
  letI := prog.toExecutable.labels
  obtain ⟨n, _, _, atPC, hc, hl, rfl, rfl⟩ := test.placed
  exact .one atPC (.branch hc hl e)

theorem Bound.ite {c yes no bit} (test : Test prog c start yes no)
    (e : eval c s.vg = some bit)
    (arm : Bound base prog (if bit then a else b) (if bit then yes else no) s l stop t) :
    Bound base prog (.ite c a b) start s (.branch bit :: l) stop t := by
  obtain ⟨m, p, f⟩ := arm.machine
  refine ⟨?_, .branch bit :: m, .seq (test.path e) p, .ite bit test f⟩
  cases bit
  · exact .iteF e arm.source
  · exact .iteT e arm.source

theorem Bound.exit {c} (body : Bound base prog a start s l mid u)
    (test : Test prog c mid start stop) (e : eval c u.vg = some false) :
    Bound base prog (.loop a c) start s (l ++ [.branch false]) stop u := by
  obtain ⟨m, p, f⟩ := body.machine
  exact ⟨.loopExit body.source e, m ++ [.branch false], .seq p (test.path e), .exit f test⟩

theorem Bound.again {c} (body : Bound base prog a start s l mid u)
    (test : Test prog c mid start stop) (e : eval c u.vg = some true)
    (rest : Bound base prog (.loop a c) start u r stop t) :
    Bound base prog (.loop a c) start s (l ++ .branch true :: r) stop t := by
  obtain ⟨m, p, f⟩ := body.machine
  obtain ⟨n, q, g⟩ := rest.machine
  exact ⟨.loopNext body.source e rest.source, m ++ .branch true :: n,
    .seq p (.seq (test.path e) q), .again f test g⟩

/-- The return reaches the call site's successor, by construction, so no
binding states its own return target. -/
theorem Bound.call {n e : Nat} {off : Int64} {name : String} {v : State}
    (site : prog[n]? = some (.instr (.regular .W64 .W64 (.call (.rel (.int64 off))))))
    (exitPC : prog[e]? = some (.instr (.regular .W64 .W64 .ret)))
    (enter : Rind.X86_64.call s = some u)
    (body : Bound base prog a ((span prog n).upper + off) u l (span prog e).lower v)
    (leave : ret u v = some t)
    (ra : s.vg.unknowns 0 = (span prog n).upper.toBitVec)
    (down : (s.vg.gpr .rsp - 8).toNat ≤ (s.vg.gpr .rsp).toNat)
    (keep : v.vg.unknowns 0 = 0)
    (up : (v.vg.gpr .rsp).toNat < (v.vg.gpr .rsp + 8).toNat)
    (entryMap : Regions u.vg base) (exitMap : Regions t.vg base)
    (stack : Backed base (v.vg.gpr .rsp) 8) :
    Bound base prog (.call name a) (span prog n).lower s
      ([.addr (s.vg.gpr .rsp - 8)] ++ l ++ [.addr (v.vg.gpr .rsp)]) (span prog n).upper t := by
  letI := prog.toExecutable.labels
  obtain ⟨push, saved⟩ := Edge.enter (p := span prog n) off enter ra down entryMap
  obtain ⟨m, p, f⟩ := body.machine
  refine ⟨.call enter body.source leave, _,
    .seq (.seq (.one site push) p) (.one exitPC (.leave saved leave keep up exitMap stack)),
    .call site f⟩

/-! Two executions of the same code from the same entry visit the same
layout positions wherever their source traces agree. So equal source
traces give equal path traces, return targets included. -/

/-- Distinct instructions of a well-formed layout start at distinct addresses. -/
theorem span_inj {n₁ n₂ : Nat} {j₁ j₂ : _root_.Instr}
    (h₁ : prog[n₁]? = some (.instr j₁)) (h₂ : prog[n₂]? = some (.instr j₂))
    (eq : (span prog n₁).lower = (span prog n₂).lower) : n₁ = n₂ := by
  have same := Kraken.Program.sizeBefore_eq_of_addrOf_eq prog eq
  have grows {a b : Nat} {j : _root_.Instr} (h : prog[a]? = some (.instr j)) (lt : a < b) :
      prog.toExecutable.sizeBefore a < prog.toExecutable.sizeBefore b := by
    have at' : prog.toExecutable.program[a]? =
        some { directive := .instr j, size := Kraken.Layout.size (p := prog) a } := by
      simp [Kraken.Layout.apply_getElem?, h]
    have pos : 0 < Kraken.Layout.size (p := prog) a := by
      simp only [Kraken.Layout.size, h]; exact Kraken.Layout.instrSize_pos a
    have := prog.toExecutable.sizeBefore_succ at'
    have := prog.toExecutable.sizeBefore_mono (show a + 1 ≤ b by omega)
    simp only at *
    omega
  rcases Nat.lt_trichotomy n₁ n₂ with lt | rfl | gt
  · exact absurd same (Nat.ne_of_lt (grows h₁ lt))
  · rfl
  · exact absurd same.symm (Nat.ne_of_lt (grows h₂ gt))

theorem Block.unique {items start stop₁ stop₂} (x : Block prog start items stop₁)
    (y : Block prog start items stop₂) : stop₁ = stop₂ := by
  induction x generalizing stop₂ with
  | nil => cases y; rfl
  | @cons n i j tail stop tr atPC rest ih =>
    generalize hs : (span prog n).lower = pc at y
    cases y with
    | @cons n' _ j' _ _ tr' atPC' rest' =>
      obtain rfl := span_inj atPC atPC' hs
      exact ih rest'

theorem Test.unique {c start yes₁ no₁ yes₂ no₂} (x : Test prog c start yes₁ no₁)
    (y : Test prog c start yes₂ no₂) : yes₁ = yes₂ ∧ no₁ = no₂ := by
  obtain ⟨n₁, code₁, label₁, at₁, _, hl₁, rfl, rfl⟩ := x.placed
  obtain ⟨n₂, code₂, label₂, at₂, _, hl₂, hs, rfl⟩ := y.placed
  obtain rfl := span_inj at₁ at₂ hs
  rw [at₁] at at₂
  cases at₂
  exact ⟨Option.some.inj (hl₁.symm.trans hl₂), rfl⟩

omit [Kraken.WellFormedLayout prog] in
theorem src_length (s u : VG.X86_64.State) (src : VG.X86_64.Src) :
    (VG.X86_64.srcAddrs s src).length = (VG.X86_64.srcAddrs u src).length := by
  cases src <;> rfl

omit [Kraken.WellFormedLayout prog] in
theorem vg_length (i : VG.X86_64.Instr) (s u : VG.X86_64.State) :
    (VG.X86_64.addrs i s).length = (VG.X86_64.addrs i u).length := by
  cases i <;> simp only [VG.X86_64.addrs, List.length_cons, List.length_nil, List.length_map, src_length s u]

omit [Kraken.WellFormedLayout prog] in
/-- An instruction's source trace has the same length in every state. -/
theorem addrs_length (i : Instr) (s u : State) : (addrs i s).length = (addrs i u).length := by
  cases i <;> simp only [addrs, List.length_cons, List.length_nil, vg_length _ s.vg u.vg]

theorem block_length {items : List Instr} {s u s' u' : State} {l r : List VG.Leak}
    (x : VG.execBlock isa items s = some (s', l)) (y : VG.execBlock isa items u = some (u', r)) :
    l.length = r.length := by
  induction items generalizing s u l r with
  | nil => cases x; cases y; rfl
  | cons i items ih =>
    rw [VG.execBlock] at x y
    split at x <;> try contradiction
    split at y <;> try contradiction
    obtain ⟨⟨_, l'⟩, x', ex⟩ := Option.map_eq_some_iff.mp x
    obtain ⟨⟨_, r'⟩, y', ey⟩ := Option.map_eq_some_iff.mp y
    cases ex; cases ey
    simp only [List.length_append, List.length_map]
    rw [addrs_length i s u, ih x' y']

theorem prefix_eq {l₁ l₂ r₁ r₂ : List VG.Leak} (len : l₁.length = l₂.length)
    (eq : l₁ ++ r₁ = l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  List.append_inj eq len

/-- Shapes of the same code from the same entry agree on everything a
common source trace prefix determines. -/
theorem Shape.agree {code start₁ l₁ m₁ stop₁} (x : Shape prog code start₁ l₁ m₁ stop₁) :
    ∀ {start₂ l₂ m₂ stop₂ r₁ r₂}, Shape prog code start₂ l₂ m₂ stop₂ → start₁ = start₂ →
      l₁ ++ r₁ = l₂ ++ r₂ → l₁ = l₂ ∧ m₁ = m₂ ∧ stop₁ = stop₂ := by
  induction x with
  | block place run =>
    intro _ _ _ _ _ _ y hs eq
    cases y with
    | block place' run' =>
      subst hs
      obtain ⟨_, _, e⟩ := run
      obtain ⟨_, _, e'⟩ := run'
      obtain ⟨rfl, -⟩ := prefix_eq (block_length e e') eq
      exact ⟨rfl, rfl, place.unique place'⟩
  | seq x y ihx ihy =>
    intro _ _ _ _ _ _ z hs eq
    cases z with
    | seq x' y' =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, rfl, rfl⟩ := ihx x' hs eq
      obtain ⟨rfl, rfl, rfl⟩ := ihy y' rfl (List.append_cancel_left eq)
      exact ⟨rfl, rfl, rfl⟩
  | ite bit test arm ih =>
    intro _ _ _ _ _ _ y hs eq
    cases y with
    | ite bit' test' arm' =>
      subst hs
      simp only [List.cons_append, List.cons.injEq, VG.Leak.branch.injEq] at eq
      obtain ⟨rfl, eq⟩ := eq
      obtain ⟨rfl, rfl⟩ := test.unique test'
      obtain ⟨rfl, rfl, rfl⟩ := ih arm' rfl eq
      exact ⟨rfl, rfl, rfl⟩
  | exit body test ih =>
    intro _ _ _ _ _ _ y hs eq
    cases y with
    | exit body' test' =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, rfl, rfl⟩ := ih body' hs eq
      obtain ⟨-, rfl⟩ := test.unique test'
      exact ⟨rfl, rfl, rfl⟩
    | again body' test' rest' =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, rfl, rfl⟩ := ih body' hs eq
      simp at eq
  | again body test rest ihb ihr =>
    intro _ _ _ _ _ _ y hs eq
    cases y with
    | exit body' test' =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, rfl, rfl⟩ := ihb body' hs eq
      simp at eq
    | again body' test' rest' =>
      simp only [List.append_assoc] at eq
      obtain ⟨rfl, rfl, rfl⟩ := ihb body' hs eq
      simp only [List.cons_append, List.append_cancel_left_eq, List.cons.injEq, true_and] at eq
      subst hs
      obtain ⟨rfl, rfl, rfl⟩ := ihr rest' rfl eq
      exact ⟨rfl, rfl, rfl⟩
  | call site body ih =>
    intro _ _ _ _ _ _ y hs eq
    cases y with
    | call site' body' =>
      obtain rfl := span_inj site site' hs
      rw [site] at site'
      cases site'
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        VG.Leak.addr.injEq] at eq
      obtain ⟨rfl, eq⟩ := eq
      obtain ⟨rfl, rfl, -⟩ := ih body' rfl eq
      simp only [List.append_cancel_left_eq, List.cons.injEq, VG.Leak.addr.injEq] at eq
      obtain ⟨rfl, -⟩ := eq
      exact ⟨rfl, rfl, rfl⟩

end Rind.X86_64.Ground
