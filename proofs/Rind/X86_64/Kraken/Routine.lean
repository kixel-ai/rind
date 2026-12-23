module
public import Rind.X86_64.Kraken.Stack
public import Rind.X86_64.Kraken.Linkage
public import Rind.X86_64.Kraken.Update

/-!
# Binding a routine to its linked layout

A binding fixes a `Linkage` and one Kraken program, and shows `Linkage.Holds`
of its entry state. Each instruction then has its step wherever the text
places it, symbol, table and static operands included.
-/

@[expose] public section
namespace Rind.X86_64.Ground

variable (L : Linkage)

/-- An instruction's Kraken form in the linked text at the span `p`. What a
form needs of the layout is here and what it needs of the state is in
`Linkage.Holds`. -/
inductive Placed (p : Std.Rco Int64) : Instr → _root_.Instr → Prop
  | plain {i j} (tr : translate i = some j) : Placed p i j.val
  | update {i j} (tr : translateUpdate i = some j) : Placed p i j.val
  | symbol {i offset} {j : { j // SymbolLoad i j offset }} {m : SymOp} (tr : translateLoad offset i = some j) (operand : symbol i = some m)
      (named : m.name ∈ L.symbols)
      (link : Linked p offset (L.addr m.name + .ofInt 64 m.disp)) : Placed p i j.val
  | stack {i j} (tr : translateStack i = some j) (moves : L.stack = true) : Placed p i j.val
  | table {i read} (tr : translateTable i = some read) (placed : (read.name, read.words) ∈ L.statics) :
      Placed p i read.ast
  | static {i offset read} (tr : translateStatic offset i = some read)
      (placed : (read.name, read.words) ∈ L.statics) (link : Linked p offset (L.addr read.name))
      (aligned : (L.addr read.name).toNat % read.align = 0) : Placed p i read.ast

/-- What the observer sees where the source records `l`: VG and RindIsa
record a static's offset for its address, and one address for a read
written back. -/
def Linkage.expose (L : Linkage) : Instr → List VG.Addr → List VG.Leak
  | .vg (.aluTbl _ _ _ name _), l | .vg (.movdquTbl _ _ name _), l | .vg (.vmovdquTbl _ _ name _), l
  | .vg (.vmovdqu32Tbl _ _ name _), l | .rip _ name _, l => l.map fun off => .addr (off + L.addr name)
  | .notMem _, l | .orMem .., l => l.flatMap fun a => [.addr a, .addr a]
  | _, l => l.map .addr

/-- An instruction whose trace the observer sees as the source records it. -/
abbrev direct (i : Instr) : Prop := ∀ (L : Linkage) l, L.expose i l = l.map .addr

theorem translate_direct {i j} (tr : translate i = some j) : direct i := by
  intro L l
  unfold Linkage.expose
  split <;> first | rfl | exact nomatch (show none = some _ from tr)

theorem translateLoad_direct {i offset} {j : { j // SymbolLoad i j offset }} (tr : translateLoad offset i = some j) : direct i := by
  intro L l
  unfold Linkage.expose
  split <;> first | rfl | exact nomatch (show none = some _ from tr)

theorem translateStack_direct {i j} (tr : translateStack i = some j) : direct i := by
  intro L l
  unfold Linkage.expose
  split <;> first | rfl | exact nomatch (show none = some _ from tr)

theorem translateUpdate_expose {i j} (tr : translateUpdate i = some j) (l : List VG.Addr) :
    L.expose i l = l.flatMap fun a => [.addr a, .addr a] := by
  unfold translateUpdate at tr
  split at tr <;> first | rfl | cases tr

theorem translateTable_expose {i read} (tr : translateTable i = some read) (l : List VG.Addr) :
    L.expose i l = l.map fun off => .addr (off + L.addr read.name) := by
  unfold translateTable at tr
  split at tr <;> first
    | cases tr
    | (simp only [TableForm.translate, Option.map_eq_some_iff] at tr
       obtain ⟨_, _, rfl⟩ := tr
       rfl)

theorem translateStatic_expose {i offset read} (tr : translateStatic offset i = some read)
    (l : List VG.Addr) : L.expose i l = l.map fun off => .addr (off + L.addr read.name) := by
  unfold translateStatic at tr
  split at tr <;> first
    | (cases tr; done)
    | (cases tr; rfl)
    | (simp only [StaticRead.packed, Option.map_eq_some_iff] at tr
       obtain ⟨_, _, rfl⟩ := tr
       rfl)

variable {L}

/-- One contract at entry discharges every premise about the state but the
unknowns a release draws. -/
theorem Placed.edge [Kraken.Labels] {p : Std.Rco Int64} {base : DataMem} {i j} {s t : State}
    (place : Placed L p i j) (h : L.Holds base s) (e : exec i s = some t)
    (kept : isa.writesSp i = true → Kept s t) :
    Edge base p j s (L.expose i (leaks i s)) t p.upper := by
  cases place with
  | @plain j tr => rw [translate_direct tr]; exact .straight j.property e
  | @update j tr => rw [translateUpdate_expose L tr]; exact j.property e
  | @symbol _ j m tr operand named link =>
    rw [translateLoad_direct tr]
    obtain ⟨m', operand', step⟩ := j.property
    obtain rfl := Option.some.inj (operand.symm.trans operand')
    exact step e (by simpa only [Mem.ea, h.symbols _ named] using link)
  | @stack j tr moves =>
    rw [translateStack_direct tr]
    exact j.property e (kept (translateStack_writes tr)) ((h.exec e).mapped moves).regions
  | @table read tr placed =>
    have edge := read.edge (base := base) (p := p) e (h.table placed)
    rwa [h.named _ placed, ← translateTable_expose L tr] at edge
  | @static _ read tr placed link aligned =>
    have named := h.named _ placed
    dsimp only at named
    have edge := read.edge (base := base) (p := p) e (h.static placed) (by rw [named]; exact link)
      (by rw [named]; exact aligned)
    rwa [named, ← translateStatic_expose L tr] at edge

variable (L)

/-- Physical placement of a straight-line block. -/
inductive Block (prog : Program) [Kraken.WellFormedLayout prog] :
    Int64 → List Instr → Int64 → Prop
  | nil {pc} : Block prog pc [] pc
  | cons {n : Nat} {i j tail stop}
      (place : Placed L (span prog n) i j) (atPC : prog[n]? = some (.instr j))
      (rest : Block prog (span prog n).upper tail stop) :
      Block prog (span prog n).lower (i :: tail) stop

/-- The observer's trace of a block beside the source's. -/
inductive Exposed : List Instr → List VG.Leak → List VG.Leak → Prop
  | nil : Exposed [] [] []
  | cons {i items l m} (s : State) (rest : Exposed items l m) :
      Exposed (i :: items) ((leaks i s).map .addr ++ l) (L.expose i (leaks i s) ++ m)

/-- A direct conditional branch with its target resolved by Kraken. -/
structure Test (prog : Program) [Kraken.WellFormedLayout prog] (c : Cond)
    (start taken fall : Int64) : Prop where
  placed : ∃ n code label, prog[n]? = some (.instr (.regular .W64 .W64 (.jcc code label))) ∧
    cc c = some code ∧ prog.toExecutable.labels.label? label = some taken ∧
    start = (span prog n).lower ∧ fall = (span prog n).upper

/-- Where an execution of `code` runs in the layout, apart from its states.
The first trace is the source's. The second, the path's, shows each access
as `Linkage.expose` does and adds after each return's stack read its
target: the address just past its call. -/
inductive Shape (prog : Program) [Kraken.WellFormedLayout prog] :
    VG.Prog observed → Int64 → List VG.Leak → List VG.Leak → Int64 → Prop
  | block {items start stop l m} (place : Block L prog start items stop) (trace : Exposed L items l m) :
      Shape prog (.block items) start l m stop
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
    (code : VG.Prog observed) (start : Int64) (s : State) (trace : List VG.Leak)
    (stop : Int64) (t : State) : Prop where
  source : VG.Exec observed code s trace t
  machine : ∃ m, Path base prog start s m stop t ∧ Shape L prog code start trace m stop

variable {L} {prog : Program} [Kraken.WellFormedLayout prog] {base : DataMem}
    {start mid stop : Int64} {s u t : State} {a b : VG.Prog observed} {l r : List VG.Leak}

theorem Block.path {items} (block : Block L prog start items stop) (h : L.Holds base s)
    (settled : Settled items s) (e : VG.execBlock observed items s = some (t, l)) :
    ∃ m, Path base prog start s m stop t ∧ Exposed L items l m := by
  letI := prog.toExecutable.labels
  induction block generalizing s l with
  | nil =>
    simp only [VG.execBlock, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], .nil, .nil⟩
  | @cons n i j tail stop place atPC rest ih =>
    rw [VG.execBlock] at e
    split at e <;> try contradiction
    rename_i v step
    obtain ⟨⟨t', l'⟩, rest', eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    obtain ⟨kept, settled⟩ := settled v step
    obtain ⟨m, path, trace⟩ := ih (h.exec step) settled rest'
    exact ⟨_, .seq (.one atPC (place.edge h step kept)) path, .cons s trace⟩

theorem Block.bind {items} (block : Block L prog start items stop) (h : L.Holds base s)
    (settled : Settled items s) (e : VG.execBlock observed items s = some (t, l)) :
    Bound L base prog (.block items) start s l stop t :=
  have ⟨m, path, trace⟩ := block.path h settled e
  ⟨.block e, m, path, .block block trace⟩

/-- The contract still holds wherever a bound piece of the routine ends. -/
theorem Bound.holds (x : Bound L base prog a start s l stop t) (h : L.Holds base s) : L.Holds base t :=
  h.keeps (Exec.keeps x.source)

theorem Bound.seq (x : Bound L base prog a start s l mid u) (y : Bound L base prog b mid u r stop t) :
    Bound L base prog (.seq a b) start s (l ++ r) stop t := by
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
    (arm : Bound L base prog (if bit then a else b) (if bit then yes else no) s l stop t) :
    Bound L base prog (.ite c a b) start s (.branch bit :: l) stop t := by
  obtain ⟨m, p, f⟩ := arm.machine
  refine ⟨?_, .branch bit :: m, .seq (test.path e) p, .ite bit test f⟩
  cases bit
  · exact .iteF e arm.source
  · exact .iteT e arm.source

theorem Bound.exit {c} (body : Bound L base prog a start s l mid u)
    (test : Test prog c mid start stop) (e : eval c u.vg = some false) :
    Bound L base prog (.loop a c) start s (l ++ [.branch false]) stop u := by
  obtain ⟨m, p, f⟩ := body.machine
  exact ⟨.loopExit body.source e, m ++ [.branch false], .seq p (test.path e), .exit f test⟩

theorem Bound.again {c} (body : Bound L base prog a start s l mid u)
    (test : Test prog c mid start stop) (e : eval c u.vg = some true)
    (rest : Bound L base prog (.loop a c) start u r stop t) :
    Bound L base prog (.loop a c) start s (l ++ .branch true :: r) stop t := by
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
    (body : Bound L base prog a ((span prog n).upper + off) u l (span prog e).lower v)
    (leave : ret u v = some t)
    (ra : s.vg.unknowns 0 = (span prog n).upper.toBitVec)
    (down : (s.vg.gpr .rsp - 8).toNat ≤ (s.vg.gpr .rsp).toNat)
    (keep : v.vg.unknowns 0 = 0)
    (up : (v.vg.gpr .rsp).toNat < (v.vg.gpr .rsp + 8).toNat)
    (mapped : Mapped base s) :
    Bound L base prog (.call name a) (span prog n).lower s
      ([.addr (s.vg.gpr .rsp - 8)] ++ l ++ [.addr (v.vg.gpr .rsp)]) (span prog n).upper t := by
  letI := prog.toExecutable.labels
  have entry := mapped.keeps (call_keeps enter)
  have exit := entry.keeps (Exec.keeps body.source)
  obtain ⟨push, saved⟩ := Edge.enter (p := span prog n) off enter ra down entry.regions
  obtain ⟨m, p, f⟩ := body.machine
  refine ⟨.call enter body.source leave, _,
    .seq (.seq (.one site push) p) (.one exitPC (.leave saved leave keep up (exit.keeps (ret_keeps leave)).regions (exit.top leave up))),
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

theorem Block.unique {items start stop₁ stop₂} (x : Block L prog start items stop₁)
    (y : Block L prog start items stop₂) : stop₁ = stop₂ := by
  induction x generalizing stop₂ with
  | nil => cases y; rfl
  | @cons n i j tail stop place atPC rest ih =>
    generalize hs : (span prog n).lower = pc at y
    cases y with
    | @cons n' _ j' _ _ place' atPC' rest' =>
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
theorem leaks_length (i : Instr) (s u : State) : (leaks i s).length = (leaks i u).length := by
  cases h : quiet i with
  | true =>
    rw [leaks_quiet h, leaks_quiet h]
    cases i <;> simp only [addrs, List.length_cons, List.length_nil, vg_length _ s.vg u.vg]
  | false =>
    unfold quiet at h
    split at h
    · rfl
    · cases h

omit [Kraken.WellFormedLayout prog] in
theorem prefix_eq {l₁ l₂ r₁ r₂ : List VG.Leak} (len : l₁.length = l₂.length)
    (eq : l₁ ++ r₁ = l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  List.append_inj eq len

omit [Kraken.WellFormedLayout prog] in
/-- What the observer sees of a block depends only on the source's trace. -/
theorem Exposed.agree {items l₁ m₁} (x : Exposed L items l₁ m₁) :
    ∀ {l₂ m₂ r₁ r₂}, Exposed L items l₂ m₂ → l₁ ++ r₁ = l₂ ++ r₂ → l₁ = l₂ ∧ m₁ = m₂ := by
  induction x with
  | nil => intro _ _ _ _ y _; cases y; exact ⟨rfl, rfl⟩
  | cons s rest ih =>
    intro _ _ _ _ y eq
    cases y with
    | cons u rest' =>
      simp only [List.append_assoc] at eq
      obtain ⟨here, eq⟩ := prefix_eq (by simp only [List.length_map, leaks_length _ s u]) eq
      have same := (List.map_inj_right fun _ _ h => VG.Leak.addr.inj h).mp here
      obtain ⟨rfl, rfl⟩ := ih rest' eq
      rw [same]
      exact ⟨rfl, rfl⟩

/-- Shapes of the same code from the same entry agree on everything a
common source trace prefix determines. -/
theorem Shape.agree {code start₁ l₁ m₁ stop₁} (x : Shape L prog code start₁ l₁ m₁ stop₁) :
    ∀ {start₂ l₂ m₂ stop₂ r₁ r₂}, Shape L prog code start₂ l₂ m₂ stop₂ → start₁ = start₂ →
      l₁ ++ r₁ = l₂ ++ r₂ → l₁ = l₂ ∧ m₁ = m₂ ∧ stop₁ = stop₂ := by
  induction x with
  | block place trace =>
    intro _ _ _ _ _ _ y hs eq
    cases y with
    | block place' trace' =>
      subst hs
      obtain ⟨rfl, rfl⟩ := trace.agree trace' eq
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
