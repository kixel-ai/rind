module
public import Rind.Aarch64.Aapcs64ResultProof
public import Rind.Aarch64.VgCall
public import Rind.Aarch64.VgCallWitness
public import Rind.Aarch64.VgListingKernel
@[expose] public section

/-!
# VG's contracts under the calling rule

`Released.spec` is the rule over the release build's words for a function VG
proved. The kernel compares VG's program, and each function it calls, with
those words.
-/

open VG VG.AArch64 ArmPilot ArmPilot.Routine rind.abi
namespace rind.aarch64.aapcs64

/-- Whether two lists of words are equal. The kernel's stack stays level. -/
def sameWords : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => match Nat.beq x y with
    | true => sameWords xs ys
    | false => false
  | _, _ => false

theorem sameWords_eq {xs ys : List Nat} (h : sameWords xs ys = true) : xs = ys := by
  fun_induction sameWords xs ys <;> simp_all

/-- Whether each relocation of `ss` is the first of `rs` at its offset. -/
def hasRelocs (rs ss : List Rind.AArch64.Reloc) : Bool := ss.all fun r => decide (rs.find? (·.off == r.off) = some r)

/-- Whether `ps` are the words and relocations of `prog`'s listing. The release build lists relocations by
offset, and VG's listing puts the main path's before those of the arms that follow the return. -/
def prints (ps : List Piece) (prog : Prog isa) : Bool := match (object ps).emitted, Linked.Emission.Kernel.listing prog with
  | some (ws, rs), some (vs, ss) => sameWords ws vs && hasRelocs rs ss && hasRelocs ss rs
  | _, _ => false

theorem prints.site {ps : List Piece} {prog : Prog isa} (h : prints ps prog = true) :
    ArmPilot.Routine.site (object ps) = ArmPilot.Routine.site (vgObject prog) := by
  rw [show vgObject prog = ⟨Linked.Emission.Kernel.listing prog⟩ from
    congrArg Object.mk (Linked.Emission.Kernel.listing_eq prog).symm]
  unfold prints at h
  generalize Linked.Emission.Kernel.listing prog = b at h ⊢
  generalize object ps = a at h ⊢
  obtain ⟨_ | ⟨ws, rs⟩⟩ := a <;> obtain _ | ⟨vs, ss⟩ := b <;>
    simp only [Bool.and_eq_true, Bool.false_eq_true, hasRelocs, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨words, there⟩, back⟩ := h
  obtain rfl := sameWords_eq words
  have found {rs ss : List Rind.AArch64.Reloc} (h : ∀ r ∈ rs, ss.find? (·.off == r.off) = some r) {i r}
      (eq : rs.find? (·.off == 4 * i) = some r) : ss.find? (·.off == 4 * i) = some r := by
    have off : r.off = 4 * i := by simpa using List.find?_some eq
    rw [← off]
    exact h r (List.mem_of_find?_eq_some eq)
  have same (i : Nat) : rs.find? (·.off == 4 * i) = ss.find? (·.off == 4 * i) := by
    cases hr : rs.find? (·.off == 4 * i) with
    | some r => exact (found back hr).symm
    | none =>
      cases hs : ss.find? (·.off == 4 * i) with
      | none => rfl
      | some r => exact hr.symm.trans (found there hs)
  funext i
  simp [ArmPilot.Routine.site, same]

theorem prints.linked {im : ArmPilot.Routine.Image} {ps : List Piece} {prog : Prog isa} {p : BitVec 64}
    (h : prints ps prog = true) (l : LinkedCode im (object ps) p) : LinkedCode im (vgObject prog) p := by
  have eq := prints.site h
  exact ⟨⟨fun i w s => l.plain i w (by rw [eq]; exact s), fun i d g off s => l.address i d g off (by
    simpa only [AddressAt, eq] using s)⟩, fun i g s => l.call i g (by rw [eq]; exact s)⟩

/-- The release words are `prog`'s, and those of each function it calls. -/
structure Released (code : Code) (prog : Prog isa) : Prop where
  body : prints code.body prog = true
  callee : ∀ x ∈ prog.calls, ∃ ps, (x.1, ps) ∈ code.callees ∧ prints ps x.2 = true

/-- The kernel compares each function's words once. -/
theorem Released.of {code : Code} {prog : Prog isa} (body : prints code.body prog = true)
    (callees : ∀ f ∈ code.callees, (prog.calls.lookup f.1).any (prints f.2) = true)
    (named : prog.calls.all fun x => (code.callees.map (·.1)).contains x.1) (one : OneBody prog) :
    Released code prog where
  body := body
  callee x hx := by
    obtain ⟨f, hf, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp named x hx))
    have words := callees f hf
    rw [eq, List.map_inj_left.mp one x hx] at words
    exact ⟨f.2, eq ▸ hf, words⟩

theorem Released.loaded {code : Code} {prog : Prog isa} (words : Released code prog) {s : Running} {p : BitVec 64}
    (loaded : code.Loaded s.image p) : LoadedVg s.model prog p := by
  refine ⟨prints.linked words.body loaded.body.linked, fun x hx => ?_⟩
  obtain ⟨ps, mem, eq⟩ := words.callee x hx
  exact prints.linked eq (loaded.callees _ mem).linked

/-- Each table `prog` reads is a static of the call. -/
def Tables (d : List Static) (ts : List (String × List (BitVec 64))) : Prop :=
  ∀ t ∈ ts, (⟨t.1, t.2.flatMap BitVec.toLEBytes, 64⟩ : Static) ∈ d

/-- The release build's tables are given as the words that VG's are. -/
theorem Tables.of {d : List Static} {ts : List (String × List (BitVec 64))} (held : List (String × List (BitVec 64)))
    (statics : d = held.map fun t => ⟨t.1, t.2.flatMap BitVec.toLEBytes, 64⟩) (named : ts.all (held.contains ·)) :
    Tables d ts := fun t ht =>
  statics ▸ List.mem_map.mpr ⟨t, List.contains_iff_mem.mp (List.all_eq_true.mp named t ht), rfl⟩

variable {α β ρ : Type} [Layout β] [Returns ρ] {rust : Aeneas.Std.Result α} {code : Code} {d : CallDesc β}
  {value : β → ρ → α} {copies : List (Fin 31 × Fin 31)} {link : Linkable code d.statics = true}
  {ok : Copied d copies = true} {prog : Prog isa} {statics : List (String × List (BitVec 64))} {pre : State → Prop}
  {post : State → State → Prop}

theorem Tables.input {s : Running} {ts : List (String × List (BitVec 64))} (tables : Tables d.statics ts)
    {t : String × List (BitVec 64)} (ht : t ∈ ts) : (⟨s.image.symbols t.1, 8 * t.2.length⟩ : Buffer) ∈ d.inputs s := by
  have len : (t.2.flatMap BitVec.toLEBytes).length = 8 * t.2.length := le_length (k := 8) t.2
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, List.mem_map_of_mem (tables t ht), ?_⟩)
  simp only [Static.arg, len]

/-- The process may load from each table of the call. -/
theorem Tables.loads {s : Running} {ts : List (String × List (BitVec 64))} (entry : Entry d code s)
    (tables : Tables d.statics ts) {t : String × List (BitVec 64)} (ht : t ∈ ts) {p : BitVec 64}
    (hp : InRegions [⟨s.image.symbols t.1, 8 * t.2.length⟩] p 1) : s.loads p := by
  obtain ⟨r, mem, has⟩ := hp
  obtain rfl := List.mem_singleton.mp mem
  exact entry.loads _ (List.mem_append_right _ (tables.input ht)) p has

theorem tabled_of {s : Running} {a : State} {ts : List (String × List (BitVec 64))} {named : d.Named}
    (entry : Entry d code s) (tables : Tables d.statics ts) (mem : a.mem = s.cpu.mem)
    (syms : a.syms = s.image.symbols)
    (own : owned d.stack a = (d.model named).owned (Machine.gpr s.cpu) s.cpu.sp) : Tabled ts d.stack a := by
  intro t ht
  have at' := entry.statics _ (List.mem_map_of_mem (tables t ht))
  have input := tables.input (s := s) ht
  rw [mem, syms]
  refine ⟨at', (entry.whole _ (List.mem_append_left _ input)).le, fun w hw => ?_⟩
  replace hw : w ∈ (d.owned s.cpu).map Buffer.region := owned_region (named := named) ▸ own ▸ hw
  obtain ⟨w, mw, rfl⟩ := List.mem_map.mp hw
  exact entry.inputs _ input w mw

/-- The result of a Rust call of the release words, from VG's contract of the program they are. -/
theorem Released.spec (call : Sound (d.callWith rust code value copies link ok)) (run : VgRuns prog d.stack pre post)
    (words : Released code prog) (tables : Tables d.statics (statics ++ vgTables prog)) (named : d.Named)
    (enter : ∀ a, Entered statics (d.model named).toOperands a →
      (∀ c ∈ copies, a.gpr (taint.regOf c.1) = a.gpr (taint.regOf c.2)) → pre a)
    (fn : code.inline = false := by rfl) (clobbers : d.clobbers = volatile := by rfl)
    (vectors : d.vectors = volatileV := by rfl)
    (indices : ∀ c ∈ copies, (taint.regOf c.1).index = c.1.val ∧ (taint.regOf c.2).index = c.2.val := by decide) :
    Aeneas.Std.WP.spec rust fun r => ∃ a b out, Entered statics (d.model named).toOperands a ∧ post a b ∧
      (d.model named).Returned a.gpr b.mem out ∧ r = value out (Returns.read (b.gpr .x1 ++ b.gpr .x0)) := by
  refine call _ fun s ⟨hs, same⟩ => ?_
  have model := hs.model (named := named)
  let m : ArmPilot.Routine.Running := ⟨s.model, s.cpu⟩
  let a := ArmPilot.Routine.describe m (refs (d.model named).args (Machine.gpr s.cpu) ++ Abi.constRegions s.image.symbols statics)
    (refMuts (d.model named).args (Machine.gpr s.cpu))
  have tabled : Tabled (statics ++ vgTables prog) d.stack a := tabled_of hs tables rfl rfl rfl
  have entered : Entered statics (d.model named).toOperands a :=
    ⟨model.toPassed, rfl, rfl, hs.room, fun r hr => (model.whole r hr).le,
      fun t ht => tabled t (List.mem_append_left _ ht)⟩
  have admits := hs.admits (named := named)
  have granted : Granted s.model (vgTables prog) d.stack a := {
    reads p hp := by
      obtain ⟨r, mem, has⟩ := hp
      rcases List.mem_append.mp mem with mem | mem
      · exact admits.loads p ⟨r, List.mem_append_left _ (List.mem_append_left _ mem), has⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
        exact tables.loads hs (List.mem_append_left _ ht) ⟨_, List.mem_singleton_self _, has⟩
    owned p hp := ⟨admits.loads p (hp.imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩), admits.stores p hp⟩
    constants t ht _ hp := tables.loads hs (List.mem_append_right _ ht) hp }
  obtain ⟨u, b, ⟨-, ⟨pcs, path⟩, exit⟩, related, post, keeps⟩ := run m a (words.loaded hs.loaded) (ArmPilot.Routine.describe_related ..) rfl hs.align
    (fun t ht => tabled t (List.mem_append_right _ ht)) granted (enter a entered fun c hc => by
      change s.cpu.x (taint.regOf c.1).index = s.cpu.x (taint.regOf c.2).index
      rw [(indices c hc).1, (indices c hc).2, same c hc])
  refine ⟨pcs, { s with cpu := u.cpu }, ⟨path, ?_⟩, .of_preserves (named := named) keeps clobbers vectors, ?_⟩
  · change u.cpu.pc = code.exit s.cpu
    rw [Code.exit, fn]
    exact exit
  · rintro r ⟨out, returned, rfl⟩
    refine ⟨a, b, out, entered, post, ?_, ?_⟩
    · rw [← related.mem]
      exact returned.trans ((contents_region _ _).symm.trans (congrArg _ (outputs_region (named := named)).symm))
    · rw [← related.gpr, ← related.gpr]
      rfl

end rind.aarch64.aapcs64
