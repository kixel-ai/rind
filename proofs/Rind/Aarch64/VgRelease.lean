module
public import Rind.Aarch64.Aapcs64ResultProof
public import Rind.Aarch64.VgCall
public import Rind.Aarch64.VgCallWitness
@[expose] public section

/-!
# VG's contracts under the calling rule

`Released.spec` is the rule over the release build's words for a function VG
proved. The kernel compares VG's program, and each function it calls, with
those words.
-/

open VG VG.AArch64 ArmPilot ArmPilot.Routine rind.abi
namespace rind.aarch64.aapcs64

/-- The release words are `prog`'s, and those of each function it calls. -/
structure Released (code : Code) (prog : Prog isa) : Prop where
  body : object code.body = vgObject prog
  callee : ∀ x ∈ prog.calls, ∃ ps, (x.1, ps) ∈ code.callees ∧ object ps = vgObject x.2

/-- The kernel compares each function's words once. -/
theorem Released.of {code : Code} {prog : Prog isa} (body : (object code.body).emitted = (vgObject prog).emitted)
    (callees : ∀ f ∈ code.callees, (prog.calls.lookup f.1).map (fun c => (vgObject c).emitted) = some (object f.2).emitted)
    (named : prog.calls.all fun x => (code.callees.map (·.1)).contains x.1) (one : OneBody prog) :
    Released code prog where
  body := congrArg Object.mk body
  callee x hx := by
    obtain ⟨f, hf, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp named x hx))
    have words := callees f hf
    rw [eq, List.map_inj_left.mp one x hx, Option.map_some] at words
    exact ⟨f.2, eq ▸ hf, congrArg Object.mk (Option.some.inj words).symm⟩

theorem Released.loaded {code : Code} {prog : Prog isa} (words : Released code prog) {im : Image} {p : BitVec 64}
    (loaded : code.Loaded im p) : LoadedVg im.model prog p := by
  refine ⟨words.body ▸ loaded.body.linked, fun x hx => ?_⟩
  obtain ⟨ps, mem, eq⟩ := words.callee x hx
  exact eq ▸ (loaded.callees _ mem).linked

/-- Each table `prog` reads is a static of the call. -/
def Tables (d : List Static) (ts : List (String × List (BitVec 64))) : Prop :=
  ∀ t ∈ ts, (⟨t.1, t.2.flatMap BitVec.toLEBytes, 64⟩ : Static) ∈ d

variable {α β ρ : Type} [Layout β] [Returns ρ] {rust : Aeneas.Std.Result α} {code : Code} {d : CallDesc β}
  {value : β → ρ → α} {copies : List (Fin 31 × Fin 31)} {link : Linkable code d.statics = true}
  {ok : Copied d copies = true} {prog : Prog isa} {statics : List (String × List (BitVec 64))} {pre : State → Prop}
  {post : State → State → Prop}

theorem tabled_of {s : Running} {a : State} {ts : List (String × List (BitVec 64))} {named : d.Named}
    (entry : Entry d code s) (tables : Tables d.statics ts) (mem : a.mem = s.cpu.mem)
    (syms : a.syms = s.image.symbols)
    (own : owned d.stack a = (d.model named).owned (Machine.gpr s.cpu) s.cpu.sp) : Tabled ts d.stack a := by
  intro t ht
  have at' := entry.statics _ (List.mem_map_of_mem (tables t ht))
  have len : (t.2.flatMap BitVec.toLEBytes).length = 8 * t.2.length := le_length (k := 8) t.2
  have input : (⟨s.image.symbols t.1, 8 * t.2.length⟩ : Buffer) ∈ d.inputs s := by
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, List.mem_map_of_mem (tables t ht), ?_⟩)
    simp only [Static.arg, len]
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
  let m : ArmPilot.Routine.Running := ⟨s.image.model, s.cpu⟩
  let a := ArmPilot.Routine.describe m (refs (d.model named).args (Machine.gpr s.cpu) ++ Abi.constRegions s.image.symbols statics)
    (refMuts (d.model named).args (Machine.gpr s.cpu))
  have tabled : Tabled (statics ++ vgTables prog) d.stack a := tabled_of hs tables rfl rfl rfl
  have entered : Entered statics (d.model named).toOperands a :=
    ⟨model.toPassed, rfl, rfl, hs.room, fun r hr => (model.whole r hr).le,
      fun t ht => tabled t (List.mem_append_left _ ht)⟩
  obtain ⟨u, b, ⟨-, ⟨pcs, path⟩, exit⟩, related, post, keeps⟩ := run m a (words.loaded hs.loaded) (ArmPilot.Routine.describe_related ..) rfl hs.align
    (fun t ht => tabled t (List.mem_append_right _ ht)) (enter a entered fun c hc => by
      change s.cpu.x (taint.regOf c.1).index = s.cpu.x (taint.regOf c.2).index
      rw [(indices c hc).1, (indices c hc).2, same c hc])
  refine ⟨pcs, ⟨s.image, u.cpu⟩, ⟨.of_model path, ?_⟩, .of_preserves (named := named) keeps clobbers vectors, ?_⟩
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
