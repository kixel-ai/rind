module
public import Rind.Aarch64.Aapcs64ResultProof
public import Rind.Aarch64.Dit
public import Rind.Aarch64.SailRun
@[expose] public section

/-!
# Functions that call others, from the calling rule to our instruction model

`Sound.sail` reads a program that needs only its own words. A function that
calls others also needs theirs, each at its symbol, and its exit state depends
on where they are, since a callee may leave its return address below the stack
pointer. So a proof here gives a run of each loaded machine, as `Paired` states
it, and `Sound.sailCalls` hands it to the rule.
-/

open VG VG.AArch64 Rind.AArch64 ArmPilot ArmPilot.Routine rind.abi
open rind.aarch64.asm (S I)
namespace rind.aarch64.aapcs64

/-- The release words are `prog`'s, with those of each function it calls, directly or through another. -/
def Built (code : Code) (prog : Prog I) : Bool :=
  decide ((object code.body).emitted = function prog) &&
    prog.calls.all fun x => code.callees.any fun f => f.1 == x.1 && decide ((object f.2).emitted = function x.2)

theorem Built.words {code : Code} {prog : Prog I} (h : Built code prog = true) : object code.body = ⟨function prog⟩ :=
  congrArg Object.mk (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)

theorem Built.loaded {code : Code} {prog : Prog I} (h : Built code prog = true) {im : Image} {p : BitVec 64}
    (at' : code.Loaded im p) : LoadedCalls im.model prog p where
  toLinkedCode := Built.words h ▸ at'.body.linked
  callee x hx := by
    obtain ⟨f, hf, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 x hx)
    obtain ⟨sym, words⟩ := Bool.and_eq_true_iff.mp eq
    have held := (at'.callees f hf).linked
    rwa [show object f.2 = ⟨function x.2⟩ from congrArg Object.mk (of_decide_eq_true words), eq_of_beq sym] at held

variable {α β ρ : Type} [Layout β] [Returns ρ] {d : CallDesc β} {copies : List (Fin 31 × Fin 31)}
  {rust : Aeneas.Std.Result α} {code : Code} {value : β → ρ → α} {link : Linkable code d.statics = true}
  {ok : Copied d copies = true} {prog : Prog I}

/-- What a proof about `prog` shows of a call: from every entry state, each loaded machine has a run to its link that
keeps the frame, and whatever Rust reads at its end has `Q`. `statics` gives where Rust aligns each. -/
def Returning (d : model.CallDesc β) (prog : Prog I) (statics : List (String × Nat)) (copies : List (Reg × Reg))
    (Q : β → ρ → Prop) : Prop :=
  ∀ {im : ArmPilot.Routine.Image} {a : Machine} {s : S}, LoadedCalls im prog a.pc → RindRelated s a →
    s.vg.syms = im.symbols → model.Entry d s → (∀ c ∈ copies, s.vg.gpr c.1 = s.vg.gpr c.2) →
    (∀ t ∈ statics, (s.vg.syms t.1).toNat % t.2 = 0) →
    ∃ P : S → Prop, Paired im.Runs a a P P ∧ ∀ u, P u → model.Frame d s u ∧
      ∀ b, d.Returned s.vg.gpr u.vg.mem b → Q b (Returns.read (u.vg.gpr .x1 ++ u.vg.gpr .x0))

/-- As `Sound.sailWith`, for a function that calls others. -/
theorem _root_.rind.abi.Sound.sailCalls (sound : Sound (d.callWith rust code value copies link ok))
    (built : Built code prog = true) {Q : α → Prop} (named : d.Named := by rfl) (fn : code.inline = false := by rfl)
    (indices : ∀ c ∈ copies, (taint.regOf c.1).index = c.1.val ∧ (taint.regOf c.2).index = c.2.val := by decide)
    (run : Returning (d.model named) prog (d.statics.map fun t => (t.symbol, t.align))
      (copies.map fun c => (taint.regOf c.1, taint.regOf c.2)) fun b r => Q (value b r)) :
    Aeneas.Std.WP.spec rust Q := by
  refine sound Q fun s ⟨entry, same⟩ => ?_
  obtain ⟨P, ⟨pcs, _, x, _, u, _, path, _, rel, _, post, _, ret, _, log, _⟩, done⟩ :=
    run (im := s.image.model) (Built.loaded built entry.loaded) describe_related rfl (entry.model (named := named))
      (fun c hc => by
        obtain ⟨c, mem, rfl⟩ := List.mem_map.mp hc
        simpa only [describe, (indices c mem).1, (indices c mem).2] using same c mem)
      fun t ht => by
        obtain ⟨t, mem, rfl⟩ := List.mem_map.mp ht
        exact (entry.statics _ (List.mem_map_of_mem mem)).2
  obtain ⟨frame, out⟩ := done u post
  refine ⟨pcs, ⟨s.image, x⟩, ⟨.of_model path, ?_⟩, .of_model frame rel log.x18, ?_⟩
  · change x.pc = code.exit s.cpu
    rw [Code.exit, fn]
    exact ret
  · rintro r ⟨b, back, rfl⟩
    have := out b (returned_model rel back)
    rwa [← rel.gpr, ← rel.gpr] at this

/-- As `constant_time`, for a function that calls others. -/
theorem calls_constant_time (built : Built code prog = true) {Pre : S → Prop} {PubM : Machine → Machine → Prop}
    (h : ∀ {im : ArmPilot.Routine.Image} {a b : Machine} {s u : S}, LoadedCalls im prog a.pc → b.pc = a.pc →
      Pre s → Pre u → RindRelated s a → RindRelated u b → s.vg.syms = im.symbols → u.vg.syms = im.symbols → PubM a b →
      ∃ P Q, Paired im.Runs a b P Q) (fn : code.inline = false := by rfl) :
    code.ConstantTime (Described Pre) PubM := by
  rintro im a b loaded pc ⟨s, rel, sym, pre⟩ ⟨u, rel', sym', pre'⟩ same
  obtain ⟨_, _, pcs, data, x, y, _, _, run, run', _, _, _, _, link, link', log, log'⟩ :=
    h (Built.loaded built loaded) pc pre pre' rel rel' sym sym' same
  refine ⟨pcs, data, x, y, ⟨.of_model run, ?_⟩, ⟨.of_model run', ?_⟩, log.trace, log'.trace⟩ <;> rw [Code.exit, fn]
  · exact link
  · exact link'

end rind.aarch64.aapcs64
