module
public import Rind.Aarch64.Aapcs64
public import Rind.Aarch64.CodeObject
public import Rind.Aarch64.ModelCallProof
public import Rind.Aarch64.Taint
public import Rind.CallDescProof
import Mathlib.Tactic.IntervalCases
@[expose] public section

/-!
# From the calling rule to our instruction model

The rule names ArmPilot's machine, the words of the release build and registers by
number. Proofs about a routine read RindIsa's state. `Sound.sail` and
`Sound.sailBlock` give such a proof the rule it needs once the kernel has
compared the program it is about with the release words, and `Sound.words` one
that reads the machine itself.
-/

open VG VG.AArch64 Rind.AArch64 ArmPilot ArmPilot.Routine rind.abi
open rind.aarch64.asm (S I)
namespace rind.aarch64.aapcs64

/-! ## Buffers and regions -/

def Buffer.region (b : Buffer) : Region := ⟨b.base, b.len⟩

variable {R R' : Type}

theorem shared_region (f : R → R') (args : List (R × Arg)) (g : R' → BitVec 64) :
    refs (args.map fun a => (f a.1, a.2)) g = (shared args (g ∘ f)).map Buffer.region := by
  induction args with
  | nil => rfl
  | cons a l ih => obtain ⟨r, a⟩ := a; cases a <;> simp_all [refs, shared, Buffer.region]

theorem writable_region (f : R → R') (args : List (R × Arg)) (g : R' → BitVec 64) :
    refMuts (args.map fun a => (f a.1, a.2)) g = (writable args (g ∘ f)).map Buffer.region := by
  induction args with
  | nil => rfl
  | cons a l ih => obtain ⟨r, a⟩ := a; cases a <;> simp_all [refMuts, writable, Buffer.region]

theorem shared_eq (args : List (R × Arg)) (g : R → BitVec 64) :
    refs args g = (shared args g).map Buffer.region := by
  simpa using shared_region id args g

theorem contents_region (m : Mem) (bs : List Buffer) :
    abi.contents m (bs.map Buffer.region) = held m bs := by
  simp [abi.contents, held, List.flatMap_map, Buffer.region]

theorem writable_congr {args : List (R × Arg)} {g h : R → BitVec 64} (e : ∀ a ∈ args, g a.1 = h a.1) :
    writable args g = writable args h :=
  List.filterMap_congr fun a ha => by rcases a with ⟨r, _ | _ | _ | _ | _⟩ <;> simp [e _ ha]

theorem shared_congr {args : List (R × Arg)} {g h : R → BitVec 64} (e : ∀ a ∈ args, g a.1 = h a.1) :
    shared args g = shared args h :=
  List.filterMap_congr fun a ha => by rcases a with ⟨r, _ | _ | _ | _ | _⟩ <;> simp [e _ ha]

/-! ## A description over the model's registers -/

def gprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
  .x17, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x30]

def vecOf (i : Nat) : VReg := model.volatileV.getD i .v0

theorem vecOf_index (i : Nat) (h : i < 32) : (vecOf i).index = i := by interval_cases i <;> rfl
theorem regOf_reg (i : Nat) (h : i < 31) (h18 : i ≠ 18) (h29 : i ≠ 29) : (taint.regOf i).index = i := by
  interval_cases i <;> first | rfl | contradiction

variable {α : Type} [Layout α]

/-- The model has no x18 or x29, which hold no argument. -/
abbrev CallDesc.Named (d : CallDesc α) : Prop :=
  (d.args.map (·.1)).all (fun r => decide (r.val ≠ 18 ∧ r.val ≠ 29)) = true

theorem CallDesc.Named.index {d : CallDesc α} (h : d.Named) {a} (ha : a ∈ d.args) :
    (taint.regOf a.1.val).index = a.1.val := by
  have := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map_of_mem ha))
  exact regOf_reg _ a.1.isLt this.1 this.2

/-- The same call, as a proof about RindIsa's state reads it. -/
def CallDesc.model (d : CallDesc α) (named : d.Named := by rfl) : model.CallDesc α where
  args := d.args.map fun a => (taint.regOf a.1, a.2)
  stack := d.stack
  clobbers := gprs.filter fun r => d.clobbers.any (·.val == r.index)
  vectors := model.volatileV.filter fun r => d.vectors.any (·.val == r.index)
  statics := d.statics.map fun t => (t.symbol, t.bytes)
  regs := by
    have distinct := d.regs
    rw [List.map_map]
    refine (List.pairwise_map.mp distinct).imp_of_mem ?_ |> List.pairwise_map.mpr
    intro a b ha hb ne eq
    exact ne (Fin.ext ((named.index ha).symm.trans ((congrArg Reg.index eq).trans (named.index hb))))
  fits := by
    have near := d.near
    have room := d.room
    rw [List.map_map]
    change _ ∧ d.stack + (d.args.map (·.2.room)).sum ≤ _
    omega
  onto m g := by
    obtain ⟨r, h⟩ := d.onto m fun i => g (taint.regOf i)
    refine ⟨r, h.trans ?_⟩
    rw [writable_region (fun i : Fin 31 => taint.regOf i), contents_region]
    rfl
variable {d : CallDesc α} {named : d.Named}

theorem CallDesc.model_tables : (d.model named).tables = d.statics.map fun t => (t.symbol, .ref t.bytes) := by
  simp [CallDesc.model, model.CallDesc.tables, Function.comp_def]

theorem tables_shared (syms : String → BitVec 64) :
    refs (d.model named).tables syms = (shared d.tables syms).map Buffer.region := by
  rw [CallDesc.model_tables, shared_eq, CallDesc.tables, shared, shared, List.filterMap_map, List.filterMap_map]
  rfl

/-- The state that describes a machine in a call. -/
def describe (d : CallDesc α) (named : d.Named) (s : Running) : S where
  x29 := s.cpu.x 29
  vg := {
    gpr r := s.cpu.x r.index
    sp := s.cpu.sp
    nf := s.cpu.nzcv.getLsbD 3
    zf := s.cpu.nzcv.getLsbD 2
    c := s.cpu.nzcv.getLsbD 1
    vf := s.cpu.nzcv.getLsbD 0
    dit := s.cpu.dit
    v r := (s.cpu.z r.index).setWidth 128
    mem := s.cpu.mem
    syms := s.image.symbols
    rd := refs (d.model named).args (fun r => s.cpu.x r.index) ++ refs (d.model named).tables s.image.symbols
    wr := (d.model named).owned (fun r => s.cpu.x r.index) s.cpu.sp }

variable {s : Running}

theorem describe_related : RindRelated (describe d named s) s.cpu where
  gpr _ := rfl
  sp := rfl
  nzcv := by
    simp only [flags, describe]
    generalize s.cpu.nzcv = f
    decide +revert
  dit := rfl
  low _ := rfl
  mem := rfl
  fp := rfl

theorem owned_region : (d.model named).owned (fun r => s.cpu.x r.index) s.cpu.sp =
    (d.owned s.cpu).map Buffer.region := by
  refine congrArg _ ((writable_region (fun i : Fin 31 => taint.regOf i) d.args _).trans (congrArg _ ?_))
  exact writable_congr fun a ha => congrArg s.cpu.x (named.index ha)

theorem outputs_region : refMuts (d.model named).args (fun r => s.cpu.x r.index) =
    (d.outputs s.cpu).map Buffer.region := (List.cons.inj owned_region).2

theorem inputs_region : refs (d.model named).args (fun r => s.cpu.x r.index) ++
    refs (d.model named).tables s.image.symbols = (d.inputs s).map Buffer.region := by
  rw [CallDesc.inputs, List.map_append, tables_shared]
  refine congrArg (· ++ _) ((shared_region (fun i : Fin 31 => taint.regOf i) d.args _).trans (congrArg _ ?_))
  exact shared_congr fun a ha => congrArg s.cpu.x (named.index ha)

theorem Entry.model {code : Code} (h : Entry d code s) : model.Entry (d.model named) (describe d named s) where
  args a ha := by
    obtain ⟨a, mem, rfl⟩ := List.mem_map.mp ha
    change a.2.At s.cpu.mem (s.cpu.x (taint.regOf a.1).index)
    rw [named.index mem]
    exact h.args a mem
  owned := by
    change ((d.model named).owned (fun r => s.cpu.x r.index) s.cpu.sp).Pairwise _
    rw [owned_region]
    exact List.pairwise_map.mpr h.owned
  shared r hr w hw := by
    have hr := List.mem_append_left (refs (d.model named).tables s.image.symbols) hr
    replace hr : r ∈ (d.inputs s).map Buffer.region := inputs_region (named := named) ▸ hr
    replace hw : w ∈ (d.owned s.cpu).map Buffer.region := owned_region (named := named) ▸ hw
    obtain ⟨r, mr, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, mw, rfl⟩ := List.mem_map.mp hw
    exact h.inputs r mr w mw
  align := h.align
  statics t ht := by
    rw [CallDesc.model_tables] at ht
    obtain ⟨t, mem, rfl⟩ := List.mem_map.mp ht
    exact ⟨(h.statics _ (List.mem_map_of_mem mem)).1, Nat.mod_one _⟩
  constant r hr w hw := by
    have hr := List.mem_append_right (refs (d.model named).args fun r => s.cpu.x r.index) hr
    replace hr : r ∈ (d.inputs s).map Buffer.region := inputs_region (named := named) ▸ hr
    replace hw : w ∈ (d.owned s.cpu).map Buffer.region := owned_region (named := named) ▸ hw
    obtain ⟨r, mr, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, mw, rfl⟩ := List.mem_map.mp hw
    exact h.inputs r mr w mw
  whole r hr := by
    have mem : r ∈ (d.inputs s ++ d.outputs s.cpu).map Buffer.region := by
      rw [List.map_append]
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (inputs_region (named := named) ▸ List.mem_append_left _ hr)
      · exact List.mem_append_right _ (outputs_region (named := named) ▸ hr)
    obtain ⟨b, held, rfl⟩ := List.mem_map.mp mem
    exact h.whole b held
  rd := rfl
  wr := rfl

theorem low_half (z : BitVec 2048) : (z.setWidth 128).extractLsb' 0 64 = z.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show i < 128 by omega]

/-- The model omits only x18, which the run itself keeps. -/
theorem Frame.of_model {u : S} {x : Machine} (h : model.Frame (d.model named) (describe d named s) u)
    (rel : RindRelated u x) (x18 : x.x 18 = s.cpu.x 18) : Frame d s.cpu x where
  x r hr := by
    by_cases e : r.val = 18
    · exact e ▸ x18
    by_cases f : r.val = 29
    · exact f ▸ rel.fp.trans (congrArg (·.2.1) h.rest)
    have index := regOf_reg r r.isLt e f
    have kept := h.gpr (taint.regOf r) fun m => hr (by
      obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (List.mem_filter.mp m).2
      rw [index] at eq
      exact Fin.ext (eq_of_beq eq) ▸ hq)
    rw [← rel.gpr, index] at kept
    exact kept.trans (congrArg s.cpu.x index)
  v r hr := by
    have index := vecOf_index r r.isLt
    have kept := h.v (vecOf r) fun m => hr (by
      obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp (List.mem_filter.mp m).2
      rw [index] at eq
      exact Fin.ext (eq_of_beq eq) ▸ hq)
    rw [← rel.low, index] at kept
    exact kept.trans (congrArg (fun i => (s.cpu.z i).setWidth 128) index)
  low r hr le := by
    have index := vecOf_index r (by omega)
    have kept := h.low (vecOf r) (by interval_cases r <;> decide)
    rw [← rel.low, index, low_half] at kept
    exact kept.trans ((low_half _).trans (congrArg (fun i => (s.cpu.z i).setWidth 64) index))
  sp := rel.sp.trans (congrArg (·.1) h.rest)
  dit := rel.dit.trans (congrArg (·.2.2) h.rest)
  mem p hp := by
    rw [rel.mem]
    refine h.mem p fun r hr => ?_
    replace hr : r ∈ (d.owned s.cpu).map Buffer.region := owned_region (named := named) ▸ hr
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hr
    exact hp r mem

theorem returned_model {u : S} {x : Machine} (rel : RindRelated u x) {r : α} (h : d.Returned s.cpu x r) :
    (d.model named).Returned (describe d named s).vg.gpr u.vg.mem r := by
  change bytes r = abi.contents u.vg.mem (refMuts (d.model named).args _)
  rw [← rel.mem]
  exact h.trans ((contents_region _ _).symm.trans (congrArg _ (outputs_region (named := named)).symm))

/-! ## The rule a proof about the model reads -/

variable {rust : Aeneas.Std.Result α} {code : Code} {link : Linkable code d.statics = true} {prog : Prog I}

theorem object_size {ps : List Piece} {ws rs} (h : (object ps).emitted = some (ws, rs)) :
    ws.length = (ps.map Piece.size).sum := by
  rw [← entries_length, ← (Prod.mk.inj (Option.some.inj h)).1, List.length_map]

theorem block_exit (words : object code.body = inlineObject prog) {p q : BitVec 64} (e : blockExit prog p = some q) :
    q = p + .ofNat 64 (4 * code.size) := by
  obtain ⟨⟨ws, rs⟩, enc, eq⟩ := Option.map_eq_some_iff.mp e
  change wordPc p ws.length = q at eq
  rw [← eq, pc_eq, object_size (congrArg Object.emitted words |>.trans enc)]
  rfl

/-- The kernel compares a program with the release words. -/
macro "release_words" : tactic => `(tactic| exact congrArg ArmPilot.Routine.Object.mk (by decide +kernel))

/-- `release_words` for a straight-line block that is too long to lay out word by word. -/
theorem plain_words {ps : List Piece} {is : List Rind.AArch64.Instr}
    (h : (object ps).emitted = (is.mapM plainWord).map fun ws => (ws, [])) : object ps = inlineObject (.block is) := by
  obtain ⟨ws, words, eq⟩ := Option.map_eq_some_iff.mp h.symm
  exact congrArg Object.mk ((plain_layout words).trans (congrArg some eq)).symm

/-- A function's rule, whatever else its call says of the entry and however Rust reads its result. -/
theorem sound_function {β : Type} {rust : Aeneas.Std.Result β} {entry : Running → Prop} {entry' : S → Prop}
    {out : Running → Running → β → Prop} {out' : S → S → β → Prop}
    (sound : Sound (⟨rust, code, entry, fun s u => Frame d s.cpu u.cpu, out⟩ : Call β))
    (words : object code.body = ⟨function prog⟩) (named : d.Named) (fn : code.inline = false)
    (enter : ∀ {s}, entry s → Entry d code s ∧ entry' (describe d named s))
    (returned : ∀ {s u x r}, RindRelated u x.cpu → out s x r → out' (describe d named s) u r) :
    Sound (⟨rust, prog, entry', model.Frame (d.model named), out'⟩ : SailCall β) := by
  refine fun P h => sound P fun s start => ?_
  obtain ⟨entry, start⟩ := enter start
  obtain ⟨t, u, run, frame, out⟩ := h _ start
  have loaded := entry.loaded.body.linked.toLoadedCode
  rw [words] at loaded
  obtain ⟨pcs, x, path, rel, link, x18⟩ := run (im := s.image.model) loaded describe_related rfl
  refine ⟨pcs, ⟨s.image, x⟩, ⟨.of_model path, ?_⟩, .of_model frame rel x18, fun r hr => out r (returned rel hr)⟩
  change x.pc = code.exit s.cpu
  rw [Code.exit, fn]
  exact link

/-- The rule for the release words of `prog`, a function that calls no other. -/
theorem _root_.rind.abi.Sound.sail (sound : Sound (d.call rust code link))
    (words : object code.body = ⟨function prog⟩ := by release_words) (named : d.Named := by rfl)
    (fn : code.inline = false := by rfl) :
    Sound ((d.model named).sail rust prog) :=
  sound_function sound words named fn (fun entry => ⟨entry, entry.model⟩) fun rel out => returned_model rel out

/-- An inline block's rule, however Rust reads its result. -/
theorem sound_block {β : Type} {rust : Aeneas.Std.Result β} {out : Running → Running → β → Prop}
    {out' : S → S → β → Prop} (sound : Sound (⟨rust, code, Entry d code, fun s u => Frame d s.cpu u.cpu, out⟩ : Call β))
    (words : object code.body = inlineObject prog) (named : d.Named) (block : code.inline = true)
    (returned : ∀ {s u x r}, RindRelated u x.cpu → out s x r → out' (describe d named s) u r) :
    Sound (⟨rust, prog, model.Entry (d.model named), model.Frame (d.model named), out'⟩ : SailBlockCall β) := by
  refine fun P h => sound P fun s entry => ?_
  obtain ⟨t, u, run, frame, out⟩ := h _ (entry.model (named := named))
  have loaded := entry.loaded.body.linked.toLoadedCode
  rw [words] at loaded
  obtain ⟨pcs, x, path, rel, link, x18⟩ := run (im := s.image.model) loaded describe_related rfl
  refine ⟨pcs, ⟨s.image, x⟩, ⟨.of_model path, ?_⟩, .of_model frame rel x18, fun r hr => out r (returned rel hr)⟩
  change x.pc = code.exit s.cpu
  rw [Code.exit, block]
  exact block_exit words link

/-- As `Sound.sail`, for an inline block. -/
theorem _root_.rind.abi.Sound.sailBlock (sound : Sound (d.call rust code link))
    (words : object code.body = inlineObject prog := by release_words) (named : d.Named := by rfl)
    (block : code.inline = true := by rfl) : Sound ((d.model named).sailBlock rust prog) :=
  sound_block sound words named block fun rel out => returned_model rel out

/-- As `Sound.sailBlock`, for a block that returns `reg`. -/
theorem _root_.rind.abi.Sound.sailBlockUsize {d : CallDesc Unit} {rust : Aeneas.Std.Result Aeneas.Std.Usize}
    {link : Linkable code d.statics = true} {reg : Fin 31} (sound : Sound (d.callUsize rust code reg link))
    (words : object code.body = inlineObject prog := by release_words) (named : d.Named := by rfl)
    (block : code.inline = true := by rfl) (index : (taint.regOf reg).index = reg := by rfl) :
    Sound ((d.model named).sailBlockUsize rust prog (taint.regOf reg)) :=
  sound_block sound words named block fun rel out => by
    rw [← rel.gpr, index]
    exact out

/-- What a proof about the machine itself keeps of an AAPCS64 function. -/
theorem Frame.of_preserves {x : Machine}
    (keeps : Preserves (fun p => InRegions ((d.model named).owned (s.cpu.x ·.index) s.cpu.sp) p 1) s.cpu x)
    (clobbers : d.clobbers = volatile) (vectors : d.vectors = volatileV) : Frame d s.cpu x where
  x r hr := by
    refine keeps.gpr r ?_ (by omega)
    rw [clobbers] at hr
    revert hr
    decide +revert
  v r hr := absurd (by rw [vectors]; exact List.mem_finRange r) hr
  low r hr le := keeps.vector r le hr
  sp := keeps.sp
  dit := keeps.dit
  mem p hp := by
    refine keeps.mem p (decide_eq_false fun ⟨r, hr, has⟩ => ?_)
    replace hr : r ∈ (d.owned s.cpu).map Buffer.region := owned_region (named := named) ▸ hr
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hr
    exact hp r mem has

/-- As `Sound.sail`, for a proof that reads the machine itself. -/
theorem _root_.rind.abi.Sound.words (sound : Sound (d.call rust code link)) {c : Object} (words : object code.body = c)
    (named : d.Named := by rfl) (fn : code.inline = false := by rfl) (clobbers : d.clobbers = volatile := by rfl)
    (vectors : d.vectors = volatileV := by rfl) : Sound ((d.model named).words rust c) := by
  refine fun P h => sound P fun s entry => ?_
  have loaded := entry.loaded.body.linked.toLoadedCode
  rw [words] at loaded
  obtain ⟨-, u, ⟨-, ⟨pcs, path⟩, link⟩, keeps, out⟩ :=
    h ⟨s.image.model, s.cpu⟩ ⟨loaded, (entry.model (named := named)).toHeld⟩
  refine ⟨pcs, ⟨s.image, u.cpu⟩, ⟨.of_model path, ?_⟩, .of_preserves keeps clobbers vectors, fun r hr => out r ?_⟩
  · change u.cpu.pc = code.exit s.cpu
    rw [Code.exit, fn]
    exact link
  · exact Eq.trans hr ((contents_region _ _).symm.trans (congrArg _ (outputs_region (named := named)).symm))

/-! ## Constant time -/

/-- A state that a proof allows describes the machine. -/
def Described (Pre : S → Prop) (s : Running) : Prop :=
  ∃ st, RindRelated st s.cpu ∧ st.vg.syms = s.image.symbols ∧ Pre st

/-- The machines hold the same values in these registers and in `sp`. -/
def Public (rs : List (Fin 31)) (a b : Machine) : Prop := (∀ r ∈ rs, a.x r = b.x r) ∧ a.sp = b.sp

theorem Public.gpr {rs : List (Fin 31)} {a b : Machine} {s u : S} (h : Public rs a b) (rel : RindRelated s a)
    (rel' : RindRelated u b) {r : Reg} (listed : rs.any (·.val == r.index) = true := by decide) :
    s.vg.gpr r = u.vg.gpr r := by
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp listed
  rw [← rel.gpr, ← rel'.gpr, ← eq_of_beq eq]
  exact h.1 q hq

theorem Public.sp {rs : List (Fin 31)} {a b : Machine} {s u : S} (h : Public rs a b) (rel : RindRelated s a)
    (rel' : RindRelated u b) : s.vg.sp = u.vg.sp := rel.sp.symm.trans (h.2.trans rel'.sp)

variable {Pre : S → Prop} {Pub : S → S → Prop} {PubM : Machine → Machine → Prop}

theorem constant_time (h : SailCT prog Pre Pub) (words : object code.body = ⟨function prog⟩)
    (pub : ∀ {s u a b}, RindRelated s a → RindRelated u b → s.vg.syms = u.vg.syms → PubM a b → Pub s u)
    (fn : code.inline = false := by rfl) : code.ConstantTime (Described Pre) PubM := by
  rintro im a b loaded pc ⟨s, rel, sym, pre⟩ ⟨u, rel', sym', pre'⟩ same
  have loaded := loaded.body.linked.toLoadedCode
  rw [words] at loaded
  obtain ⟨pcs, data, x, y, run, run', link, link', log, log'⟩ :=
    h loaded pc pre pre' (pub rel rel' (sym.trans sym'.symm) same) rel rel' sym sym'
  refine ⟨pcs, data, x, y, ⟨.of_model run, ?_⟩, ⟨.of_model run', ?_⟩, log, log'⟩ <;> rw [Code.exit, fn]
  · exact link.trans (rel.gpr .x30).symm
  · exact link'.trans (rel'.gpr .x30).symm

theorem block_constant_time (h : SailBlockCT prog Pre Pub) (words : object code.body = inlineObject prog)
    (pub : ∀ {s u a b}, RindRelated s a → RindRelated u b → s.vg.syms = u.vg.syms → PubM a b → Pub s u)
    (block : code.inline = true := by rfl) : code.ConstantTime (Described Pre) PubM := by
  rintro im a b loaded pc ⟨s, rel, sym, pre⟩ ⟨u, rel', sym', pre'⟩ same
  have loaded := loaded.body.linked.toLoadedCode
  rw [words] at loaded
  obtain ⟨pcs, data, x, y, run, run', link, link', log, log'⟩ :=
    h loaded pc pre pre' (pub rel rel' (sym.trans sym'.symm) same) rel rel' sym sym'
  refine ⟨pcs, data, x, y, ⟨.of_model run, ?_⟩, ⟨.of_model run', ?_⟩, log, log'⟩ <;> rw [Code.exit, block]
  · exact block_exit words link
  · exact pc ▸ block_exit words link'

theorem words_constant_time {c : Object} {Pre : ArmPilot.Routine.Running → Prop} (h : MachineCT c Pre PubM)
    (words : object code.body = c) (fn : code.inline = false := by rfl) :
    code.ConstantTime (fun s => Pre ⟨s.image.model, s.cpu⟩) PubM := by
  intro im a b loaded pc pre pre' same
  have loaded := loaded.body.linked.toLoadedCode
  rw [words] at loaded
  obtain ⟨pcs, data, x, y, run, run', link, link', log⟩ := h loaded pc pre pre' same
  refine ⟨pcs, data, x, y, ⟨.of_model run, ?_⟩, ⟨.of_model run', ?_⟩, log⟩ <;> rw [Code.exit, fn]
  · exact link
  · exact link'

end rind.aarch64.aapcs64
