module
public import Rind.CallBuffersProof
public import Rind.X86_64.Kraken.Block
public import Rind.X86_64.Kraken.Guard
public import Rind.X86_64.Kraken.Returns
public import VerifiedGarbage.TCB.X86_64.Target

/-!
# From a routine's contract to what Rust may conclude

`sound` takes a bound routine to the calling rule of `Rind.X86_64.Kraken.Call`.
A routine shows that its contract covers what a call passes, over the model's
states (`Entered`), and the kernel checks that the release's lines are its text
(`binds`). `possible` shows that a call with a description can happen.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open Aeneas.Std rind rind.abi rind.x86_64 rind.x86_64.kraken

/-! ## The release's lines are the routine's text -/

def return_ : Directive := .instr (.regular .W64 .W64 .ret)

/-- A piece whose branch goes to the label the release's line names. -/
def Piece.onto (p : Piece) (d : Directive) : Piece := match p, d with
  | .jcc c _ n, .instr (.regular _ _ (.jcc _ target)) => .jcc c target n
  | .jmp _ n, .instr (.regular _ _ (.jmp (.rel (.sub (.label target) _)))) => .jmp target n
  | p, _ => p

/-- A text with the release's labels for its own. Nothing rests on it: `binds`
checks what it returns. -/
def Text.relabel : Text → List Line → Text
  | _, [] => []
  | T, l :: ls => match l.directive with
    | .label n => .label n :: T.relabel ls
    | d => match T.dropWhile (·.size == 0) with
      | [] => []
      | p :: T => p.onto d :: Text.relabel T ls

/-- The lines are the text and then `rest`. -/
def Text.lines (rest : List Line → Bool) : Text → List Line → Bool
  | [], ls => rest ls
  | p :: T, l :: ls => decide (l.directive = p.directive) && l.size == p.size && Text.lines rest T ls
  | _ :: _, [] => false

theorem Text.lines_get {rest} {T : Text} {ls : List Line} (h : T.lines rest ls = true) :
    (∀ (n : Nat) (p : Piece), T[n]? = some p → ∃ l : Line, ls[n]? = some l ∧ l.directive = p.directive ∧ l.size = p.size) ∧
      rest (ls.drop T.length) = true ∧ T.length ≤ ls.length := by
  fun_induction Text.lines rest T ls with
  | case1 ls => exact ⟨fun _ _ h => (nomatch h), h, Nat.zero_le _⟩
  | case2 p T l ls ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨pieces, tail, short⟩ := ih h.2
    refine ⟨fun n q hq => ?_, tail, Nat.succ_le_succ short⟩
    cases n with
    | zero => obtain rfl := Option.some.inj hq; exact ⟨l, rfl, h.1⟩
    | succ n => exact pieces n q hq
  | case3 => cases h

/-- A return, and nothing after it. -/
def returns_ : List Line → Bool
  | [l] => decide (l.directive = return_)
  | _ => false

theorem returns_get {ls : List Line} (h : returns_ ls = true) : ∃ l, ls[0]? = some l ∧ l.directive = return_ := by
  unfold returns_ at h
  split at h
  · exact ⟨_, rfl, of_decide_eq_true h⟩
  · cases h

/-- Whether the release's lines are a text that runs `code`, which calls nothing, and then `rest`. -/
def bindsTo (rest : List Line → Bool) (N : Needs) (code : VG.Prog isa) (ls : List Line) : Bool :=
  let T := (text code).relabel ls
  T.lines rest ls && T.unaligned && T.runs N [] code

/-- The lines are a function's: its text and a return. -/
abbrev binds := bindsTo returns_

theorem Text.sits {rest} {T : Text} {ls : List Line} (same : T.lines rest ls = true) (plain : T.unaligned = true)
    {prog : Program} [Kraken.WellFormedLayout prog] {n : Nat} (held : Holds ls prog n) : Sits T prog n := by
  obtain ⟨pieces, -⟩ := Text.lines_get same
  refine ⟨fun h => ?_, fun h => ?_, fun {i size} h m _ => ?_⟩
  · obtain ⟨l, hl, d, _⟩ := pieces _ _ h
    exact d ▸ (held _ _ hl).1
  · obtain ⟨l, hl, _, size⟩ := pieces _ _ h
    exact size ▸ (held _ _ hl).2
  · rw [eq_of_beq (List.all_eq_true.mp plain _ h), Nat.mod_one]

theorem Text.whole {T : Text} {ls : List Line} (same : T.lines returns_ ls = true) (plain : T.unaligned = true)
    {prog : Program} [Kraken.WellFormedLayout prog] {n : Nat} (held : Holds ls prog n) : Whole T prog n := by
  refine ⟨Text.sits same plain held, ?_⟩
  obtain ⟨-, tail, -⟩ := Text.lines_get same
  obtain ⟨l, there, ret⟩ := returns_get tail
  rw [List.getElem?_drop, Nat.add_zero] at there
  exact (held _ _ there).1.trans (congrArg some ret)

/-! ## A call as the model sees it -/

/-- Kraken's numbering back in VG's. -/
def gprOf : Reg64 → Gpr
  | .rax => .rax | .rcx => .rcx | .rdx => .rdx | .rbx => .rbx
  | .rsp => .rsp | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

theorem reg_gprOf (r : Reg64) : reg (gprOf r) = r := by cases r <;> rfl
theorem gprOf_reg (r : Gpr) : gprOf (reg r) = r := by cases r <;> rfl

/-- What each place holds in the model. -/
def place (s : State) : Place → VG.Addr
  | .reg r => s.vg.gpr (gprOf r)
  | .symbol label => s.vg.syms label

variable {α : Type} [rind.abi.Layout α]

/-- The call over the model's regions. -/
def _root_.rind.x86_64.kraken.CallDesc.model (d : CallDesc α) : Operands Place α where
  args := d.args
  stack := d.stack
  clobbers := volatile.map .reg
  regs := d.regs
  fits := by have := d.room; omega
  onto m g := (d.onto m g).imp fun _ h => h.trans ((contents_region _ _).symm.trans (by rw [writable_eq]))

section Regions
variable [Kraken.Labels] {d : CallDesc α} {k : MachineData} {ra : Int64}

theorem own_region : (d.own k).map Buffer.region = d.model.owned (Place.at k) (k.regs.get64 .rsp) :=
  congrArg _ (writable_eq _ _).symm

theorem inputs_region : (d.inputs k).map Buffer.region = ⟨k.regs.get64 .rsp, 8⟩ :: refs d.args (Place.at k) :=
  congrArg _ (shared_eq _ _).symm

/-- A function starts as a block does, with its return address on the stack. -/
theorem _root_.rind.x86_64.kraken.Entry.start (e : Entry d k ra) : d.Start k :=
  ⟨e.args, e.own, fun r hr => e.inputs r (.tail _ hr), fun b hb => e.mapped b (.tail _ hb), e.df⟩

theorem _root_.rind.x86_64.kraken.CallDesc.Start.passed (e : d.Start k) :
    d.model.Passed (Place.at k) (k.regs.get64 .rsp) (kraken.memory k) := by
  refine ⟨e.args, own_region (d := d) ▸ List.pairwise_map.mpr e.own, ?_⟩
  change ∀ r ∈ refs d.args (Place.at k), ∀ w ∈ d.model.owned (Place.at k) (k.regs.get64 .rsp), r.Disjoint w
  rw [shared_eq, ← own_region (d := d)]
  exact List.forall_mem_map.mpr fun r hr => List.forall_mem_map.mpr fun w hw => e.inputs r hr w hw

theorem _root_.rind.x86_64.kraken.CallDesc.Start.regions (e : d.Start k) :
    ∀ r ∈ refs d.args (Place.at k) ++ d.model.owned (Place.at k) (k.regs.get64 .rsp),
      r.base.toNat + r.len < 2 ^ 64 ∧ ∀ x, r.Contains x 1 → x ∈ k.dmem := by
  rw [shared_eq, ← own_region (d := d), ← List.map_append]
  exact List.forall_mem_map.mpr e.mapped

end Regions

/-- `s` starts the code: `rd` and `wr` hold exactly what is passed, and the
stack pointer may move `d.stack` bytes down. -/
structure Started (d : CallDesc α) (s : State) : Prop extends d.model.Passed (place s) (s.vg.gpr .rsp) s.vg.mem where
  lo : s.lo.toNat + d.stack = (s.vg.gpr .rsp).toNat
  rd : s.vg.rd = refs d.args (place s)
  wr : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: refMuts d.args (place s)
  fits : ∀ r ∈ refs d.args (place s) ++ d.model.owned (place s) (s.vg.gpr .rsp), r.base.toNat + r.len < 2 ^ 64

/-- `s` is an entry of the call: `rd` and `wr` hold exactly its buffers, and
the stack pointer may move `d.stack` bytes down. -/
structure Entered (d : CallDesc α) (s : State) : Prop extends d.model.Passed (place s) (s.vg.gpr .rsp) s.vg.mem where
  lo : s.lo.toNat + d.stack = (s.vg.gpr .rsp).toNat
  rd : s.vg.rd = refs d.args (place s)
  wr : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: refMuts d.args (place s)
  apart : ∀ r ∈ d.model.owned (place s) (s.vg.gpr .rsp), VG.Region.Disjoint ⟨s.vg.gpr .rsp, 8⟩ r
  fits : ∀ r ∈ ⟨s.vg.gpr .rsp, 8⟩ :: refs d.args (place s) ++ d.model.owned (place s) (s.vg.gpr .rsp),
    r.base.toNat + r.len < 2 ^ 64

theorem Entered.started {d : CallDesc α} {s : State} (e : Entered d s) : Started d s :=
  { e with fits := fun r hr => e.fits r (.tail _ hr) }

private theorem down {sp : VG.Addr} {n : Nat} (small : n < 2 ^ 64) (fits : (sp - BitVec.ofNat 64 n).toNat + n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat + n = sp.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at fits ⊢
  omega

section Source
variable (d : CallDesc α) (prog : Program) [Kraken.WellFormedLayout prog] (k : MachineData)

/-- The state a call starts in, with every flag unknown. -/
def source : State :=
  letI := prog.toExecutable.labels
  { lo := k.regs.get64 .rsp - BitVec.ofNat 64 d.stack
    vg :=
      { gpr := fun r => k.regs.get64 (reg r)
        cf := none, zf := none, sf := none, of := none
        xmm := fun r => (k.zmms.get512 (vec r)).extractLsb' 0 128
        ymmHi := fun r => (k.zmms.get512 (vec r)).extractLsb' 128 128
        zmmHi := fun r => (k.zmms.get512 (vec r)).extractLsb' 256 256
        ymmH := fun r => (k.zmms.get512 (high r)).extractLsb' 0 256
        zmmHiH := fun r => (k.zmms.get512 (high r)).extractLsb' 256 256
        mem := kraken.memory k
        rd := refs d.args (Place.at k)
        wr := ⟨k.regs.get64 .rsp, 0⟩ :: refMuts d.args (Place.at k)
        syms := addresses prog } }

theorem place_source : letI := prog.toExecutable.labels; place (source d prog k) = Place.at k := by
  funext p
  cases p with
  | reg r => change k.regs.get64 (reg (gprOf r)) = _; rw [reg_gprOf]; rfl
  | symbol => rfl

theorem memory_bytes : Bytes (kraken.memory k) k.dmem := by
  intro a b h
  simp only [kraken.memory, h, Option.map_some, Option.getD_some]

variable {d prog k} {ra : Int64}

theorem Started.of (e : letI := prog.toExecutable.labels; d.Start k) : Started d (source d prog k) := by
  let _ := prog.toExecutable.labels
  have same := place_source d prog k
  have fits := fun r hr => (e.regions r hr).1
  refine ⟨same ▸ e.passed, ?_, same ▸ rfl, same ▸ rfl, same ▸ fits⟩
  exact down d.model.fits.1 (fits ⟨k.regs.get64 .rsp - BitVec.ofNat 64 d.stack, d.stack⟩ (List.mem_append_right _ (.head _)))

theorem Entered.of (e : letI := prog.toExecutable.labels; Entry d k ra) : Entered d (source d prog k) := by
  let _ := prog.toExecutable.labels
  have same := place_source d prog k
  have start : Started d (source d prog k) := .of e.start
  refine { start with apart := fun w hw => ?_, fits := fun r hr => ?_ }
  · replace hw : w ∈ (d.own k).map Buffer.region := by rw [own_region]; exact same ▸ hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    exact e.inputs _ (.head _) b hb
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact (e.mapped _ (List.mem_append_left _ (.head _))).1
    · exact start.fits r hr

/-- Every byte the code may write is its own. -/
theorem Started.inside {s : State} (e : Started d s) : Inside (reach s) (d.model.owned (place s) (s.vg.gpr .rsp)) := by
  rintro x ⟨r, hr, c⟩
  have lo := e.lo
  simp only [reach, e.wr, List.mem_cons] at hr
  rcases hr with rfl | rfl | hr
  · refine ⟨_, .head _, ?_⟩
    have : s.lo = s.vg.gpr .rsp - BitVec.ofNat 64 d.stack := by
      have := d.model.fits.1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    change (x - (s.vg.gpr .rsp - BitVec.ofNat 64 d.stack)).toNat + 1 ≤ d.stack
    rw [← this]
    simp only [VG.Region.Contains] at c
    omega
  · simp [VG.Region.Contains] at c
  · exact ⟨r, .tail _ hr, c⟩

theorem Started.mapped (e : letI := prog.toExecutable.labels; d.Start k) : Mapped k.dmem (source d prog k) := by
  let _ := prog.toExecutable.labels
  have start : Started d (source d prog k) := .of e
  have same := place_source d prog k
  constructor
  · intro r hr x c
    rcases List.mem_append.mp hr with hr | hr
    · exact (e.regions r (List.mem_append_left _ hr)).2 x c
    · obtain ⟨w, hw, c⟩ := start.inside x ⟨r, hr, c⟩
      exact (e.regions w (List.mem_append_right _ (by rw [same] at hw; exact hw))).2 x c
  · intro r hr
    simp only [reach, start.rd, start.wr, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | rfl | hr
    · exact Nat.le_of_lt (start.fits r (List.mem_append_left _ hr))
    · have := start.lo
      dsimp only
      omega
    · exact Nat.le_of_lt (BitVec.isLt _)
    · exact Nat.le_of_lt (start.fits r (List.mem_append_right _ (.tail _ hr)))

theorem Started.related (e : letI := prog.toExecutable.labels; d.Start k) : Matches (source d prog k).vg k := by
  refine ⟨⟨fun _ => rfl, fun r => ?_, fun r => ?_, nofun, nofun, nofun, nofun⟩, memory_bytes k, (mapped e).regions⟩
  · simp only [source, VG.X86_64.State.zmm, VG.X86_64.State.ymm]
    generalize k.zmms.get512 (vec r) = v
    bv_decide
  · simp only [source]
    generalize k.zmms.get512 (high r) = v
    bv_decide

/-- The return address is where the model looks for it. -/
theorem Entered.called (e : letI := prog.toExecutable.labels; Entry d k ra) : Called (source d prog k) k ra := by
  let _ := prog.toExecutable.labels
  have start := Entered.of e
  obtain ⟨fit, slot⟩ := e.mapped _ (List.mem_append_left _ (.head _))
  refine ⟨?_, ⟨Nat.le_of_lt fit, fun i hi => slot _ (byte_mem hi)⟩, fun r hr x c c' => ?_⟩
  · have read := (read_bytes (kraken.memory k) (k.regs.get64 .rsp) 8).trans e.ret
    refine (BitVec.setWidth_eq _).trans (List.head_eq_of_cons_eq (t₁ := []) (le_inj (k := 8) (ys := [ra.toBitVec]) (by decide) ?_))
    simp only [le, List.flatMap_cons, List.flatMap_nil]
    exact congrArg (· ++ []) read
  · obtain ⟨w, hw, c'⟩ := start.started.inside x ⟨r, hr, c'⟩
    exact start.apart w hw x c c'

end Source

/-! ## The calling rule -/

theorem Returned.same {d : Operands Place α} {g : Place → VG.Addr} {m m' : VG.Mem} {r : α} (h : d.Returned g m r)
    (eq : ∀ w ∈ refMuts d.args g, ∀ x, w.Contains x 1 → m' x = m x) : d.Returned g m' r := by
  refine h.trans (List.flatMap_congr fun w hw => ?_)
  exact (memoryBytes_congr (eq w hw)).symm

section Ends
variable {N : Needs} {code : VG.Prog isa} {d : CallDesc α} {k : MachineData} {prog : Program}
  [Kraken.WellFormedLayout prog]

/-- Code that calls nothing and loads no static starts where the call does. -/
theorem Started.enters {T : Text} (S : Site N [] T) (plain : N.statics = []) (calls : code.calls = [])
    (e : letI := S.program.toExecutable.labels; d.Start k) : Enters S code (source d S.program k) k := by
  have none : S.linkage.regions = [] := by
    change VG.Abi.constRegions S.linkage.addr N.statics = []
    rw [plain]; rfl
  refine ⟨Started.related e, ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, fun _ => Started.mapped e⟩, leaf calls⟩
  · change ∀ c ∈ N.statics, _
    rw [plain]; exact fun _ h => nomatch h
  · rw [none]; exact fun _ h => nomatch h
  · change VG.Abi.constsHeld _ S.linkage.addr N.statics
    rw [plain]; exact fun _ h => nomatch h
  · rw [none]; exact fun _ h => nomatch h
  · rw [none]; exact fun _ h => nomatch h

/-- Where a path from the start ends, only the memory the code owns has
changed, and Rust reads from it what the model left. -/
theorem Started.ends (e : letI := prog.toExecutable.labels; d.Start k) {start U tr pc t}
    (path : Path k.dmem prog start (fed (source d prog k) U) tr pc t) :
    letI := prog.toExecutable.labels
    Eventually (step prog.toExecutable (d.own k))
      (fun out => (out.pc = pc ∧ out.data.df = false ∧
        ∀ x ∈ k.dmem, (∀ b ∈ d.own k, ¬ b.Has x) → out.data.dmem[x]? = k.dmem[x]?) ∧
        Related t.vg out.data ∧
        ∀ r, d.Returned k out.data r → d.model.Returned (place (source d prog k)) t.vg.mem r) ⟨k, start⟩ := by
  let _ := prog.toExecutable.labels
  let s := source d prog k
  have here : place s = Place.at k := place_source _ _ _
  have rel : Matches s.vg k := Started.related e
  have sub : Lent (reach (fed s U)) (d.own k) := fun x h => by
    obtain ⟨w, hw, has⟩ := (Started.of e).inside x h
    replace hw : w ∈ (d.own k).map Buffer.region := by rw [own_region]; exact here ▸ hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    exact ⟨b, hb, has⟩
  refine eventually_weaken _ _ _ _ ?_ (path.guarded (fun _ => id) (rel.fed U) sub)
  rintro ⟨out, _⟩ ⟨rfl, df, ext, rel'⟩
  have final : Bytes t.vg.mem out.dmem := rel'.bytes
  refine ⟨⟨rfl, df.trans e.df, fun x hx away => ?_⟩, rel'.toRelated, fun r returned => ?_⟩
  · have after := Std.ExtHashMap.getElem?_eq_some_getElem (ext x hx)
    have before := Std.ExtHashMap.getElem?_eq_some_getElem hx
    change out.dmem[x]? = _
    rw [after, before]
    refine congrArg some (UInt8.toBitVec_inj.mp ?_)
    refine (final _ _ after).trans (Eq.trans ?_ (rel.bytes _ _ before).symm)
    exact path.keeps.mem x fun r hr c => by
      obtain ⟨w, hw, c⟩ := sub x ⟨r, hr, c⟩
      exact away w hw c
  · change d.model.Returned (place s) _ _
    rw [here]
    have returned : d.model.Returned (Place.at k) (kraken.memory out) r :=
      returned.trans ((contents_region _ _).symm.trans (congrArg _ (writable_eq _ _).symm))
    refine Returned.same returned fun w hw x c => ?_
    have there := Std.ExtHashMap.getElem?_eq_some_getElem
      (ext x ((e.regions w (List.mem_append_right _ (.tail _ hw))).2 x c))
    rw [kraken.memory, there, Option.map_some, Option.getD_some]
    exact (final _ _ there).symm

end Ends

/-- What Rust may conclude from a bound routine that calls nothing: any fact of
the result that its contract gives at every entry the call has. -/
theorem sound {N : Needs} {code : VG.Prog isa} {Pre : State → Prop} {Post : State → State → Prop} {c : Call α}
    (called : Sound c) (routine : Returns N code Pre Post) (plain : N.statics = []) (calls : code.calls = [])
    (allow : c.code.all (allowed ·.directive) = true) (bound : binds N code c.code = true) {Q : α → Prop}
    (enter : ∀ s, Entered c.desc s → Pre s)
    (leave : ∀ s t, Entered c.desc s → Post s t →
      (∀ r ∈ VG.X86_64.calleeSaved, t.vg.gpr r = s.vg.gpr r) ∧
        ∀ r, c.desc.model.Returned (place s) t.vg.mem r → Q r) : WP.spec c.rust Q := by
  refine called Q ⟨allow, fun prog _ n held k ra entry => ?_⟩
  let _ := prog.toExecutable.labels
  simp only [bindsTo, Bool.and_eq_true] at bound
  obtain ⟨⟨same, unaligned⟩, runs⟩ := bound
  have whole := Text.whole same unaligned held
  let S : Site N [] ((text code).relabel c.code) := ⟨prog, inferInstance, n, whole.toSits, fun _ h => nomatch h⟩
  let s := source c.desc prog k
  have start : Entered c.desc s := .of entry
  have enters : Enters S code s k := Started.enters S plain calls entry.start
  obtain ⟨places⟩ := Text.places runs S
  obtain ⟨U, _, _, t, _, post, path⟩ :=
    (Entered.called entry).path routine.toGrounded routine.balanced whole enters (enter s start) places
  obtain ⟨saved, result⟩ := leave s _ start (routine.blind.post U post)
  refine eventually_weaken _ _ _ _ ?_ (Started.ends entry.start path)
  rintro ⟨out, _⟩ ⟨⟨rfl, df, mem⟩, rel, read⟩
  have regs (r) : out.regs.get64 (reg r) = (popped (fed s U) t).vg.gpr r := rel.gpr r
  refine ⟨⟨rfl, regs .rsp, fun r sp keep => ?_, mem, df⟩, fun r returned => result r (read r returned)⟩
  have ne : gprOf r ≠ .rsp := fun h => sp (by rw [← reg_gprOf r, h]; rfl)
  have := saved (gprOf r) (by cases r <;> simp_all [volatile, gprOf, VG.X86_64.calleeSaved])
  rw [← reg_gprOf r, regs]
  exact (ite_eq_right ne).trans this

/-! ## Every such call can happen -/

/-- Some program holds the code, with a machine that enters it as described,
and whatever the caller gets back is some result. -/
def _root_.rind.x86_64.kraken.Possible (c : Call α) : Prop :=
  (∃ (prog : Program) (_ : Kraken.WellFormedLayout prog) (n : Nat) (k : MachineData) (ra : Int64),
    Holds c.code prog n ∧ letI := prog.toExecutable.labels; Entry c.desc k ra) ∧
  ∀ [Kraken.Labels] (k : MachineData) (ra : Int64) (out : MachineState), Entry c.desc k ra → Frame c.desc k ra out →
    ∃ r, c.desc.Returned k out.data r

/-- Whether code links after the one symbol its call names, if any. -/
def links (sym : String) (ls : List Line) : Bool :=
  let ds := (.label sym, 0) :: ls.map fun l => (l.directive, l.size)
  ds.all (decide <| Fits ·) && decide ((ds.map Prod.snd).sum < 2 ^ 64) && decide (Kraken.Program.labels (lay ds)).Nodup

/-- Every address. -/
private def everywhere : List VG.Addr := (List.range (2 ^ 64)).map (BitVec.ofNat 64)

private theorem mem_everywhere (x : VG.Addr) : x ∈ everywhere :=
  List.mem_map.mpr ⟨x.toNat, List.mem_range.mpr x.isLt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

/-- `machine`'s memory. The equation keeps `everywhere` from being evaluated. -/
private theorem image_everywhere (m : VG.Mem) : ∃ d : DataMem, (∀ x, x ∈ d) ∧ Bytes m d :=
  ⟨image m everywhere, fun x => image_mem (mem_everywhere x), image_bytes m _⟩

theorem possible {c : Call α} (sym : String) (one : ∀ a ∈ c.desc.args, ∀ l, a.1 = .symbol l → l = sym)
    (ok : links sym c.code = true) : Possible c := by
  refine ⟨?_, fun _ _ _ _ _ => c.desc.onto _ _⟩
  simp only [links, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨fits, small⟩, unique⟩ := ok
  let d := c.desc
  have room := d.room
  -- Memory for the call with its return address as more stack, from address 0 up.
  let more : Operands Place α := { args := d.args, stack := d.stack + 8, clobbers := [], regs := d.regs
                                   onto := d.model.onto, fits := ⟨by omega, by omega⟩ }
  obtain ⟨g, m, passed, near⟩ := more.passed_near
  have whole : ∀ r ∈ refs d.args g ++ refMuts d.args g, r.base.toNat + r.len ≤ 2 ^ 64 := fun r hr =>
    (near _ [] (List.append_nil _).symm r hr).trans more.fits.2
  let start : Int64 := .ofBitVec (g (.symbol sym))
  let _ := lay.layout start fits small unique
  let prog := lay ((.label sym, 0) :: c.code.map fun l => (l.directive, l.size))
  let sp : VG.Addr := BitVec.ofNat 64 d.stack
  let cpu : Cpu := { gpr := fun r => if r = .rsp then sp else g (.reg (reg r)), cf := none, zf := none, sf := none
                     of := none, mem := m, rd := [], wr := [] }
  obtain ⟨dmem, all, bytes⟩ := image_everywhere m
  let k := machine cpu dmem
  refine ⟨prog, inferInstance, 1, k, .ofBitVec (m.read sp 8), fun i l h => ?_, ?_⟩
  · rw [Nat.add_comm]
    exact lay.here (start := start) (n := i + 1) fits (by rw [List.getElem?_cons_succ, List.getElem?_map, h]; rfl)
  let _ := prog.toExecutable.labels
  have reads : kraken.memory k = m := funext fun x => by
    have there := Std.ExtHashMap.getElem?_eq_some_getElem (all x)
    change (dmem[x]?.map UInt8.toBitVec).getD 0 = m x
    rw [there]
    exact bytes _ _ there
  have at_ : ∀ a ∈ d.args, Place.at k a.1 = g a.1 := by
    intro a ha
    cases h : a.1 with
    | reg r =>
      have ne : gprOf r ≠ .rsp := fun e => d.rsp a ha (by rw [h, ← reg_gprOf r, e]; rfl)
      have := (machine_related cpu dmem).gpr (gprOf r)
      rw [reg_gprOf] at this
      refine this.trans ((ite_eq_right ne).trans ?_)
      rw [reg_gprOf]
    | symbol l =>
      obtain rfl := one a ha l h
      have here := lay.here (start := start) (n := 0) fits rfl
      refine (named (prog := prog) here.1).symm.trans ?_
      have step : prog.toExecutable.program[0]? = some ⟨.label l, 0⟩ := by
        have at_ : prog[0]? = some (.label l) := here.1
        have size : Kraken.Layout.size (p := prog) 0 = 0 := here.2
        simp only [Kraken.Layout.apply, List.getElem?_mapIdx, at_, Option.map_some, size]
      simp only [span]
      rw [Kraken.Executable.addrOf_succ _ step, Kraken.Executable.addrOf_zero]
      exact (congrArg Int64.toBitVec (Int64.add_zero start)).trans (Int64.toBitVec_ofBitVec _)
  have stack : k.regs.get64 .rsp = sp := (machine_related cpu dmem).gpr .rsp
  have rs : refs d.args (Place.at k) = refs d.args g := refs_congr at_
  have ws : refMuts d.args (Place.at k) = refMuts d.args g := refMuts_congr at_
  have own : d.model.owned (Place.at k) (k.regs.get64 .rsp) = ⟨0#64, d.stack⟩ :: refMuts d.args g := by
    change (⟨k.regs.get64 .rsp - BitVec.ofNat 64 d.stack, d.stack⟩ :: refMuts d.args (Place.at k)) = _
    rw [stack, ws, BitVec.sub_self]
  -- The stack and the return address are what `more` takes for its stack.
  let low : VG.Region := ⟨0#64, d.stack + 8⟩
  have top : sp.toNat = d.stack := by rw [BitVec.toNat_ofNat]; omega
  have lowMuts : ∀ w ∈ refMuts d.args g, low.Disjoint w := by
    have := (List.pairwise_cons.mp passed.owned).1
    rwa [BitVec.sub_self] at this
  have lowRefs : ∀ r ∈ refs d.args g, r.Disjoint low := by
    intro r hr
    have := passed.shared r hr _ (.head _)
    rwa [BitVec.sub_self] at this
  have inStack (x) (h : (⟨0#64, d.stack⟩ : VG.Region).Contains x 1) : low.Contains x 1 := by
    simp only [VG.Region.Contains, low] at h ⊢; omega
  have inRet (x) (h : (⟨sp, 8⟩ : VG.Region).Contains x 1) : low.Contains x 1 ∧ ¬ (⟨0#64, d.stack⟩ : VG.Region).Contains x 1 := by
    simp only [VG.Region.Contains, low, BitVec.sub_zero, BitVec.toNat_sub x sp, top] at h ⊢; omega
  have ends (r) (h : r ∈ refs d.args g ++ refMuts d.args g) : r.base.toNat + r.len < 2 ^ 64 := by
    have := near d.args [] (List.append_nil _).symm r h
    change _ ≤ d.stack + 8 + _ at this
    omega
  refine ⟨?_, ?_, (List.pairwise_map (f := Buffer.region) (R := VG.Region.Disjoint)).mp ?_, ?_, ?_, rfl⟩
  · intro a ha
    rw [reads, at_ a ha]
    exact passed.args a ha
  · rw [reads, stack, Int64.toBitVec_ofBitVec, read_bytes]
  · rw [own_region, own]
    exact List.pairwise_cons.mpr ⟨fun w hw x h => lowMuts w hw x (inStack x h), (List.pairwise_cons.mp passed.owned).2⟩
  · suffices h : ∀ r ∈ (d.inputs k).map Buffer.region, ∀ w ∈ (d.own k).map Buffer.region, r.Disjoint w from
      fun r hr w hw => h _ (List.mem_map_of_mem hr) _ (List.mem_map_of_mem hw)
    rw [inputs_region, own_region, own, stack, rs]
    intro r hr w hw
    rcases List.mem_cons.mp hr with rfl | hr <;> rcases List.mem_cons.mp hw with rfl | hw
    · exact fun x h => (inRet x h).2
    · exact fun x h => lowMuts w hw x (inRet x h).1
    · exact fun x h h' => lowRefs r hr x h (inStack x h')
    · exact passed.shared r hr w (.tail _ hw)
  · suffices h : ∀ r ∈ (d.inputs k ++ d.own k).map Buffer.region, r.base.toNat + r.len < 2 ^ 64 from
      fun b hb => ⟨h _ (List.mem_map_of_mem hb), fun x _ => all x⟩
    rw [List.map_append, inputs_region, own_region, own, stack, rs]
    intro r hr
    simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with (rfl | hr) | rfl | hr
    · change sp.toNat + 8 < 2 ^ 64
      omega
    · exact ends r (List.mem_append_left _ hr)
    · exact Nat.lt_of_le_of_lt (Nat.zero_add _).le d.model.fits.1
    · exact ends r (List.mem_append_right _ hr)

/-- info: 'Rind.X86_64.Ground.possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms possible

/-- info: 'Rind.X86_64.Ground.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound

end Rind.X86_64.Ground
