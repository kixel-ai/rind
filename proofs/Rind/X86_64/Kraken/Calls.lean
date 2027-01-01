module
public import Rind.CallDescProof
public import Rind.X86_64.Kraken.Guard
public import Rind.X86_64.Kraken.Returns

/-!
# From a routine's contract to what Rust may conclude

`sound` takes a bound routine to the calling rule of `Rind.X86_64.Kraken.Call`.
A routine shows that its contract covers what a call passes, over the model's
states (`Entered`), and the kernel checks that the release's lines are its text
(`binds`). `possible` shows that a call with a description can happen.
`Block` and `MemoryBlock` have a `sound` and a `possible` of their own.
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

/-- The lines are the text and then `last`. -/
def Text.lines (last : List Directive) : Text → List Line → Bool
  | [], ls => decide (ls.map (·.directive) = last)
  | p :: T, l :: ls => decide (l.directive = p.directive) && l.size == p.size && Text.lines last T ls
  | _ :: _, [] => false

theorem Text.lines_get {last : List Directive} {T : Text} {ls : List Line} (h : T.lines last ls = true) :
    (∀ (n : Nat) (p : Piece), T[n]? = some p → ∃ l : Line, ls[n]? = some l ∧ l.directive = p.directive ∧ l.size = p.size) ∧
      (ls.drop T.length).map (·.directive) = last := by
  fun_induction Text.lines last T ls with
  | case1 ls => exact ⟨fun _ _ h => (nomatch h), of_decide_eq_true h⟩
  | case2 p T l ls ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨rest, after⟩ := ih h.2
    refine ⟨fun n q hq => ?_, after⟩
    cases n with
    | zero => obtain rfl := Option.some.inj hq; exact ⟨l, rfl, h.1⟩
    | succ n => exact rest n q hq
  | case3 => cases h

theorem Text.lines_length {last : List Directive} {T : Text} {ls : List Line} (h : T.lines last ls = true) :
    ls.length = T.length + last.length := by
  fun_induction Text.lines last T ls with
  | case1 ls => simp [← of_decide_eq_true h]
  | case2 p T l ls ih =>
    simp only [Bool.and_eq_true] at h
    rw [List.length_cons, List.length_cons, ih h.2, Nat.add_right_comm]
  | case3 => cases h

/-- Whether the release's lines are a text that runs `code`, which calls
nothing, and then `last`: a function's return, or nothing for an `asm!` block. -/
def binds (N : Needs) (code : VG.Prog isa) (ls : List Line) (last : List Directive := [return_]) : Bool :=
  let T := (text code).relabel ls
  T.lines last ls && T.unaligned && T.runs N [] code

theorem Text.sits {last : List Directive} {T : Text} {ls : List Line} (same : T.lines last ls = true)
    (plain : T.unaligned = true) {prog : Program} [Kraken.WellFormedLayout prog] {n : Nat} (held : Holds ls prog n) :
    Sits T prog n := by
  obtain ⟨pieces, -⟩ := Text.lines_get same
  refine ⟨fun h => ?_, fun h => ?_, fun {i size} h m _ => ?_⟩
  · obtain ⟨l, hl, d, _⟩ := pieces _ _ h
    exact d ▸ (held _ _ hl).1
  · obtain ⟨l, hl, _, size⟩ := pieces _ _ h
    exact size ▸ (held _ _ hl).2
  · rw [eq_of_beq (List.all_eq_true.mp plain _ h), Nat.mod_one]

theorem Text.whole {T : Text} {ls : List Line} (same : T.lines [return_] ls = true) (plain : T.unaligned = true)
    {prog : Program} [Kraken.WellFormedLayout prog] {n : Nat} (held : Holds ls prog n) : Whole T prog n := by
  refine ⟨Text.sits same plain held, ?_⟩
  obtain ⟨l, after, ret⟩ := List.map_eq_singleton_iff.mp (Text.lines_get same).2
  have last : ls[T.length]? = some l := by rw [← List.head?_drop, after]; rfl
  exact (held _ _ last).1.trans (congrArg some ret)

/-! ## A call as the model sees it -/

/-- Kraken's numbering back in VG's. -/
def gprOf : Reg64 → Gpr
  | .rax => .rax | .rcx => .rcx | .rdx => .rdx | .rbx => .rbx
  | .rsp => .rsp | .rbp => .rbp | .rsi => .rsi | .rdi => .rdi
  | .r8 => .r8 | .r9 => .r9 | .r10 => .r10 | .r11 => .r11
  | .r12 => .r12 | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

theorem reg_gprOf (r : Reg64) : reg (gprOf r) = r := by cases r <;> rfl
theorem gprOf_reg (r : Gpr) : gprOf (reg r) = r := by cases r <;> rfl

/-- Each of Kraken's vector registers is one of VG's. -/
theorem vector : ∀ r : RegMm, (∃ x, vec x = r) ∨ ∃ x, high x = r
  | .mm0 => .inl ⟨.xmm0, rfl⟩
  | .mm1 => .inl ⟨.xmm1, rfl⟩
  | .mm2 => .inl ⟨.xmm2, rfl⟩
  | .mm3 => .inl ⟨.xmm3, rfl⟩
  | .mm4 => .inl ⟨.xmm4, rfl⟩
  | .mm5 => .inl ⟨.xmm5, rfl⟩
  | .mm6 => .inl ⟨.xmm6, rfl⟩
  | .mm7 => .inl ⟨.xmm7, rfl⟩
  | .mm8 => .inl ⟨.xmm8, rfl⟩
  | .mm9 => .inl ⟨.xmm9, rfl⟩
  | .mm10 => .inl ⟨.xmm10, rfl⟩
  | .mm11 => .inl ⟨.xmm11, rfl⟩
  | .mm12 => .inl ⟨.xmm12, rfl⟩
  | .mm13 => .inl ⟨.xmm13, rfl⟩
  | .mm14 => .inl ⟨.xmm14, rfl⟩
  | .mm15 => .inl ⟨.xmm15, rfl⟩
  | .mm16 => .inr ⟨.xmm16, rfl⟩
  | .mm17 => .inr ⟨.xmm17, rfl⟩
  | .mm18 => .inr ⟨.xmm18, rfl⟩
  | .mm19 => .inr ⟨.xmm19, rfl⟩
  | .mm20 => .inr ⟨.xmm20, rfl⟩
  | .mm21 => .inr ⟨.xmm21, rfl⟩
  | .mm22 => .inr ⟨.xmm22, rfl⟩
  | .mm23 => .inr ⟨.xmm23, rfl⟩
  | .mm24 => .inr ⟨.xmm24, rfl⟩
  | .mm25 => .inr ⟨.xmm25, rfl⟩
  | .mm26 => .inr ⟨.xmm26, rfl⟩
  | .mm27 => .inr ⟨.xmm27, rfl⟩
  | .mm28 => .inr ⟨.xmm28, rfl⟩
  | .mm29 => .inr ⟨.xmm29, rfl⟩
  | .mm30 => .inr ⟨.xmm30, rfl⟩
  | .mm31 => .inr ⟨.xmm31, rfl⟩

/-- What each place holds in the model. -/
def place (s : State) : Place → VG.Addr
  | .reg r => s.vg.gpr (gprOf r)
  | .symbol label => s.vg.syms label

variable {α : Type} [rind.abi.Layout α]

/-- `s` is an entry of the call: `rd` and `wr` hold exactly its buffers, and
the stack pointer may move `d.stack` bytes down. -/
structure Entered (d : CallDesc α) (s : State) : Prop extends d.Passed (place s) (s.vg.gpr .rsp) s.vg.mem where
  lo : s.lo.toNat + d.stack = (s.vg.gpr .rsp).toNat
  rd : s.vg.rd = refs d.args (place s)
  wr : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: refMuts d.args (place s)
  apart : ∀ r ∈ d.owned (place s) (s.vg.gpr .rsp), VG.Region.Disjoint ⟨s.vg.gpr .rsp, 8⟩ r
  fits : ∀ r ∈ ⟨s.vg.gpr .rsp, 8⟩ :: refs d.args (place s) ++ d.owned (place s) (s.vg.gpr .rsp),
    r.base.toNat + r.len < 2 ^ 64

private theorem down {sp : VG.Addr} {n : Nat} (small : n < 2 ^ 64) (fits : (sp - BitVec.ofNat 64 n).toNat + n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat + n = sp.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at fits ⊢
  omega

/-- What a machine is in the model, with every flag unknown, for code that may
use this much stack and these regions. -/
def modelled (prog : Program) [Kraken.Layout prog] (k : MachineData) (lo : VG.Addr) (rd wr : List VG.Region) : State :=
  { lo
    vg :=
      { gpr := fun r => k.regs.get64 (reg r)
        cf := none, zf := none, sf := none, of := none
        xmm := fun r => (k.zmms.get512 (vec r)).extractLsb' 0 128
        ymmHi := fun r => (k.zmms.get512 (vec r)).extractLsb' 128 128
        zmmHi := fun r => (k.zmms.get512 (vec r)).extractLsb' 256 256
        ymmH := fun r => (k.zmms.get512 (high r)).extractLsb' 0 256
        zmmHiH := fun r => (k.zmms.get512 (high r)).extractLsb' 256 256
        mem := kraken.memory k
        rd, wr
        syms := addresses prog } }

theorem memory_bytes (k : MachineData) : Bytes (kraken.memory k) k.dmem := by
  intro a b h
  simp only [kraken.memory, h, Option.map_some, Option.getD_some]

theorem modelled_matches {prog : Program} [Kraken.Layout prog] {k : MachineData} {lo : VG.Addr} {rd wr : List VG.Region}
    (mapped : Mapped k.dmem (modelled prog k lo rd wr)) : Matches (modelled prog k lo rd wr).vg k := by
  refine ⟨⟨fun _ => rfl, fun r => ?_, fun r => ?_, nofun, nofun, nofun, nofun⟩, memory_bytes k, mapped.regions⟩
  · simp only [modelled, VG.X86_64.State.zmm, VG.X86_64.State.ymm]
    generalize k.zmms.get512 (vec r) = v
    bv_decide
  · simp only [modelled]
    generalize k.zmms.get512 (high r) = v
    bv_decide

/-- A mapped byte the model leaves alone, the machine leaves alone. -/
theorem Matches.kept {s t : Cpu} {k l : MachineData} (h : Matches s k) (h' : Matches t l) (ext : Extends k.dmem l.dmem)
    {x : VG.Addr} (hx : x ∈ k.dmem) (same : t.mem x = s.mem x) : l.dmem[x]? = k.dmem[x]? := by
  have after := Std.ExtHashMap.getElem?_eq_some_getElem (ext x hx)
  have before := Std.ExtHashMap.getElem?_eq_some_getElem hx
  rw [after, before]
  exact congrArg some (UInt8.toBitVec_inj.mp ((h'.bytes _ _ after).trans (same.trans (h.bytes _ _ before).symm)))

/-- What a machine that lends code `n` bytes of stack and these regions is in the model. -/
def lending (prog : Program) [Kraken.Layout prog] (k : MachineData) (n : Nat) (rd wr : List VG.Region) : State :=
  modelled prog k (k.regs.get64 .rsp - BitVec.ofNat 64 n) rd (⟨k.regs.get64 .rsp, 0⟩ :: wr)

/-- The code may take the whole of that stack and write nothing but it and `wr`,
all of which the machine maps. -/
theorem lending_mapped {prog : Program} [Kraken.Layout prog] {k : MachineData} {n : Nat} {rd wr : List VG.Region}
    (small : n < 2 ^ 64)
    (mapped : ∀ r ∈ rd ++ ⟨k.regs.get64 .rsp - BitVec.ofNat 64 n, n⟩ :: wr,
      r.base.toNat + r.len < 2 ^ 64 ∧ ∀ x, r.Contains x 1 → x ∈ k.dmem) :
    (k.regs.get64 .rsp - BitVec.ofNat 64 n).toNat + n = (k.regs.get64 .rsp).toNat ∧
      Inside (reach (lending prog k n rd wr)) (⟨k.regs.get64 .rsp - BitVec.ofNat 64 n, n⟩ :: wr) ∧
      Mapped k.dmem (lending prog k n rd wr) := by
  have lo : (k.regs.get64 .rsp - BitVec.ofNat 64 n).toNat + n = (k.regs.get64 .rsp).toNat :=
    down small (mapped _ (List.mem_append_right _ (.head _))).1
  have inside : Inside (reach (lending prog k n rd wr)) (⟨k.regs.get64 .rsp - BitVec.ofNat 64 n, n⟩ :: wr) := by
    rintro x ⟨r, hr, c⟩
    simp only [reach, lending, modelled, List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · refine ⟨_, .head _, ?_⟩
      simp only [VG.Region.Contains] at c ⊢
      omega
    · simp [VG.Region.Contains] at c
    · exact ⟨r, .tail _ hr, c⟩
  refine ⟨lo, inside, fun r hr x c => ?_, fun r hr => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact (mapped r (List.mem_append_left _ hr)).2 x c
    · obtain ⟨w, hw, c⟩ := inside x ⟨r, hr, c⟩
      exact (mapped w (List.mem_append_right _ hw)).2 x c
  · simp only [reach, lending, modelled, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | rfl | hr
    · exact (mapped r (List.mem_append_left _ hr)).1.le
    · dsimp only
      rw [Nat.add_sub_cancel' (by omega)]
      exact (k.regs.get64 .rsp).isLt.le
    · exact (k.regs.get64 .rsp).isLt.le
    · exact (mapped r (List.mem_append_right _ (.tail _ hr))).1.le

section Source
variable (d : CallDesc α) (prog : Program) [Kraken.WellFormedLayout prog] (k : MachineData)

/-- The state a call starts in. -/
def source : State :=
  letI := prog.toExecutable.labels
  lending prog k d.stack (refs d.args (Place.at k)) (refMuts d.args (Place.at k))

theorem place_source : letI := prog.toExecutable.labels; place (source d prog k) = Place.at k := by
  funext p
  cases p with
  | reg r => change k.regs.get64 (reg (gprOf r)) = _; rw [reg_gprOf]; rfl
  | symbol => rfl

variable {d prog k} {ra : Int64}

theorem Entered.lends (e : letI := prog.toExecutable.labels; Entry d k ra) : letI := prog.toExecutable.labels
    (k.regs.get64 .rsp - BitVec.ofNat 64 d.stack).toNat + d.stack = (k.regs.get64 .rsp).toNat ∧
      Inside (reach (source d prog k)) (d.own k) ∧ Mapped k.dmem (source d prog k) :=
  letI := prog.toExecutable.labels
  lending_mapped d.fits.1 fun r hr => e.mapped r (.tail _ hr)

theorem Entered.of (e : letI := prog.toExecutable.labels; Entry d k ra) : Entered d (source d prog k) := by
  let _ := prog.toExecutable.labels
  have same := place_source d prog k
  exact ⟨same ▸ e.toPassed, (lends e).1, same ▸ rfl, same ▸ rfl, same ▸ e.apart, same ▸ fun r hr => (e.mapped r hr).1⟩

theorem Entered.related (e : letI := prog.toExecutable.labels; Entry d k ra) : Matches (source d prog k).vg k :=
  modelled_matches (lends e).2.2

/-- The return address is where the model looks for it. -/
theorem Entered.called (e : letI := prog.toExecutable.labels; Entry d k ra) : Called (source d prog k) k ra := by
  let _ := prog.toExecutable.labels
  obtain ⟨fit, slot⟩ := e.mapped _ (List.mem_append_left _ (.head _))
  refine ⟨?_, ⟨Nat.le_of_lt fit, fun i hi => slot _ (byte_mem hi)⟩, fun r hr x c c' => ?_⟩
  · have read := (read_bytes (kraken.memory k) (k.regs.get64 .rsp) 8).trans e.ret
    refine (BitVec.setWidth_eq _).trans (List.head_eq_of_cons_eq (t₁ := []) (le_inj (k := 8) (ys := [ra.toBitVec]) (by decide) ?_))
    simp only [le, List.flatMap_cons, List.flatMap_nil]
    exact congrArg (· ++ []) read
  · obtain ⟨w, hw, c'⟩ := (lends e).2.1 x ⟨r, hr, c'⟩
    exact e.apart w hw x c c'

end Source

/-! ## The calling rule -/

theorem Returned.same {R : Type} {d : Operands R α} {g : R → VG.Addr} {m m' : VG.Mem} {r : α} (h : d.Returned g m r)
    (eq : ∀ w ∈ refMuts d.args g, ∀ x, w.Contains x 1 → m' x = m x) : d.Returned g m' r := by
  refine h.trans (List.flatMap_congr fun w hw => ?_)
  exact (memoryBytes_congr (eq w hw)).symm

/-- What Rust may conclude from a bound routine that calls nothing: any fact of
the result that its contract gives at every entry the call has. -/
theorem sound {N : Needs} {code : VG.Prog isa} {Pre : State → Prop} {Post : State → State → Prop} {c : Call α}
    (called : Sound c) (routine : Returns N code Pre Post) (plain : N.statics = []) (calls : code.calls = [])
    (allow : c.code.all (allowed ·.directive) = true) (bound : binds N code c.code = true) {Q : α → Prop}
    (enter : ∀ s, Entered c.desc s → Pre s)
    (leave : ∀ s t, Entered c.desc s → Post s t →
      (∀ r, .reg (reg r) ∉ c.desc.clobbers → t.vg.gpr r = s.vg.gpr r) ∧
        ∀ r, c.desc.Returned (place s) t.vg.mem r → Q r) : WP.spec c.rust Q := by
  refine called Q ⟨allow, fun prog _ n held k ra entry => ?_⟩
  let _ := prog.toExecutable.labels
  simp only [binds, Bool.and_eq_true] at bound
  obtain ⟨⟨same, unaligned⟩, runs⟩ := bound
  have whole := Text.whole same unaligned held
  let S : Site N [] ((text code).relabel c.code) := ⟨prog, inferInstance, n, whole.toSits, fun _ h => nomatch h⟩
  let s := source c.desc prog k
  have here : place s = Place.at k := place_source _ _ _
  have rel : Matches s.vg k := Entered.related entry
  have start : Entered c.desc s := .of entry
  have enters : Enters S code s k := ⟨rel, .plain plain (fun _ _ => rfl) (Entered.lends entry).2.2, leaf calls⟩
  have back : Called s k ra := Entered.called entry
  obtain ⟨places⟩ := Text.places runs S
  obtain ⟨U, _, _, t, _, post, path⟩ := back.path routine.toGrounded routine.balanced whole enters (enter s start) places
  have post := routine.blind.post U post
  have sub : Inside (reach (fed s U)) (c.desc.own k) := (Entered.lends entry).2.1
  refine eventually_weaken _ _ _ _ ?_ (path.guarded (fun _ => id) (rel.fed U) sub)
  rintro ⟨out, _⟩ ⟨rfl, df, ext, rel'⟩
  obtain ⟨saved, result⟩ := leave s _ start post
  have final : Bytes t.vg.mem out.dmem := rel'.bytes
  have held (x) (c : x ∈ k.dmem) : kraken.memory out x = t.vg.mem x := by
    have there := Std.ExtHashMap.getElem?_eq_some_getElem (ext x c)
    rw [kraken.memory, there, Option.map_some, Option.getD_some]
    exact final _ _ there
  have regs (r) : out.regs.get64 (reg r) = (popped (fed s U) t).vg.gpr r := rel'.gpr r
  refine ⟨⟨rfl, ?_, fun r sp keep => ?_, fun x hx away => ?_, df.trans entry.df⟩, fun r returned => result r ?_⟩
  · exact regs .rsp
  · have ne : gprOf r ≠ .rsp := fun h => sp (by rw [← reg_gprOf r, h]; rfl)
    have := saved (gprOf r) (by rwa [reg_gprOf])
    rw [← reg_gprOf r, regs]
    exact (ite_eq_right ne).trans this
  · exact rel.kept rel' ext hx (path.keeps.mem x fun r hr c => by
      obtain ⟨w, hw, c⟩ := sub x ⟨r, hr, c⟩
      exact away w hw c)
  · rw [here]
    exact Returned.same returned fun w hw x c =>
      (held x ((entry.mapped w (List.mem_append_right _ (.tail _ hw))).2 x c)).symm

/-! ## `asm!` blocks -/

/-- An `asm!` block ends where its text does, in a state that its contract gives,
with everything kept that its contract keeps. -/
private theorem block_ends {N : Needs} {code : VG.Prog isa} {Pre : State → Prop} {Post : State → State → Prop} {ls : List Line}
    (routine : Grounded N code Pre Post) (plain : N.statics = []) (calls : code.calls = [])
    (bound : binds N code ls [] = true) {prog : Program} [Kraken.WellFormedLayout prog] {n : Nat} (held : Holds ls prog n)
    {k : MachineData} {lo : VG.Addr} {rd wr own : List VG.Region} {s : State} (from_ : s = modelled prog k lo rd wr)
    (mapped : Mapped k.dmem s) (sub : Inside (reach s) own) (pre : Pre s) {clobbers : List Reg64}
    (kept : ∀ t, Post s t → (∀ r, reg r ∉ clobbers → t.vg.gpr r = s.vg.gpr r) ∧ t.vg.zmm = s.vg.zmm ∧
      ∀ r, t.vg.zmmHiH r ++ t.vg.ymmH r = s.vg.zmmHiH r ++ s.vg.ymmH r) :
    Eventually (step prog.toExecutable own) (fun out =>
      kraken.Block.Frame clobbers own k (prog.toExecutable.addrOf (n + ls.length)) out ∧
        ∃ t, Post s t ∧ Matches t.vg out.data ∧ Extends k.dmem out.data.dmem) ⟨k, prog.toExecutable.addrOf n⟩ := by
  simp only [binds, Bool.and_eq_true] at bound
  obtain ⟨⟨same, unaligned⟩, runs⟩ := bound
  have size : ls.length = ((text code).relabel ls).length := Text.lines_length same
  let S : Site N [] ((text code).relabel ls) := ⟨prog, inferInstance, n, Text.sits same unaligned held, fun _ h => nomatch h⟩
  have rel : Matches s.vg k := by subst from_; exact modelled_matches mapped
  have link : S.linkage.Holds k.dmem s := .plain plain (fun _ _ => by subst from_; rfl) mapped
  obtain ⟨places⟩ := Text.places runs S
  obtain ⟨U, _, _, t, run, post⟩ := places.follows (Post := fun U t => Post (fed s U) t) (leaf calls) fun U =>
    routine.source _ (routine.blind.pre U pre)
  have post := routine.blind.post U post
  have path := places.path (link.fed U) run
  refine eventually_weaken _ _ _ _ ?_ (path.guarded (fun _ => id) (rel.fed U) sub)
  rintro ⟨out, _⟩ ⟨rfl, df, ext, rel'⟩
  obtain ⟨saved, low, up⟩ := kept _ post
  refine ⟨⟨by rw [size]; rfl, fun r keep => ?_, fun r => ?_, fun x hx away => ?_, df⟩, _, post, rel'.fed _, ext⟩
  · rw [← reg_gprOf r] at keep ⊢
    exact (rel'.gpr _).trans ((saved _ keep).trans (rel.gpr _).symm)
  · rcases vector r with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact (rel'.zmm r).trans ((congrFun low r).trans (rel.zmm r).symm)
    · exact (rel'.upper r).trans ((up r).trans (rel.upper r).symm)
  · exact rel.kept rel' ext hx (path.keeps.mem x fun r hr c =>
      have ⟨w, hw, c⟩ := sub x ⟨r, hr, c⟩
      away w hw c)

/-- `sound` for a block that uses registers alone. -/
theorem _root_.rind.x86_64.kraken.Block.sound {N : Needs} {code : VG.Prog isa} {Pre : State → Prop}
    {Post : State → State → Prop} {b : kraken.Block} (called : b.Sound) (routine : Grounded N code Pre Post)
    (plain : N.statics = []) (calls : code.calls = []) (allow : b.code.all (allowed ·.directive) = true)
    (bound : binds N code b.code [] = true) {Q : Usize → Prop}
    (enter : ∀ s : State, (∀ a ∈ b.args, s.vg.gpr (gprOf a.1) = a.2) → Pre s)
    (leave : ∀ s t : State, (∀ a ∈ b.args, s.vg.gpr (gprOf a.1) = a.2) → Post s t →
      ((∀ r, reg r ∉ b.clobbers → t.vg.gpr r = s.vg.gpr r) ∧ t.vg.zmm = s.vg.zmm ∧
        ∀ r, t.vg.zmmHiH r ++ t.vg.ymmH r = s.vg.zmmHiH r ++ s.vg.ymmH r) ∧
        ∀ r : Usize, (r.val = 0 ↔ t.vg.gpr (gprOf b.result) = 0) → Q r) : WP.spec b.rust Q := by
  refine called Q ⟨allow, fun prog _ n held k entry => ?_⟩
  have mapped : Mapped k.dmem (modelled prog k 0 [] []) := ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  have start : ∀ a ∈ b.args, (modelled prog k 0 [] []).vg.gpr (gprOf a.1) = a.2 := fun a ha => by
    rw [← (modelled_matches mapped).gpr, reg_gprOf]; exact entry a ha
  refine eventually_weaken _ _ _ _ ?_ (block_ends routine plain calls bound held rfl mapped (fun _ ⟨_, h, _⟩ => nomatch h)
    (enter _ start) fun t post => (leave _ t start post).1)
  rintro out ⟨frame, t, post, rel, -⟩
  refine ⟨frame, fun r returned => (leave _ t start post).2 r (returned.trans ?_)⟩
  rw [← rel.gpr, reg_gprOf]

/-- `s` is an entry of the block: `rd` and `wr` hold exactly its buffers, and
the stack pointer may move `b.stack` bytes down. -/
structure Begun (b : MemoryBlock α) (s : State) : Prop
    extends b.toOperands.Passed (fun r => s.vg.gpr (gprOf r)) (s.vg.gpr .rsp) s.vg.mem where
  lo : s.lo.toNat + b.stack = (s.vg.gpr .rsp).toNat
  rd : s.vg.rd = refs b.args fun r => s.vg.gpr (gprOf r)
  wr : s.vg.wr = ⟨s.vg.gpr .rsp, 0⟩ :: refMuts b.args fun r => s.vg.gpr (gprOf r)

/-- `sound` for a block that uses buffers and the stack. -/
theorem _root_.rind.x86_64.kraken.MemoryBlock.sound {N : Needs} {code : VG.Prog isa} {Pre : State → Prop}
    {Post : State → State → Prop} {b : MemoryBlock α} (called : b.Sound) (routine : Grounded N code Pre Post)
    (plain : N.statics = []) (calls : code.calls = []) (allow : b.code.all (allowed ·.directive) = true)
    (bound : binds N code b.code [] = true) {Q : α → Prop} (enter : ∀ s, Begun b s → Pre s)
    (leave : ∀ s t, Begun b s → Post s t →
      ((∀ r, reg r ∉ b.clobbers → t.vg.gpr r = s.vg.gpr r) ∧ t.vg.zmm = s.vg.zmm ∧
        ∀ r, t.vg.zmmHiH r ++ t.vg.ymmH r = s.vg.zmmHiH r ++ s.vg.ymmH r) ∧
        ∀ r, b.Returned (fun r => s.vg.gpr (gprOf r)) t.vg.mem r → Q r) : WP.spec b.rust Q := by
  refine called Q ⟨allow, fun prog _ n held k entry => ?_⟩
  let s := lending prog k b.stack (refs b.args k.regs.get64) (refMuts b.args k.regs.get64)
  have here : (fun r => s.vg.gpr (gprOf r)) = k.regs.get64 := funext fun r => by
    change k.regs.get64 (reg (gprOf r)) = _; rw [reg_gprOf]
  obtain ⟨lo, inside, mapped⟩ := lending_mapped (prog := prog) b.fits.1 entry.mapped
  have start : Begun b s := ⟨here ▸ entry.toPassed, lo, here ▸ rfl, here ▸ rfl⟩
  refine eventually_weaken _ _ _ _ ?_ (block_ends routine plain calls bound held rfl mapped inside
    (enter s start) fun t post => (leave s t start post).1)
  rintro out ⟨frame, t, post, rel, ext⟩
  refine ⟨frame, fun r returned => (leave s t start post).2 r (here ▸ Returned.same returned fun w hw x c => ?_)⟩
  have there := Std.ExtHashMap.getElem?_eq_some_getElem
    (ext x ((entry.mapped w (List.mem_append_right _ (.tail _ hw))).2 x c))
  rw [kraken.memory, there, Option.map_some, Option.getD_some]
  exact (rel.bytes _ _ there).symm

/-! ## Every such call can happen -/

/-- Some program holds the code, with a machine that enters it as described,
and whatever the caller gets back is some result. -/
def _root_.rind.x86_64.kraken.Possible (c : Call α) : Prop :=
  (∃ (prog : Program) (_ : Kraken.WellFormedLayout prog) (n : Nat) (k : MachineData) (ra : Int64),
    Holds c.code prog n ∧ letI := prog.toExecutable.labels; Entry c.desc k ra) ∧
  ∀ [Kraken.Labels] (k : MachineData) (ra : Int64) (out : MachineState), Entry c.desc k ra → Frame c.desc k ra out →
    ∃ r, c.desc.Returned (Place.at k) (kraken.memory out.data) r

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

/-- A machine that maps every address, with these registers and this memory. -/
private theorem machine_everywhere (cpu : Cpu) : ∃ k : MachineData, (∀ r, k.regs.get64 (reg r) = cpu.gpr r) ∧
    kraken.memory k = cpu.mem ∧ (∀ x, x ∈ k.dmem) ∧ k.df = false := by
  obtain ⟨dmem, all, bytes⟩ := image_everywhere cpu.mem
  refine ⟨machine cpu dmem, (machine_related cpu dmem).gpr, funext fun x => ?_, all, rfl⟩
  have there := Std.ExtHashMap.getElem?_eq_some_getElem (all x)
  change (dmem[x]?.map UInt8.toBitVec).getD 0 = cpu.mem x
  rw [there]
  exact bytes _ _ there

theorem possible {c : Call α} (sym : String) (one : ∀ a ∈ c.desc.args, ∀ l, a.1 = .symbol l → l = sym)
    (ok : links sym c.code = true) : Possible c := by
  refine ⟨?_, fun k ra out _ _ => c.desc.returned_satisfiable _ _⟩
  simp only [links, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨fits, small⟩, unique⟩ := ok
  let d := c.desc
  have room := d.room
  -- Memory for the call with its return address as more stack, from address 0 up.
  let more : Operands Place α := { d.toOperands with stack := d.stack + 8, fits := ⟨by omega, by omega⟩ }
  obtain ⟨g, m, passed, near⟩ := more.passed_near
  let start : Int64 := .ofBitVec (g (.symbol sym))
  let _ := lay.layout start fits small unique
  let prog := lay ((.label sym, 0) :: c.code.map fun l => (l.directive, l.size))
  let sp : VG.Addr := BitVec.ofNat 64 d.stack
  let cpu : Cpu := { gpr := fun r => if r = .rsp then sp else g (.reg (reg r)), cf := none, zf := none, sf := none
                     of := none, mem := m, rd := [], wr := [] }
  obtain ⟨k, gpr, reads, all, df⟩ := machine_everywhere cpu
  refine ⟨prog, inferInstance, 1, k, .ofBitVec (m.read sp 8), fun i l h => ?_, ?_⟩
  · rw [Nat.add_comm]
    exact lay.here (start := start) (n := i + 1) fits (by rw [List.getElem?_cons_succ, List.getElem?_map, h]; rfl)
  let _ := prog.toExecutable.labels
  have at_ : ∀ a ∈ d.args, Place.at k a.1 = g a.1 := by
    intro a ha
    cases h : a.1 with
    | reg r =>
      have ne : gprOf r ≠ .rsp := fun e => d.rsp a ha (by rw [h, ← reg_gprOf r, e]; rfl)
      have := gpr (gprOf r)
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
  have stack : k.regs.get64 .rsp = sp := gpr .rsp
  have rs : refs d.args (Place.at k) = refs d.args g := refs_congr at_
  have ws : refMuts d.args (Place.at k) = refMuts d.args g := refMuts_congr at_
  have own : d.own k = ⟨0#64, d.stack⟩ :: refMuts d.args g := by
    change (⟨k.regs.get64 .rsp - _, _⟩ :: refMuts d.args (Place.at k)) = _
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
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, df⟩
  · intro a ha
    rw [reads, at_ a ha]
    exact passed.args a ha
  · change (d.own k).Pairwise _
    rw [own]
    exact List.pairwise_cons.mpr ⟨fun w hw x h => lowMuts w hw x (inStack x h), (List.pairwise_cons.mp passed.owned).2⟩
  · change ∀ r ∈ _, ∀ w ∈ d.own k, _
    rw [own, rs]
    intro r hr w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact fun x h h' => lowRefs r hr x h (inStack x h')
    · exact passed.shared r hr w (.tail _ hw)
  · rw [reads, stack, Int64.toBitVec_ofBitVec, read_bytes]
  · rw [own, stack]
    intro r hr x h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (inRet x h).2
    · exact lowMuts r hr x (inRet x h).1
  · rw [own, stack, rs]
    refine fun r hr => ⟨?_, fun x _ => all x⟩
    simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with (rfl | hr) | rfl | hr
    · change sp.toNat + 8 < 2 ^ 64
      omega
    · exact ends r (List.mem_append_left _ hr)
    · exact Nat.lt_of_le_of_lt (Nat.zero_add _).le d.fits.1
    · exact ends r (List.mem_append_right _ hr)

/-- Some program holds a block, with registers that hold what Rust passes, and
whatever the block leaves is some `usize`. -/
def _root_.rind.x86_64.kraken.Block.Possible (b : kraken.Block) : Prop :=
  (∃ (prog : Program) (_ : Kraken.WellFormedLayout prog) (n : Nat) (k : MachineData), Holds b.code prog n ∧ b.Entry k) ∧
    ∀ (k : MachineData) (stop : Int64) (out : MachineState), b.Entry k → kraken.Block.Frame b.clobbers [] k stop out →
      ∃ r, b.Returned out r

/-- `Block.Possible`, with memory that holds what Rust passes too. -/
def _root_.rind.x86_64.kraken.MemoryBlock.Possible (b : MemoryBlock α) : Prop :=
  (∃ (prog : Program) (_ : Kraken.WellFormedLayout prog) (n : Nat) (k : MachineData), Holds b.code prog n ∧ b.Entry k) ∧
    ∀ (k : MachineData) (stop : Int64) (out : MachineState), b.Entry k →
      kraken.Block.Frame b.clobbers (b.own k) k stop out → ∃ r, b.Returned k.regs.get64 (kraken.memory out.data) r

private theorem holds_exists {ls : List Line} (ok : links "" ls = true) :
    ∃ (prog : Program) (_ : Kraken.WellFormedLayout prog) (n : Nat), Holds ls prog n := by
  simp only [links, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨fits, small⟩, unique⟩ := ok
  refine ⟨_, lay.layout 0 fits small unique, 1, fun i l h => ?_⟩
  rw [Nat.add_comm]
  exact lay.here (start := 0) (n := i + 1) fits (by rw [List.getElem?_cons_succ, List.getElem?_map, h]; rfl)

private theorem assigned : ∀ {args : List (Reg64 × BitVec 64)}, (args.map (·.1)).Nodup →
    ∃ g : Reg64 → BitVec 64, ∀ a ∈ args, g a.1 = a.2
  | [], _ => ⟨fun _ => 0, fun _ h => nomatch h⟩
  | (r, v) :: args, distinct => by
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨g, holds⟩ := assigned distinct
    refine ⟨Function.update g r v, List.forall_mem_cons.mpr ⟨Function.update_self .., fun a ha => ?_⟩⟩
    exact (Function.update_of_ne (fun e => fresh (List.mem_map.mpr ⟨a, ha, e⟩)) _ _).trans (holds a ha)

theorem _root_.rind.x86_64.kraken.Block.possible {b : kraken.Block} (distinct : (b.args.map (·.1)).Nodup)
    (ok : links "" b.code = true) : b.Possible := by
  refine ⟨?_, fun k stop out _ _ => ?_⟩
  · obtain ⟨prog, _, n, held⟩ := holds_exists ok
    obtain ⟨g, holds⟩ := assigned distinct
    let cpu : Cpu := { gpr := fun r => g (reg r), cf := none, zf := none, sf := none, of := none
                       mem := fun _ => 0, rd := [], wr := [] }
    refine ⟨prog, inferInstance, n, machine cpu ∅, held, fun a ha => ?_⟩
    have := (machine_related cpu ∅).gpr (gprOf a.1)
    rw [reg_gprOf] at this
    exact this.trans ((congrArg g (reg_gprOf a.1)).trans (holds a ha))
  · by_cases zero : out.data.regs.get64 b.result = 0
    · exact ⟨0#usize, iff_of_true rfl zero⟩
    · exact ⟨1#usize, iff_of_false (by decide) zero⟩

theorem _root_.rind.x86_64.kraken.MemoryBlock.possible {b : MemoryBlock α} (ok : links "" b.code = true) :
    b.Possible := by
  refine ⟨?_, fun k stop out _ _ => b.returned_satisfiable _ _⟩
  obtain ⟨prog, _, n, held⟩ := holds_exists ok
  -- The stack is at address 0, with the buffers above it.
  obtain ⟨g, m, passed, near⟩ := b.passed_near
  let sp : VG.Addr := BitVec.ofNat 64 b.stack
  obtain ⟨k, gpr, reads, all, -⟩ := machine_everywhere
    { gpr := fun r => if r = .rsp then sp else g (reg r), cf := none, zf := none, sf := none, of := none
      mem := m, rd := [], wr := [] }
  have stack : k.regs.get64 .rsp = sp := gpr .rsp
  have at_ : ∀ a ∈ b.args, k.regs.get64 a.1 = g a.1 := fun a ha => by
    have ne : gprOf a.1 ≠ .rsp := fun e => b.rsp a ha (by rw [← reg_gprOf a.1, e]; rfl)
    have := gpr (gprOf a.1)
    rw [reg_gprOf] at this
    exact this.trans ((ite_eq_right ne).trans (by rw [reg_gprOf]))
  have rs : refs b.args k.regs.get64 = refs b.args g := refs_congr at_
  have own : b.owned k.regs.get64 (k.regs.get64 .rsp) = b.owned g sp := by
    rw [Operands.owned, Operands.owned, stack, refMuts_congr at_]
  refine ⟨prog, inferInstance, n, k, held, ⟨fun a ha => ?_, own ▸ passed.owned, rs ▸ own ▸ passed.shared⟩, ?_⟩
  · rw [reads, at_ a ha]
    exact passed.args a ha
  · rw [MemoryBlock.own, own, rs]
    refine fun r hr => ⟨?_, fun x _ => all x⟩
    have room := b.room
    have ends (h : r ∈ refs b.args g ++ refMuts b.args g) : r.base.toNat + r.len < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (near b.args [] (List.append_nil _).symm r h) room
    simp only [Operands.owned, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact ends (List.mem_append_left _ hr)
    · rw [BitVec.sub_self]
      exact Nat.lt_of_le_of_lt (Nat.zero_add _).le b.fits.1
    · exact ends (List.mem_append_right _ hr)

/-- info: 'rind.x86_64.kraken.MemoryBlock.possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kraken.MemoryBlock.possible

/-- info: 'rind.x86_64.kraken.MemoryBlock.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kraken.MemoryBlock.sound

/-- info: 'rind.x86_64.kraken.Block.possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kraken.Block.possible

/-- info: 'rind.x86_64.kraken.Block.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kraken.Block.sound

/-- info: 'Rind.X86_64.Ground.possible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms possible

/-- info: 'Rind.X86_64.Ground.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound

end Rind.X86_64.Ground
