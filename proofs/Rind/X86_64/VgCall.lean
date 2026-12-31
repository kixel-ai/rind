module
public import Rind.Leakage
public import Rind.X86_64.SysVProof
public import VerifiedGarbage.Proof.Framework.X86_64.Inline
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.Depth
@[expose] public section

/-!
# VG's contracts under the calling rule

VG proves that its code keeps what System V asks. A description says more: no
memory changes but the call's buffers and stack, and no flag of MXCSR does.
`VgRuns` is VG's contract with both, which `VgRuns.of` reads off the code, and `CallDesc.vg_spec` turns it into the result of
the Rust call.
-/

open VG VG.X86_64 rind.abi
namespace rind.x86_64.sysv

/-- A contract of VG's `code`, with the memory and the MXCSR it keeps. -/
def VgRuns (code : Prog isa) (stack : Nat) (pre : State → Prop) (post : State → State → Prop) : Prop :=
  ∀ s, pre s → ∃ t u, Exec isa code s t u ∧ X86_64.abiPreserved s u ∧ u.mxcsr = s.mxcsr ∧
    Outside (⟨s.gpr .rsp - BitVec.ofNat 64 stack, stack⟩ :: s.wr) s.mem u.mem ∧ post s u

theorem VgRuns.of {code : Prog isa} {stack : Nat} {pre : State → Prop} {post : State → State → Prop}
    (run : ∀ s, pre s → ∃ t u, Exec isa code s t u ∧ X86_64.abiPreserved s u ∧ post s u)
    (safe : code.all (fun i => !isa.writesSp i) = true)
    (depth : code.x86_64Depth ≤ stack ∧ stack < 2 ^ 64)
    (quiet : (code.all fun i => !loadsMxcsr i) = true) : VgRuns code stack pre post := by
  intro s hp
  obtain ⟨t, u, e, abi, post⟩ := run s hp
  refine ⟨t, u, e, abi, X86_64.Exec.mxcsr (fun i hi => by simpa using Code.all_instrs quiet i hi) e, fun x clear => ?_, post⟩
  refine X86_64.Frame.below_mono (X86_64.Exec.stackFrame (.of_all safe) e (depth.1.trans_lt depth.2)) depth.1 depth.2 x fun r hr => clear r ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact .tail _ hr
  · exact List.mem_singleton.mp hr ▸ .head _

variable {α β : Type} [Layout β] {rust : Aeneas.Std.Result α} {code : Prog isa} {d : CallDesc β}
  {value : β → Aeneas.Std.U32 → α} {masks : d.masks = true} {pre : State → Prop} {post : State → State → Prop}

/-- `s` with the permissions that VG's contracts name: no write to the return address. -/
def narrow (d : CallDesc β) (gpr : Reg → Addr) (s : State) : State := s.withRegions s.rd (refMuts d.args gpr)

/-- `t` is the state that a description reads: `s`, but maybe for `rax`. -/
structure Views (s t : State) : Prop where
  gpr : ∀ r ≠ .rax, t.gpr r = s.gpr r
  rest : (t.rd, t.wr, t.mem, t.mxcsr) = (s.rd, s.wr, s.mem, s.mxcsr)

theorem Views.same {s : State} : Views s s := ⟨fun _ _ => rfl, rfl⟩
theorem Views.seventh {s : State} : Views s (withSeventh s) :=
  ⟨fun r hr => by simp [withSeventh, State.setReg, hr], rfl⟩

private theorem VgRuns.frame (run : VgRuns code d.stack pre post) {s t : State} (v : Views s t)
    (e : Entry d (ofVg t)) (enter : pre (narrow d t.gpr s)) (clobbers : d.clobbers = volatile)
    (vectors : d.low = true ∧ d.high = true ∧ d.masks = true) :
    ∃ l u, Exec isa code s l (u.withRegions s.rd s.wr) ∧ Frame d (ofVg t) (ofVg u) ∧ post (narrow d t.gpr s) u := by
  obtain ⟨-, wr, mem, mxcsr⟩ := by simpa only [Prod.mk.injEq] using v.rest
  obtain ⟨l, u, exec, ⟨saved, -, -⟩, quiet, outside, post⟩ := run _ enter
  have own : Covers (refMuts d.args t.gpr) s.wr := .of_mem fun r hr => by
    rw [← wr]; exact e.wr ▸ List.mem_append_right _ hr
  have wide := X86_64.Exec.widen (s := narrow d t.gpr s) (rd := s.rd) (wr := s.wr) exec (.append (.refl _) own) own
  refine ⟨l, u, wide, ⟨fun r hr => ?_, by simp [ofVg, vectors], by simp [ofVg, vectors],
    by simp [ofVg, vectors], ?_, ?_⟩, post⟩
  · rw [clobbers] at hr
    exact (saved r (by cases r <;> first | decide | exact absurd (by decide) hr)).trans
      (v.gpr r fun h => hr (h ▸ by decide)).symm
  · exact quiet.trans mxcsr.symm
  · change Outside (⟨t.gpr .rsp - _, _⟩ :: _) t.mem u.mem
    rw [mem, v.gpr .rsp nofun]
    exact outside

/-- The result of a Rust call, from VG's contract of its code. -/
theorem CallDesc.vg_spec (call : Sound (d.vg rust code value masks)) (run : VgRuns code d.stack pre post)
    (enter : ∀ s, Entry d (ofVg s) → pre (narrow d s.gpr s)) (clobbers : d.clobbers = volatile := by rfl)
    (vectors : d.low = true ∧ d.high = true := by exact ⟨rfl, rfl⟩) :
    Aeneas.Std.WP.spec rust fun r => ∃ s u out, Entry d (ofVg s) ∧ post (narrow d s.gpr s) u ∧
      d.Returned s.gpr u.mem out ∧ r = value out ⟨(u.gpr .rax).setWidth 32⟩ := by
  refine call _ fun s e => ?_
  obtain ⟨l, u, exec, frame, post⟩ := run.frame .same e (enter s e) clobbers ⟨vectors.1, vectors.2, masks⟩
  exact ⟨l, _, exec, { frame with }, fun r ⟨out, returned, eq⟩ => ⟨s, u, out, e, post, returned, eq⟩⟩

/-- `CallDesc.vg_spec` for a call whose seventh argument points to a buffer. -/
theorem CallDesc.vg7_spec {one : d.pushed.length = 1} (call : Sound (d.vg7 rust code value masks one))
    (run : VgRuns code d.stack pre post)
    (enter : ∀ s, Entry (d.push (seventh s)) (ofVg (withSeventh s)) → pre (narrow d (withSeventh s).gpr s))
    (clobbers : d.clobbers = volatile := by rfl) (vectors : d.low = true ∧ d.high = true := by exact ⟨rfl, rfl⟩) :
    Aeneas.Std.WP.spec rust fun r => ∃ s u out, Entry (d.push (seventh s)) (ofVg (withSeventh s)) ∧
      post (narrow d (withSeventh s).gpr s) u ∧ d.Returned (withSeventh s).gpr u.mem out ∧
      r = value out ⟨(u.gpr .rax).setWidth 32⟩ := by
  refine call _ fun s e => ?_
  obtain ⟨l, u, exec, frame, post⟩ := VgRuns.frame (s := s) (t := withSeventh s) (d := d.push (seventh s)) run .seventh
    e (enter s e) clobbers ⟨vectors.1, vectors.2, masks⟩
  exact ⟨l, _, exec, { frame with }, fun r ⟨out, returned, eq⟩ => ⟨s, u, out, e, post, returned, eq⟩⟩

section
variable {s : State} (e : Entry d (sysv.ofVg s)) {r : Reg}
include e

/-- A length Rust passes. -/
theorem Entry.size {n : Nat} (h : (r, .imm (BitVec.ofNat 64 n)) ∈ d.args) (fits : n < 2 ^ 64) : (s.gpr r).toNat = n :=
  (congrArg BitVec.toNat (e.args _ h)).trans (Nat.mod_eq_of_lt fits)

/-- The bytes behind a shared borrow. -/
theorem Entry.shares {b : List (BitVec 8)} {al : ℕ+} (h : (r, .ref b al) ∈ d.args) :
    memoryBytes s.mem (s.gpr r) b.length = b := (e.args _ h).1

/-- The bytes behind a mutable borrow. -/
theorem Entry.lends {b : List (BitVec 8)} {al : ℕ+} (h : (r, .refMut b al) ∈ d.args) :
    memoryBytes s.mem (s.gpr r) b.length = b := (e.args _ h).1
end

/-- The `u32` that Rust reads from `eax`. -/
theorem returned_u32 {w : BitVec 64} {v : Aeneas.Std.U32} : (⟨w.setWidth 32⟩ : Aeneas.Std.U32) = v ↔ w.setWidth 32 = v.bv :=
  (Aeneas.Std.UScalar.eq_equiv_bv_eq ..).trans Iff.rfl

/-- The one word above the return address. -/
theorem area7 {s : State} (one : d.pushed.length = 1) (statics : d.statics = []) :
    [((⟨s.gpr .rsp + 8, 8⟩ : Region), false)] =
      (refs ((d.push (seventh s)).constants (sysv.ofVg (withSeventh s))) id).map (·, false) := by
  obtain ⟨w, pushed⟩ := List.length_eq_one_iff.mp one
  simp [CallDesc.constants, CallDesc.push, pushed, statics, refs, sysv.ofVg, withSeventh, State.setReg, BitVec.toLEBytes_length]

/-- What VG's contract asks of a call whose description passes the buffers and
the words above the return address that the signature names. -/
theorem Entry.inputs {s t : State} (e : Entry d (sysv.ofVg t)) (v : Views s t) {sig : Sig}
    {pre : Curry (sig.words 64) (Mem → Prop)} {writeArgs : Bool} {leak : Option (Curry (sig.words 64) (Mem → List Nat))}
    {vals : List (BitVec 64)} (ret : d.ret = true) (limit : d.limit = some (2 ^ 64))
    (args : (X86_64.abi.args ((sig.words 64).map (·.bits 64))).map (· (narrow d t.gpr s)) = some vals)
    (area : X86_64.abi.argArea ((sig.words 64).map (·.bits 64)) (narrow d t.gpr s) =
      (refs (d.constants (sysv.ofVg t)) id).map (·, false))
    (lists : Sig.lists 64 s.mem sig.params vals = [])
    (bufs : Sig.bufs sig.params vals = buffers d.args t.gpr)
    (extra : Curry.apply _ pre vals s.mem) :
    (leakage.inputs X86_64.abi d.stack sig pre leak writeArgs).pre (narrow d t.gpr s) := by
  obtain ⟨-, wr, mem, -⟩ := by simpa only [Prod.mk.injEq] using v.rest
  have sp : t.gpr .rsp = s.gpr .rsp := v.gpr .rsp nofun
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp args
  have reads : t.rd = refs d.args t.gpr ++ refs (d.constants (sysv.ofVg t)) id := e.rd
  have writes : t.wr = ⟨t.gpr .rsp, 8⟩ :: refMuts d.args t.gpr := e.wr.trans (by simp [ret, sysv.ofVg])
  have own : (refMuts d.args t.gpr).Pairwise Region.Disjoint := (List.pairwise_cons.mp e.owned).2
  have shared : ∀ r ∈ refs d.args t.gpr, ∀ w ∈ refMuts d.args t.gpr, r.Disjoint w :=
    fun r hr w hw => e.shared r hr w (List.mem_cons_of_mem _ hw)
  -- Each buffer, and the words above the return address.
  have whole : ∀ r ∈ t.rd ++ t.wr, r.base.toNat + r.len < 2 ^ 64 := e.limit _ limit
  have buffer {b : Region × Bool} (hb : b ∈ buffers d.args t.gpr) : b.1 ∈ t.rd ++ refMuts d.args t.gpr := by
    rw [reads]
    exact List.mem_append.mpr ((List.mem_append.mp (mem_buffers hb).1).imp_left (List.mem_append_left _))
  have word {r : Region} (hr : r ∈ refs (d.constants (sysv.ofVg t)) id) : r ∈ t.rd ++ refMuts d.args t.gpr :=
    List.mem_append_left _ (reads ▸ List.mem_append_right _ hr)
  have off : ∀ r ∈ X86_64.abi.reserved d.stack s, ∀ b ∈ t.rd ++ refMuts d.args t.gpr, r.Disjoint b := by
    intro r hr b hb x hx hx'
    rcases List.mem_cons.mp hr with rfl | hr
    · exact e.ret ret b hb x hx' (sp ▸ hx)
    · refine e.frame b hb x hx' ?_
      change (⟨t.gpr .rsp - BitVec.ofNat 64 d.stack, d.stack⟩ : Region).Contains x 1
      rw [sp]
      cases n : d.stack <;> rw [n] at hr
      · exact nomatch hr
      · exact List.mem_singleton.mp hr ▸ hx
  simp only [leakage.inputs, Sig.contract, show X86_64.abi.ptrBits = 64 from rfl, hf]
  rw [show X86_64.abi.mem (narrow d t.gpr s) = s.mem from rfl, lists, bufs, area]
  simp only [List.map_nil, List.append_nil, List.map_map, Function.comp_def, Bool.false_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, extra⟩
  · have deep : d.stack ≤ (s.gpr .rsp).toNat := sp ▸ (Nat.le_add_left _ _).trans e.stack
    have deep : match d.stack with | 0 => True | n => n ≤ (s.gpr .rsp).toNat := by
      split
      · trivial
      · exact deep
    change if _ then _ else _
    split
    · exact deep
    · rename_i many
      refine ⟨deep, ?_⟩
      have top := whole ⟨t.gpr .rsp, 8⟩ (List.mem_append_right _ (writes ▸ List.mem_cons_self))
      have slot : (⟨s.gpr .rsp + 8, 8 * (((sig.words 64).map (·.bits 64)).length - argRegs.length)⟩ : Region) ∈
          refs (d.constants (sysv.ofVg t)) id := by
        have := congrArg (List.map Prod.fst) area
        simp only [List.map_map, Function.comp_def, List.map_id'] at this
        rw [← this]
        change _ ∈ (if _ then _ else _ : List (Region × Bool)).map _
        rw [ite_eq_right (by omega)]
        exact List.mem_singleton_self _
      have := whole _ (List.mem_append_left _ (reads ▸ List.mem_append_right _ slot))
      simp only [sp] at top this
      rw [BitVec.toNat_add] at this
      change ((s.gpr .rsp).toNat + 8) % 2 ^ 64 + _ < _ at this
      change (s.gpr .rsp).toNat + 8 * (_ - _ + 1) ≤ _
      omega
  · change s.rd = _
    rw [show s.rd = t.rd from (congrArg Prod.fst v.rest).symm, reads, refs_buffers]
    simp [List.filter_map, Function.comp_def]
  · change refMuts d.args t.gpr = _
    rw [refMuts_buffers]
    simp [List.filter_map, Function.comp_def]
  · refine List.pairwise_append.mpr ⟨?_, ?_, fun b hb c hc w => ?_⟩
    · rw [refMuts_buffers] at own shared
      rw [refs_buffers] at shared
      exact buffers_apart own shared
    · exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => nofun)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      exact fun x hx hx' => e.constant r hr b.1
        (List.mem_cons_of_mem _ ((mem_buffers hb).2 (by simpa using w))) x hx' hx
  · intro r hr b hb
    refine off r hr _ ?_
    rcases List.mem_append.mp hb with hb | hb
    · exact buffer hb
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact word hc
  · intro b hb
    exact (whole _ (List.mem_append.mpr ((List.mem_append.mp (buffer hb)).imp_right fun h =>
      writes ▸ List.mem_cons_of_mem _ h))).le

/-- The tables emitted by VG are arrays of little-endian words aligned to 64 bytes. -/
theorem Entry.tables {s : State} (e : Entry d (sysv.ofVg s)) {ts : List (String × List (BitVec 64))}
    (pushed : d.pushed = []) (statics : d.statics = vgStatics ts) :
    refs (d.constants (sysv.ofVg s)) id = Abi.constRegions s.syms ts ∧
    Abi.constsHeld s.mem s.syms ts ∧ ∀ t ∈ Abi.constRegions s.syms ts, t.base.toNat % 64 = 0 := by
  have held := e.constants
  rw [CallDesc.constants, pushed, statics] at held ⊢
  have table (t) (ht : t ∈ ts) :
      Arg.At s.mem (s.syms t.1) (.ref (le t.2) 64) :=
    held _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩))
  refine ⟨?_, fun c hc i hi => ?_, ?_⟩
  · clear held table statics
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change (⟨s.syms t.1, (le t.2).length⟩ : Region) :: _ = _ :: _
      rw [le_length (k := 8)]
      exact congrArg (_ :: ·) ih
  · rw [List.getD_eq_getElem _ _ hi]
    exact (BitVec.setWidth_eq _).trans (read_le (k := 8) (by decide) (table c hc).1 i hi)
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact (table c hc).2

/-- Keep the pointer width definitionally 64 even before the table list reduces.
With a concrete table list this is definitionally the ABI with constants. -/
def tableAbi (ts : List (String × List (BitVec 64))) : Abi isa :=
  { X86_64.abi with
    wf := (X86_64.abi.withConsts ts).wf
    rd := (X86_64.abi.withConsts ts).rd
    pub := (X86_64.abi.withConsts ts).pub }

/-- Entry into a VG contract with register arguments and optional static tables.
The read-only tables follow the shared arguments in VG's region list. -/
theorem Entry.fixed {s : State} (e : Entry d (sysv.ofVg s)) {ts : List (String × List (BitVec 64))}
    {sig : Sig} {pre : Curry (sig.words 64) (Mem → Prop)}
    {vals : List (BitVec 64)} (ret : d.ret = true) (limit : d.limit = some (2 ^ 64))
    (pushed : d.pushed = []) (statics : d.statics = vgStatics ts)
    (few : (sig.words 64).length ≤ argRegs.length)
    (args : (argRegs.take (sig.words 64).length).map s.gpr = vals)
    (lists : Sig.lists 64 s.mem sig.params vals = [])
    (bufs : Sig.bufs sig.params vals = buffers d.args s.gpr)
    (extra : Curry.apply _ pre vals s.mem) :
    (leakage.inputs (tableAbi ts) d.stack sig pre).pre (narrow d s.gpr s) := by
  obtain ⟨regs, held, aligned⟩ := e.tables pushed statics
  have reads : s.rd = refs d.args s.gpr ++ Abi.constRegions s.syms ts := e.rd.trans (congrArg _ regs)
  have writes : s.wr = ⟨s.gpr .rsp, 8⟩ :: refMuts d.args s.gpr := e.wr.trans (by simp [ret, sysv.ofVg])
  have whole (r) (hr : r ∈ s.rd ++ refMuts d.args s.gpr) : r.base.toNat + r.len ≤ 2 ^ 64 :=
    (e.limit _ limit r (List.mem_append.mpr ((List.mem_append.mp hr).imp_right fun h =>
      writes ▸ List.mem_cons_of_mem _ h))).le
  have off : ∀ r ∈ X86_64.abi.reserved d.stack s, ∀ b ∈ s.rd ++ refMuts d.args s.gpr, r.Disjoint b := by
    intro r hr b hb x hx hx'
    rcases List.mem_cons.mp hr with rfl | hr
    · exact e.ret ret b hb x hx' hx
    · refine e.frame b hb x hx' ?_
      change (⟨s.gpr .rsp - BitVec.ofNat 64 d.stack, d.stack⟩ : Region).Contains x 1
      cases n : d.stack <;> rw [n] at hr
      · exact nomatch hr
      · exact List.mem_singleton.mp hr ▸ hx
  have deep : X86_64.abi.wf ((sig.words 64).map (·.bits 64)) d.stack (narrow d s.gpr s) := by
    change if _ then _ else _
    rw [ite_eq_left (by simpa using few)]
    split
    · trivial
    · exact (Nat.le_add_left _ _).trans e.stack
  have wf : (X86_64.abi.withConsts ts).wf ((sig.words 64).map (·.bits 64)) d.stack (narrow d s.gpr s) ∧
      (X86_64.abi.withConsts ts).rd (narrow d s.gpr s) = refs d.args s.gpr := by
    have table (t) (ht : t ∈ Abi.constRegions s.syms ts) : t ∈ s.rd ++ refMuts d.args s.gpr :=
      List.mem_append_left _ (reads ▸ List.mem_append_right _ ht)
    cases ts with
    | nil => exact ⟨deep, reads.trans (List.append_nil _)⟩
    | cons t ts =>
      refine ⟨⟨deep, ?_, held, fun r hr => ⟨whole r (table r hr), fun w hw =>
        e.constant r (regs ▸ hr) w (List.mem_cons_of_mem _ hw), fun w hw => (off w hw _ (table r hr)).symm⟩, aligned⟩, ?_⟩
      · change s.rd.drop (s.rd.length - (t :: ts).length) = _
        simp [reads, Abi.constRegions, narrow, State.withRegions]
      · change s.rd.take (s.rd.length - (t :: ts).length) = _
        simp [reads, Abi.constRegions]
  have own : (refMuts d.args s.gpr).Pairwise Region.Disjoint := (List.pairwise_cons.mp e.owned).2
  have shared : ∀ r ∈ refs d.args s.gpr, ∀ w ∈ refMuts d.args s.gpr, r.Disjoint w :=
    fun r hr w hw => e.shared r hr w (List.mem_cons_of_mem _ hw)
  have buf {b : Region × Bool} (hb : b ∈ buffers d.args s.gpr) : b.1 ∈ s.rd ++ refMuts d.args s.gpr := by
    rw [reads]
    exact List.mem_append.mpr ((List.mem_append.mp (mem_buffers hb).1).imp_left (List.mem_append_left _))
  have readArgs : (tableAbi ts).args ((sig.words 64).map (·.bits 64)) =
      some (fun t => (argRegs.take (sig.words 64).length).map t.gpr) := by
    change (if _ then _ else _) = _
    rw [ite_eq_left (by simpa using few), List.length_map]
  have noArea : (tableAbi ts).argArea ((sig.words 64).map (·.bits 64)) (narrow d s.gpr s) = [] := by
    change (if _ then _ else _) = _
    rw [ite_eq_left (Nat.sub_eq_zero_of_le (by simpa using few))]
  simp only [leakage.inputs, Sig.contract, show (tableAbi ts).ptrBits = 64 from rfl, readArgs, noArea,
    show (narrow d s.gpr s).gpr = s.gpr from rfl, args,
    show (tableAbi ts).mem (narrow d s.gpr s) = s.mem from rfl, lists, bufs, List.map_nil, List.append_nil]
  obtain ⟨hw, rd⟩ := wf
  rw [refs_buffers] at rd shared
  rw [refMuts_buffers] at own shared
  exact ⟨hw, rd, refMuts_buffers _ _, buffers_apart own shared,
    fun r hr b hb => off r hr _ (buf hb), fun b hb => whole _ (buf hb), extra⟩

end rind.x86_64.sysv
