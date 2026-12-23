module
public import Rind.Drop.X86_64
public import Rind.X86_64.Kraken.Routine
public import RindIsa.X86_64.Zero
import VerifiedGarbage.Proof.Framework.Inline
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# The release wipes on Kraken

`zero_bytes_sse2` and `zero_bytes_avx2` meet the contract `Wipes`, from
`Rind.X86_64.Zero.correct` and Kraken's own semantics of the instructions that
theorem is about. So `Loaded` assumes neither.
-/

namespace Rind.Drop.X86_64
open VG Rind.X86_64 Rind.X86_64.Ground

/-- Where code stands in a program, whatever its execution does. -/
inductive Lies (p : Program) [Kraken.WellFormedLayout p] : VG.Prog isa → Int64 → Int64 → Prop
  | block {items start stop} (at' : Block { addr := fun _ => 0 } p start items stop)
      (still : items.all (fun i => !isa.writesSp i) = true) : Lies p (.block items) start stop
  | seq {x y start mid stop} (a : Lies p x start mid) (b : Lies p y mid stop) : Lies p (.seq x y) start stop
  | ite {c x y start yes no stop} (test : Ground.Test p c start yes no) (a : Lies p x yes stop) (b : Lies p y no stop) :
      Lies p (.ite c x y) start stop
  | loop {x c start mid stop} (body : Lies p x start mid) (test : Ground.Test p c mid start stop) :
      Lies p (.loop x c) start stop

variable {p : Program} [Kraken.WellFormedLayout p]

theorem Lies.path {base : DataMem} {c : VG.Prog isa} {s t : State} {l : List Leak} (e : Exec isa c s l t) :
    ∀ {start stop}, Lies p c start stop → ∃ m, Path base p start s m stop t := by
  have plain (s : State) : Linkage.Holds { addr := fun _ => 0 } base s := by
    constructor <;> intro _ <;> (try intro h) <;> contradiction
  induction e with
  | block e =>
    rintro _ _ ⟨⟩
    next still at' =>
    obtain ⟨m, run, _⟩ := execBlock_retrace (f := addrs) (f' := leaks) (fun _ h s => (leaks_quiet h s).symm) e
    obtain ⟨m, path, _⟩ := at'.path (plain _) (.still still _) run
    exact ⟨m, path⟩
  | seq _ _ iha ihb =>
    rintro _ _ ⟨⟩
    next a b =>
    obtain ⟨_, x⟩ := iha a
    obtain ⟨_, y⟩ := ihb b
    exact ⟨_, x.seq y⟩
  | iteT test _ ih =>
    rintro _ _ ⟨⟩
    next at' a _ =>
    obtain ⟨_, x⟩ := ih a
    exact ⟨_, (at'.path (bit := true) test).seq x⟩
  | iteF test _ ih =>
    rintro _ _ ⟨⟩
    next at' _ b =>
    obtain ⟨_, x⟩ := ih b
    exact ⟨_, (at'.path (bit := false) test).seq x⟩
  | loopExit _ test ih =>
    rintro _ _ ⟨⟩
    next body at' =>
    obtain ⟨_, x⟩ := ih body
    exact ⟨_, x.seq (at'.path (bit := false) test)⟩
  | loopNext _ test _ iha ihb =>
    rintro _ _ ⟨⟩
    next body at' =>
    obtain ⟨_, x⟩ := iha body
    obtain ⟨_, y⟩ := ihb (.loop body at')
    exact ⟨_, x.seq ((at'.path (bit := true) test).seq y)⟩
  | call | frame | icall | icallNext => rintro _ _ ⟨⟩

/-! ## The code -/

/-- The proven Kraken form of an instruction. -/
def ast (i : Rind.X86_64.Instr) : Directive :=
  match translate i with
  | some j => .instr j.val
  | none => .label "no Kraken form"

/-- `Rind.Zero.Phase.prog`, as `rind-asm` lays it out. -/
def phaseCode (n : Nat) (store : VG.X86_64.Instr) (again done : String) : Program :=
  let imm := VG.X86_64.Src.imm (BitVec.ofNat 32 n)
  [ast (.vg (.alu .cmp .rsi imm)), .instr (.regular .W64 .W64 (.jcc .c done)), .label again,
   ast (.vg store), ast (.vg (.alu .add .rdi imm)), ast (.vg (.alu .sub .rsi imm)),
   ast (.vg (.alu .cmp .rsi imm)), .instr (.regular .W64 .W64 (.jcc .nc again)), .label done]

def leafName (avx : Bool) : String := if avx then avx2 else sse2

/-- A release wipe's Kraken program: its label, `Rind.X86_64.Zero.prog avx` and `ret`. -/
def leaf (avx : Bool) : Program :=
  let at' := place (leafName avx)
  .label (leafName avx) ::
  ast (if avx then .vg (.vop (.vbin .vpxor .l256 .xmm0 .xmm0 .xmm0)) else .vg (.xop (.bin .pxor .xmm0 .xmm0))) ::
  ast (.vg (.alu32 .xor .rax (.reg .rax))) ::
  (phaseCode (if avx then 32 else 16) (if avx then .vmovdquStore .l256 {base := .rdi} .xmm0
    else .movdquStore {base := .rdi} .xmm0) (at' 0) (at' 1) ++
  phaseCode 8 (.store {base := .rdi} .rax) (at' 2) (at' 3) ++
  phaseCode 1 (.store8 {base := .rdi} .rax) (at' 4) (at' 5) ++
  (if avx then [ast (.vg (.vop .vzeroupper))] else []) ++ [.instr (.regular .W64 .W64 .ret)])

private theorem addr_label {l : String} {k : Nat} (h : p[k]? = some (.label l)) : addr p (k + 1) = addr p k := by
  have hc : p.toExecutable.program[k]? = some {directive := .label l, size := 0} := by
    simp [Kraken.Layout.apply_getElem?, h, Kraken.Layout.size]
  rw [addr, p.toExecutable.addrOf_succ hc]
  simp

/-- A run of instructions that `translate` covers. -/
private theorem lies_block {items : List Rind.X86_64.Instr} (still : items.all (fun i => !isa.writesSp i) = true)
    (covered : items.all (fun i => (translate i).isSome) = true) : ∀ {k : Nat},
    (∀ (i : Nat) d, (items.map ast)[i]? = some d → p[k + i]? = some d) →
    Lies p (.block items) (addr p k) (addr p (k + items.length)) := by
  intro k h
  refine .block ?_ still
  clear still
  induction items generalizing k with
  | nil => exact .nil
  | cons i items ih =>
    simp only [List.all_cons, Bool.and_eq_true] at covered
    obtain ⟨j, tr⟩ := Option.isSome_iff_exists.mp covered.1
    have here : p[k]? = some (.instr j.val) := h 0 _ (by simp [ast, tr])
    have rest := ih covered.2 (k := k + 1) fun i d hd => by
      rw [show k + 1 + i = k + (i + 1) by omega]
      exact h (i + 1) d (by simpa using hd)
    rw [show k + 1 + items.length = k + (i :: items).length by simp only [List.length_cons]; omega] at rest
    exact .cons (.plain tr) here rest

private theorem lies_phase {n : Nat} {store : VG.X86_64.Instr} {again done : String} {k : Nat}
    (covered : [(.vg (.alu .cmp .rsi (.imm (BitVec.ofNat 32 n))) : Rind.X86_64.Instr), .vg store,
      .vg (.alu .add .rdi (.imm (BitVec.ofNat 32 n))), .vg (.alu .sub .rsi (.imm (BitVec.ofNat 32 n)))].all
      (fun i => (translate i).isSome && !isa.writesSp i) = true)
    (h : ∀ (i : Nat) d, (phaseCode n store again done)[i]? = some d → p[k + i]? = some d) :
    Lies p (Zero.phase n store).prog (addr p k) (addr p (k + 9)) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at covered
  obtain ⟨⟨c, c'⟩, ⟨s, s'⟩, ⟨a, a'⟩, d, d'⟩ := covered
  have loop := addr_label (h 2 _ rfl)
  have fin := addr_label (h 8 _ rfl)
  have back : Ground.Test p (.vg .ae) (addr p (k + 7)) (addr p (k + 3)) (addr p (k + 9)) :=
    ⟨k + 7, .nc, again, h 7 _ rfl, rfl, label_at (h 2 _ rfl), rfl, fin⟩
  have skip : Ground.Test p (.vg .b) (addr p (k + 1)) (addr p (k + 9)) (addr p (k + 3)) :=
    ⟨k + 1, .c, done, h 1 _ rfl, rfl, label_at (h 8 _ rfl), rfl, loop⟩
  have cmp (j : Nat) (hj : p[j]? = some (ast (.vg (.alu .cmp .rsi (.imm (BitVec.ofNat 32 n)))))) :
      Lies p (Zero.phase n store).test (addr p j) (addr p (j + 1)) :=
    lies_block (by simp [c']) (by simp [c]) fun i d hd => by
      cases i with
      | zero => simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hd; exact hd ▸ hj
      | succ i => simp at hd
  have step : Lies p (Zero.phase n store).step (addr p (k + 3)) (addr p (k + 6)) :=
    lies_block (k := k + 3) (by simp [s']) (by simp [s, a, d]) fun i d hd => by
      match i with
      | 0 => simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hd; exact hd ▸ h 3 _ rfl
      | 1 => simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hd
             exact hd ▸ h 4 _ rfl
      | 2 => simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hd
             exact hd ▸ h 5 _ rfl
      | i + 3 => simp at hd
  exact .seq (cmp k (h 0 _ rfl)) (.ite skip (.block .nil rfl) (.loop (.seq step (cmp (k + 6) (h 6 _ rfl))) back))

/-! ## The contract -/

private def Kept (r : VG.X86_64.Reg) : Bool :=
  match r with
  | .rbx | .rbp | .rsp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

private def kept (s : State) : VG.X86_64.Reg → BitVec 64 := fun r => if Kept r then s.vg.gpr r else 0

/-- The instructions of the wipes, none of which writes a register the ABI keeps. -/
private def leaves : VG.X86_64.Instr → Bool
  | .alu .cmp _ (.imm _) | .movdquStore .. | .vmovdquStore .l256 .. | .store .. | .store8 ..
  | .xop (.bin .pxor ..) | .vop (.vbin .vpxor ..) | .vop .vzeroupper => true
  | .alu .add d (.imm _) | .alu .sub d (.imm _) | .alu32 .xor d (.reg _) => !Kept d
  | _ => false

private theorem set_kept {s : VG.X86_64.State} {d r : VG.X86_64.Reg} {v : BitVec 64} (h : (!Kept d) = true)
    (hr : Kept r = true) : (s.setReg d v).gpr r = s.gpr r :=
  ite_eq_right (by rintro rfl; rw [hr] at h; cases h)

private theorem leaves_kept {i : VG.X86_64.Instr} (ok : leaves i = true) {s t : VG.X86_64.State}
    (h : VG.X86_64.exec i s = some t) {r : VG.X86_64.Reg} (hr : Kept r = true) : t.gpr r = s.gpr r := by
  unfold leaves at ok
  split at ok <;> (try contradiction) <;>
    simp only [VG.X86_64.exec, VG.X86_64.execAlu, VG.X86_64.readSrc, VG.X86_64.State.store128,
      VG.X86_64.State.store256, VG.X86_64.State.store64, VG.X86_64.State.store8, Option.bind_some] at h
  all_goals first
    | (cases h; exact set_kept ok hr)
    | (cases h; rfl)
    | (split at h <;> cases h; rfl)
    | skip

private theorem zero_kept {avx : Bool} {s t : State} {l} (e : Exec isa (Zero.prog avx) s l t) : kept t = kept s := by
  refine e.keep kept (ok := fun i => ∃ j, i = Rind.X86_64.Instr.vg j ∧ leaves j = true) ?_ (fun _ h => by cases h) ?_
    (.inl (by cases avx <;> rfl))
  · rintro _ s t ⟨j, rfl, ok⟩ h
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨g, h, rfl⟩ := h
    funext r
    simp only [kept]
    split
    · next hr => exact leaves_kept ok h hr
    · rfl
  · intro i hi
    have all : (instrs (Zero.prog avx)).all (fun | Rind.X86_64.Instr.vg j => leaves j | _ => false) = true := by cases avx <;> rfl
    have := List.all_eq_true.mp all i hi
    split at this
    · next j => exact ⟨j, rfl, this⟩
    · cases this

/-- A machine's registers and memory as RindIsa sees them, with only the
range at `rdi` writable. -/
private def stateOf (k : MachineData) (m : VG.Mem) : State where
  vg := {
    gpr := fun r => gpr k (reg r)
    cf := some k.status.cf, zf := some k.status.zf, sf := some k.status.sf, of := some k.status.of
    xmm := fun r => (k.zmms.get512 (vec r)).extractLsb' 0 128
    ymmHi := fun r => (k.zmms.get512 (vec r)).extractLsb' 128 128
    zmmHi := fun r => (k.zmms.get512 (vec r)).extractLsb' 256 256
    ymmH := fun r => (k.zmms.get512 (high r)).extractLsb' 0 256
    zmmHiH := fun r => (k.zmms.get512 (high r)).extractLsb' 256 256
    mem := m, rd := [], wr := [⟨gpr k .rdi, (gpr k .rsi).toNat⟩] }
  lo := 0

private theorem halves (v : BitVec 512) : v = v.extractLsb' 256 256 ++ v.extractLsb' 0 256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp [*]
  · simp [show i - 256 < 256 by omega, show 256 + (i - 256) = i by omega]

private theorem quarters (v : BitVec 512) :
    v = v.extractLsb' 256 256 ++ (v.extractLsb' 128 128 ++ v.extractLsb' 0 128) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · split
    · simp [*]
    · simp [show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
  · simp [show i - 256 < 256 by omega, show 256 + (i - 256) = i by omega]

private theorem stateOf_matches {k : MachineData} {m : VG.Mem} (bytes : Bytes m k.dmem)
    (value : Backed k.dmem (gpr k .rdi) (gpr k .rsi).toNat) : Matches (stateOf k m).vg k where
  gpr _ := rfl
  zmm r := quarters _
  upper r := halves _
  cf _ h := Option.some.inj h
  of _ h := Option.some.inj h
  zf _ h := Option.some.inj h
  sf _ h := Option.some.inj h
  bytes := bytes
  regions := by
    rintro x n ⟨r, hr, c⟩
    simp only [stateOf, List.nil_append, List.mem_singleton] at hr
    subst hr
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact ⟨Nat.le_of_lt x.isLt, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · have := value.part (i := (x - gpr k .rdi).toNat) c pos
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

theorem run_ret {k : Nat} {b : MachineData} {m : VG.Mem} {post : MachineState → Prop} {ra : Int64}
    (h : p[k]? = some (.instr (.regular .W64 .W64 .ret))) (bytes : Bytes m b.dmem) (mapped : Backed b.dmem (gpr b .rsp) 8)
    (to : m.readW (gpr b .rsp) 64 = ra.toBitVec)
    (ok : post ⟨{ b with regs := b.regs.set64 .rsp (gpr b .rsp + 8) }, ra⟩) :
    Eventually (step1 p.toExecutable) post ⟨b, addr p k⟩ := by
  refine eventually_of_interp h ?_
  change (b.load (gpr b .rsp) .W64 fun v s => .done ⟨{ s with regs := s.regs.set64 .rsp (gpr b .rsp + 8) }, .ofBitVec v⟩).All post
  unfold MachineData.load
  rw [Kraken.Effects.All_require_read_access, bytes.load mapped]
  simp only [readBits]
  change post ⟨_, .ofBitVec (m.readW (gpr b .rsp) 64)⟩
  rwa [to, Int64.ofBitVec_toBitVec]

omit [Kraken.WellFormedLayout p] in
private theorem within {code before part after : Program} {k : Nat} (eq : code = before ++ (part ++ after))
    (h : ∀ (i : Nat) d, code[i]? = some d → p[k + i]? = some d) (i : Nat) (d : Directive) (hd : part[i]? = some d) :
    p[k + before.length + i]? = some d := by
  rw [Nat.add_assoc]
  refine h _ d ?_
  have lt := (List.getElem?_eq_some_iff.mp hd).1
  rwa [eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left lt]

/-- `Zero.prog avx` is `leaf avx` between its label and its `ret`. -/
private theorem leaf_lies {avx : Bool} {k : Nat} (h : ∀ (i : Nat) d, (leaf avx)[i]? = some d → p[k + i]? = some d) :
    Lies p (Zero.prog avx) (addr p (k + 1)) (addr p (k + if avx then 31 else 30)) := by
  cases avx with
  | false =>
    refine .seq (mid := addr p (k + 3)) (lies_block (k := k + 1) rfl rfl
        (within (before := (leaf false).take 1) (after := (leaf false).drop 3) rfl h)) <|
      .seq (mid := addr p (k + 12)) (lies_phase (k := k + 3) rfl
        (within (before := (leaf false).take 3) (after := (leaf false).drop 12) rfl h)) <|
      .seq (mid := addr p (k + 21)) (lies_phase (k := k + 12) rfl
        (within (before := (leaf false).take 12) (after := (leaf false).drop 21) rfl h)) <|
      .seq (mid := addr p (k + 30)) (lies_phase (k := k + 21) rfl
        (within (before := (leaf false).take 21) (after := (leaf false).drop 30) rfl h)) (.block .nil rfl)
  | true =>
    refine .seq (mid := addr p (k + 3)) (lies_block (k := k + 1) rfl rfl
        (within (before := (leaf true).take 1) (after := (leaf true).drop 3) rfl h)) <|
      .seq (mid := addr p (k + 12)) (lies_phase (k := k + 3) rfl
        (within (before := (leaf true).take 3) (after := (leaf true).drop 12) rfl h)) <|
      .seq (mid := addr p (k + 21)) (lies_phase (k := k + 12) rfl
        (within (before := (leaf true).take 12) (after := (leaf true).drop 21) rfl h)) <|
      .seq (mid := addr p (k + 30)) (lies_phase (k := k + 21) rfl
        (within (before := (leaf true).take 21) (after := (leaf true).drop 30) rfl h)) <|
      lies_block (k := k + 30) rfl rfl (within (before := (leaf true).take 30) (after := (leaf true).drop 31) rfl h)

/-- A program that holds the release wipe `leaf avx` meets its contract. -/
theorem leaf_wipes {avx : Bool} (held : ∃ k : Nat, ∀ (i : Nat) d, (leaf avx)[i]? = some d → p[k + i]? = some d) :
    ∃ pc, At p (leafName avx) pc ∧ Wipes p pc := by
  obtain ⟨k, held⟩ := held
  refine ⟨_, label_at (held 0 _ rfl), fun s ra m called value apart => ?_⟩
  have rel := stateOf_matches called.bytes value
  obtain ⟨t, l, run, mem, _⟩ := Zero.correct avx (stateOf s m) rfl
  obtain ⟨_, path⟩ := (leaf_lies held).path (base := s.dmem) run
  have same := zero_kept run
  have reg' (r : VG.X86_64.Reg) (hr : Kept r = true) : t.vg.gpr r = gpr s (reg r) := by
    have : t.vg.gpr r = (stateOf s m).vg.gpr r := by simpa only [kept, hr, ↓reduceIte] using congrFun same r
    exact this
  refine eventually_trans _ _ _ _ (path.functional (fun _ h => h) rel) ?_
  rintro ⟨z, _⟩ ⟨rfl, df, ext, rz⟩
  have g (r : VG.X86_64.Reg) (hr : Kept r = true) : gpr z (reg r) = gpr s (reg r) := (rz.gpr r).trans (reg' r hr)
  have sp : gpr z .rsp = gpr s .rsp := g .rsp rfl
  have mem : t.vg.mem = Rind.Zero.wipe m (gpr s .rdi) (gpr s .rsi).toNat := mem
  have bytes : Bytes (Rind.Zero.wipe m (gpr s .rdi) (gpr s .rsi).toNat) z.dmem := mem ▸ rz.bytes
  refine run_ret (held (if avx then 31 else 30) _ (by cases avx <;> rfl)) bytes (sp ▸ called.top.mono ext) (ra := ra) ?_ ?_
  · rw [sp, ← called.ra]
    refine Mem.readW_congr fun i hi => ?_
    simp only [Rind.Zero.wipe, apart i hi, ↓reduceIte]
  · refine ⟨⟨rfl, ?_, fun r hr => ?_, df, ext⟩, bytes⟩
    · simp only [gpr, gpr_set, ↓reduceIte]
      rw [show z.regs.get64 .rsp = _ from sp]
    · simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact g .rbx rfl
      · exact g .rbp rfl
      · exact g .r12 rfl
      · exact g .r13 rfl
      · exact g .r14 rfl
      · exact g .r15 rfl

end Rind.Drop.X86_64
