module
public import Rind.X86_64.Kraken.Routine
public import Rind.X86_64.CompareAsm

/-! Whole inline blocks, at offsets relative to the start of their text.
The byte loop emits a shared CMP and JE rather than a separate JNE at its
tail. The first branch is unchanged. Each subsequent decision is negated. -/
@[expose] public section
namespace Rind.X86_64.Ground.Comparison
open rind.x86_64.compare

/-- Neither block names a symbol, reads a static or shifts by CL, so the
observer sees the trace VG records. -/
theorem straight {prog : Program} [Kraken.WellFormedLayout prog] {base : DataMem}
    {items : List Instr} {start stop : Int64} {s t : State} {l : List VG.Leak}
    (block : Block { addr := fun _ => 0 } prog start items stop)
    (plain : items.all (fun i => quiet i && (translate i).isSome) = true)
    (still : items.all (fun i => !isa.writesSp i) = true)
    (e : VG.execBlock isa items s = some (t, l)) : Path base prog start s l stop t := by
  have hold : Linkage.Holds { addr := fun _ => 0 } base s := by
    constructor <;> intro _ <;> (try intro h) <;> contradiction
  obtain ⟨m, run, tr⟩ := execBlock_retrace (f := addrs) (f' := leaks)
    (fun _ h s => (leaks_quiet h s).symm) e
  replace tr := tr (List.all_eq_true.mpr fun i hi =>
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp plain i hi)).1)
  obtain ⟨n, path, seen⟩ := block.path (base := base) hold (.still still _) run
  have same : n = m := by
    clear path run block e still tr
    induction seen with
    | nil => rfl
    | @cons i items l m u _ ih =>
      simp only [List.all_cons, Bool.and_eq_true] at plain
      rw [ih plain.2, translate_direct (Option.some_get plain.1.2).symm]
  rw [← tr, ← same]
  exact path

def fixed : Program :=
  [.instr (alu .xor .W64 .rax (.reg .rdx)), .instr (alu .xor .W64 .rcx (.reg .r8)),
    .instr (alu .or .W64 .rax (.reg .rcx))]

instance : Kraken.WellFormedLayout fixed where
  start := 0
  instrSize _ := 3
  instrSize_pos _ := by decide
  no_overflow := by decide
  unique_labels := by decide

theorem fixedPath {s t : State} {base : DataMem} (e : VG.Exec isa Compare.fixed s [] t) :
    Path base fixed 0 s [] 9 t := by
  cases e with
  | block step =>
    refine straight (prog := fixed) (start := 0) (stop := 9) (base := base) ?_ rfl rfl step
    exact .cons (n := 0) (.plain rfl) rfl (.cons (n := 1) (.plain rfl) rfl (.cons (n := 2) (.plain rfl) rfl .nil))

theorem fixedCorrect {s : State} {k : MachineData} (h : Matches s.vg k) :
    Eventually (step1 fixed.toExecutable)
      (fun out => out.pc = 9 ∧ (out.data.regs.get64 .rax = 0 ↔
        k.regs.get64 .rax = k.regs.get64 .rdx ∧ k.regs.get64 .rcx = k.regs.get64 .r8)) ⟨k, 0⟩ := by
  obtain ⟨t, e, post⟩ := fixed_run s
  apply eventually_weaken _ _ _ _ _ ((fixedPath (base := k.dmem) e).functional (fun _ => id) h)
  rintro out ⟨pc, _, _, result⟩
  refine ⟨pc, ?_⟩
  rw [show out.data.regs.get64 .rax = t.vg.gpr .rax from result.gpr .rax,
    show k.regs.get64 .rax = s.vg.gpr .rax from h.gpr .rax,
    show k.regs.get64 .rdx = s.vg.gpr .rdx from h.gpr .rdx,
    show k.regs.get64 .rcx = s.vg.gpr .rcx from h.gpr .rcx,
    show k.regs.get64 .r8 = s.vg.gpr .r8 from h.gpr .r8]
  rw [BitVec.toNat_eq, BitVec.toNat_eq (x := s.vg.gpr .rax), BitVec.toNat_eq (x := s.vg.gpr .rcx)]
  exact post.equal

def bytes : Program :=
  [.instr (alu .cmp .W64 .rdx (.imm 0)), .instr (.regular .W64 .W64 (.jcc .z "exit")),
   .instr (.regular .W64 .W32 (.movzx (.reg (g .rcx .W32))
      (.mem (w := .W8) (address {base := .rdi} .W8)))),
   .instr (.regular .W64 .W32 (.movzx (.reg (g .r8 .W32))
      (.mem (w := .W8) (address {base := .rsi} .W8)))),
   .instr (alu .xor .W32 .rcx (.reg .r8)), .instr (alu .or .W32 .rax (.reg .rcx)),
   .instr (alu .add .W64 .rdi (.imm 1)), .instr (alu .add .W64 .rsi (.imm 1)),
   .instr (alu .sub .W64 .rdx (.imm 1)), .instr (.regular .W64 .W64 (.jmp (.rel (.int64 (-32))))),
   .label "exit"]

instance : Kraken.WellFormedLayout bytes where
  start := 0
  instrSize n := match n with
    | 1 | 5 | 9 => 2
    | 2 | 4 => 3
    | _ => 4
  instrSize_pos n := by split <;> decide
  no_overflow := by decide
  unique_labels := by decide

theorem exitTest : Test bytes (.vg .e) 4 32 6 :=
  ⟨1, .z, "exit", rfl, rfl, Kraken.label?_eq_some_addrOf (p := bytes) (k := 10) rfl, rfl, rfl⟩

def cmp : VG.Prog isa := .block [.vg (.alu .cmp .rdx (.imm 0))]

def invert : VG.Leak → VG.Leak
  | .branch b => .branch (!b)
  | .addr a => .addr a

theorem blockTrace {items : List Instr} {s t : State} {l}
    (e : VG.execBlock isa items s = some (t, l)) : l.map invert = l := by
  induction items generalizing s l with
  | nil => cases e; rfl
  | cons i items ih =>
    rw [VG.execBlock] at e
    split at e <;> try contradiction
    obtain ⟨⟨_, _⟩, rest, eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    simp [List.map_append, List.map_map, Function.comp_def, invert, ih rest]

variable {s t : State} {base : DataMem} {l : List VG.Leak}

theorem cmpPath (e : VG.Exec isa cmp s l t) : Path base bytes 0 s l 4 t ∧ l = [] := by
  cases e with
  | block step =>
    refine ⟨(straight (prog := bytes) (start := 0) (stop := 4) (base := base)
      (.cons (n := 0) (.plain rfl) rfl .nil) rfl rfl step), ?_⟩
    rw [VG.execBlock] at step
    split at step <;> cases step
    rfl

theorem bodyPath (e : VG.Exec isa (.seq Compare.step cmp) s l t) :
    Path base bytes 6 s (l.map invert) 4 t := by
  let _ := bytes.toExecutable.labels
  cases e with
  | @seq _ _ _ middle _ _ _ body test =>
    obtain ⟨last, rfl⟩ := cmpPath (base := base) test
    cases body with
    | block step =>
      rw [List.append_nil, blockTrace step]
      have first := (straight (prog := bytes) (start := 6) (stop := 30) (base := base)
        (.cons (n := 2) (.plain rfl) rfl (.cons (n := 3) (.plain rfl) rfl (.cons (n := 4) (.plain rfl) rfl
          (.cons (n := 5) (.plain rfl) rfl (.cons (n := 6) (.plain rfl) rfl (.cons (n := 7) (.plain rfl) rfl
            (.cons (n := 8) (.plain rfl) rfl .nil))))))) rfl rfl step)
      have back : Path base bytes 30 middle [] 0 middle :=
        .one (n := 9) rfl (.jump _ (-32))
      simpa only [List.append_nil] using first.seq (back.seq last)

theorem reverseTest {b} (test : isa.eval (.vg .ne) s = some b) :
    eval (.vg .e) s.vg = some (!b) := by
  change s.vg.zf.map (!·) = some b at test
  obtain ⟨bit, h, rfl⟩ := Option.map_eq_some_iff.mp test
  rw [Bool.not_not]; exact h

theorem loopPath (e : VG.Exec isa (.loop (.seq Compare.step cmp) (.vg .ne)) s l t) :
    Path base bytes 6 s (l.map invert) 32 t := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing s l with
  | ind n ih =>
  cases e with
  | loopExit body test =>
    rw [List.map_append]
    exact .seq (bodyPath body) (exitTest.path (reverseTest test))
  | loopNext body test more =>
    rw [List.map_append]
    exact .seq (bodyPath body) (.seq (exitTest.path (reverseTest test)) (ih _ (by simp at hn; omega) more rfl))

def emitted : List VG.Leak → List VG.Leak
  | [] => []
  | head :: tail => head :: tail.map invert

theorem bytesPath (e : VG.Exec isa Compare.bytes s l t) :
    Path base bytes 0 s (emitted l) 32 t := by
  cases e with
  | seq initial branch =>
    obtain ⟨first, rfl⟩ := cmpPath (base := base) initial
    cases branch with
    | iteT test empty =>
      cases empty with
      | block step =>
        cases step
        exact first.seq (exitTest.path (bit := true) test)
    | iteF test loop =>
      exact first.seq ((exitTest.path (bit := false) test).seq (loopPath loop))

theorem bytesCorrect {k : MachineData} (h : Matches s.vg k) (pre : Pre s) :
    Eventually (step1 bytes.toExecutable)
      (fun out => out.pc = 32 ∧ ((out.data.regs.get64 .rax).toNat % 256 = 0 ↔
        prefixAt s .rdi (count s) = prefixAt s .rsi (count s))) ⟨k, 0⟩ := by
  obtain ⟨_, _, e, post⟩ := ct_compare_bytes_correct.1 s pre
  apply eventually_weaken _ _ _ _ _ ((bytesPath (base := k.dmem) e).functional (fun _ => id) h)
  rintro out ⟨pc, _, _, result⟩
  refine ⟨pc, ?_⟩
  rw [← show reg .rax = Reg64.rax from rfl, result.gpr]
  exact post.equal

example : (layout Compare.fixed 0).map Prod.fst =
    some [0x48, 0x31, 0xd0, 0x4c, 0x31, 0xc1, 0x48, 0x09, 0xc8] := by decide +kernel

end Rind.X86_64.Ground.Comparison
