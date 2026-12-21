module
public import Rind.X86_64.Kraken.Translate
public import Kraken.X64.OmniSemantics

/-!
A path is indexed by real Kraken instruction spans in a well-formed layout.
The initial mapping includes the space for future frames. The control
transfer premises bind labels and return addresses to that layout. Its
trace is the source trace with each return's target after its stack read.
-/
@[expose] public section
namespace Rind.X86_64.Ground

def relative (disp : Int64) : AddrExpr := ⟨some .rip, none, .int64 disp⟩

inductive AccessOp : _root_.Instr → Prop
  | packed {m a i j} (form : PackedRead (.sym m) a i j) : AccessOp j
  | push (r : Gpr) : AccessOp (.regular .W64 .W64 (.push (.reg (g r))))
  | pop (r : Gpr) : AccessOp (.regular .W64 .W64 (.pop (.reg (g r))))
  | call (off : Int64) : AccessOp (.regular .W64 .W64 (.call (.rel (.int64 off))))
  | symbol (r : Gpr) (disp : Int64) :
      AccessOp (.regular .W64 .W64 (.mov (.reg (g r)) (.mem (relative disp))))
  | movdqa (d : Xmm) (disp : Int64) :
      AccessOp (.avx .W64 .W128 (.movdqa (.avx (x d)) (.mem (relative disp))))
  | vmovdqa (l : VG.X86_64.VLen) (d : Xmm) (disp : Int64) :
      AccessOp (.avx .W64 (wide l) (.vmovdqa (.avx (v l d)) (.mem (relative disp))))

inductive Edge (base : DataMem) [Kraken.Labels] (p : Std.Rco Int64) :
    _root_.Instr → State → List VG.Leak → State → Int64 → Prop
  | straight {i j s t} (w : Witness i j) (e : exec i s = some t) :
      Edge base p j s ((addrs i s).map .addr) t p.upper
  | branch {c code label target} {s : State} {b : Bool} (hc : cc c = some code)
      (hl : Kraken.label? label = some target) (test : eval c s.vg = some b) :
      Edge base p (.regular .W64 .W64 (.jcc code label)) s [.branch b] s
        (if b then target else p.upper)
  | zero {label target} (s : State) (hl : Kraken.label? label = some target) :
      Edge base p (.regular .W64 .W64 (.jrcxz label)) s [.branch (s.vg.gpr .rcx == 0)] s
        (if s.vg.gpr .rcx == 0 then target else p.upper)
  | symbol {d : Gpr} {disp : Int64} (s : State) (v : VG.Addr) (rel : p.upper.toBitVec + disp.toBitVec = v) :
      Edge base p (.regular .W64 .W64 (.lea (g d) (relative disp))) s []
        { s with vg := s.vg.setReg d v } p.upper
  | jump (s : State) (off : Int64) :
      Edge base p (.regular .W64 .W64 (.jmp (.rel (.int64 off)))) s [] s (p.upper + off)
  | access {j} {s : State} {a t pc} (op : AccessOp j)
      (step : ∀ k : MachineData, Extends base k.dmem → Matches s.vg k →
        Transfer p (run j k p) a (Result k t pc)) :
      Edge base p j s [.addr a] t pc
  | returns {s : State} {a t pc}
      (step : ∀ k : MachineData, Extends base k.dmem → Matches s.vg k →
        Transfer p (run (.regular .W64 .W64 .ret) k p) a (Result k t pc)) :
      Edge base p (.regular .W64 .W64 .ret) s [.addr a, .addr pc.toBitVec] t pc

variable {base : DataMem} {p : Std.Rco Int64} {j : _root_.Instr}
    {s t : State} {tr : List VG.Leak} {pc : Int64} {k : MachineData}

theorem relative_eq [Kraken.Labels] (disp : Int64) (p : Std.Rco Int64) (r : Reg64s) :
    (relative disp).interp (address_size := ⟨.W64⟩) r p =
      p.upper.toBitVec + disp.toBitVec := by
  simp [relative, AddrExpr.interp, ConstExpr.interp!, BitVec.ofInt_add, Width.bits]

theorem Edge.step [Kraken.Labels] (edge : Edge base p j s tr t pc)
    (d : Extends base k.dmem) (h : Matches s.vg k) :
    (run j k p).All (Result k t pc) := by
  cases edge with
  | straight w e => exact w.step h e p
  | access _ step | returns step => exact (step k d h).functional
  | @symbol d disp s v rel =>
    simp only [run, Instr.interp, Operation.interp, relative_eq, rel]
    exact ⟨rfl, rfl, fun _ => id, h.write d _, h.bytes, h.regions⟩
  | zero s hl =>
    have rcx : k.regs.get (.low .rcx .W64) = s.vg.gpr .rcx := h.read64 .rcx
    simp only [run, Instr.interp, Operation.interp, rcx, Kraken.Labels.label!_of_label? hl]
    split <;> exact ⟨rfl, rfl, fun _ => id, h⟩
  | jump => exact ⟨Int64.ofBitVec_toBitVec _, rfl, fun _ => id, h⟩
  | @branch c code label target s b hc hl test =>
    simp only [run, Instr.interp, Operation.interp, h.cc _ _ hc _ test,
      Kraken.Labels.label!_of_label? hl]
    cases b <;> exact ⟨rfl, rfl, fun _ => id, h⟩

def span (prog : Program) [Kraken.Layout prog] (n : Nat) : Std.Rco Int64 :=
  ⟨prog.toExecutable.addrOf n, prog.toExecutable.addrOf (n+1)⟩

/-- Concatenation requires the same exit and entry PC and model state. -/
inductive Path (base : DataMem) (prog : Program) [Kraken.WellFormedLayout prog] :
    Int64 → State → List VG.Leak → Int64 → State → Prop
  | nil {pc : Int64} {s : State} : Path base prog pc s [] pc s
  | one {n : Nat} {j : _root_.Instr} {s : State} {tr : List VG.Leak} {t : State} {pc : Int64} (atPC : prog[n]? = some (.instr j))
      (edge : letI := prog.toExecutable.labels
              Edge base (span prog n) j s tr t pc) :
      Path base prog (span prog n).lower s tr pc t
  | seq {start mid stop : Int64} {s u t : State} {l r : List VG.Leak}
      (a : Path base prog start s l mid u) (b : Path base prog mid u r stop t) :
      Path base prog start s (l ++ r) stop t

/-- Every Kraken result matches the model at the specified exit. -/
theorem Path.functional {prog : Program} [Kraken.WellFormedLayout prog] {start}
    (path : Path base prog start s tr pc t) (d : Extends base k.dmem) (h : Matches s.vg k) :
    Eventually (step1 prog.toExecutable) (Result k t pc) ⟨k, start⟩ := by
  induction path generalizing k with
  | nil => exact .done _ ⟨rfl, rfl, fun _ => id, h⟩
  | one atPC edge =>
    letI := prog.toExecutable.labels
    exact eventually_of_interp atPC (edge.step d h)
  | seq _ _ left right =>
    apply eventually_trans _ _ _ _ (left d h)
    rintro ⟨mid, _⟩ ⟨rfl, df, ext, rel⟩
    apply eventually_weaken _ _ _ _ _ (right (fun x hx => ext x (d x hx)) rel)
    rintro out ⟨endPC, df', ext', rel'⟩
    exact ⟨endPC, df'.trans df, fun x hx => ext' x (ext x hx), rel'⟩

end Rind.X86_64.Ground
