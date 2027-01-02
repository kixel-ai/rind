module
public import Foundations.Isa.Observer

/-!
Check the observer at Kraken's effect boundary, independently of any
translation from VG. A path picks one value at each undefined choice.
Execution permission is for the public instruction span. Data permissions
include both halves of a wrapping access, and both visits of a read/modify/write.
-/

@[expose] public section
namespace X86Observer.Check

inductive Path : Effects → List (BitVec 64) → MachineState → Prop where
  | done (s) : Path (.done s) [] s
  | choice {α : Type} [Kraken.NondetSupportingType α] {c : α → Effects} (v : α)
      {xs s} : Path (c v) xs s → Path (.undefined c) xs s
  | fetch {p c xs s} : Path (c ()) xs s → Path (.require_exec_access p c) xs s
  | read {p c xs s} : Path (c ()) xs s →
      Path (.require_read_access p c) (.ofNat 64 p.lower.val :: xs) s
  | write {p c xs s} : Path (c ()) xs s →
      Path (.require_write_access p c) (.ofNat 64 p.lower.val :: xs) s

abbrev Post := List Event → MachineState → Prop

def Covers (monitor : Post → Effects → Prop) :=
  ∀ {e xs s}, Path e xs s → ∀ post, monitor post e → post (xs.map Event.word) s

theorem addresses : Covers all := by
  intro e xs s path
  induction path with
  | done => exact fun _ h => h
  | choice v _ ih => exact fun post h => ih post (h v)
  | fetch _ ih => exact fun post h => ih post h
  | @read p _ _ _ _ ih | @write p _ _ _ _ ih =>
    exact fun post h => ih (fun t => post (.word (.ofNat 64 p.lower.val) :: t)) h

def target (out : MachineState) : Instr → List Event
  | .regular .W64 _ .ret => [.word out.pc.toBitVec]
  | _ => []

/-- Nothing can remove a data observation at the last stage. -/
theorem suffix (i : Instr) (xs : List Event) (out : MachineState) :
    after i xs out = xs ++ target out i := by
  cases i with
  | regular a w op => cases a <;> cases op <;> simp [after, target]
  | avx => simp [after, target]

variable [Kraken.Labels] (k : MachineData) (p : Std.Rco Int64)

/-- End-to-end, every successful path has all its data observations, in order,
between the instruction's timing/condition prefix and the possible RET target. -/
theorem path {i : Instr} {xs out} {post : Post}
    (run : Path (i.interp k p (fun a => .done ⟨a, p.upper⟩) (fun pc a => .done ⟨a, pc⟩)) xs out)
    (h : observe i k p post) :
    ∃ pre, before k p i = some pre ∧ post (pre ++ (xs.map Event.word ++ target out i)) out := by
  rw [← suffix]
  unfold observe at h
  split at h
  · contradiction
  · exact ⟨_, ‹_›, addresses run _ h⟩

/-- Check the condition against the actual continuation Kraken chooses.
A branch to the following instruction must still disclose the bit. -/
def Branch (monitor : Post → Prop) (taken : Bool) (target : Int64) :=
  ∀ post, monitor post ↔ post [.branch taken] ⟨k, if taken then target else p.upper⟩

theorem jcc (w : Width) (cc : CondCode) (l : Label) :
    Branch k p (observe (.regular .W64 w (.jcc cc l)) k p) (cc.interp k.status) (Kraken.label! l) := by
  intro post
  simp only [observe, before, Instr.interp, Operation.interp, all]
  split <;> rfl

theorem jrcxz (w : Width) (l : Label) :
    Branch k p (observe (.regular .W64 w (.jrcxz l)) k p)
      (k.regs.get (.low .rcx .W64) == 0) (Kraken.label! l) := by
  intro post
  simp only [observe, before, Instr.interp, Operation.interp, all]
  split <;> rfl

/-- Direct transfers encode their target relative to the public span.
The CALL additionally goes through Kraken's ordinary stack store. -/
theorem direct (w : Width) (c : ConstExpr) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    let pc := Int64.ofBitVec (p.upper + c.interp! p).toBitVec
    let rsp := k.regs.get64 .rsp - Width.W64.bytesv
    (Instr.regular .W64 w (.jmp (.rel c))).interp k p next jmp =
      .require_exec_access p (fun _ => jmp pc k) ∧
    (Instr.regular .W64 w (.call (.rel c))).interp k p next jmp =
      .require_exec_access p (fun _ => MachineData.store { k with regs := k.regs.set64 .rsp rsp }
        rsp (w := .W64) p.upper.toBitVec (jmp pc)) := ⟨rfl, rfl⟩

/-- No address-size prefix outside the policy. -/
theorem address_size {i : Instr} {pre} (h : before k p i = some pre) :
    match i with
    | .regular a .. | .avx a .. => a = .W64 := by
  cases i <;> rename_i a _ _ <;> cases a <;> first | rfl | cases h

/-- Independent timing requirements on the complete scalar opcode type.
Direct relative jumps and calls have a public destination and always transfer.
Neither indirect targets nor repeat counts may slip through as silent. -/
def scalar (w : Width) (op : Operation w) : Prop :=
  let events := before k p (.regular .W64 w op)
  match op with
  | .jcc cc _ => events = some [.branch (cc.interp k.status)]
  | .jrcxz _ => events = some [.branch (k.regs.get (.low .rcx .W64) == 0)]
  | .prefetch _ a => events = none ∨
      events = some [.word (a.interp (address_size := ⟨.W64⟩) k.regs p)]
  | .popcnt _ (.reg r) => events = some [.word ((k.regs.get r).zeroExtend 64)]
  | .shl _ .cl | .shr _ .cl | .sar _ .cl =>
    events = some [.word (.ofNat 64 (ShiftCountExpr.interpMasked .cl k p w))]
  | .jmp (.rel _) | .call (.rel _) | .ret | .nop .. | .push .. | .pop ..
  | .mov .. | .movzx .. | .lea .. | .cmovcc .. | .not .. | .xchg .. | .bswap ..
  | .mul .. | .imul .. | .neg .. | .rorx .. | .shlx .. | .shrx .. | .adcx .. | .adox .. | .mulx ..
  | .add .. | .adc .. | .sub .. | .sbb .. | .and .. | .or .. | .xor ..
  | .cmp .. | .test .. | .inc .. | .dec ..
  | .shl _ (.imm8 _) | .shr _ (.imm8 _) | .sar _ (.imm8 _) | .rol _ (.imm8 _) | .ror _ (.imm8 _)
  | .shld _ _ (.imm8 _) | .shrd _ _ (.imm8 _) => True
  | .div .. | .idiv .. | .bsf .. | .bsr .. | .tzcnt .. | .lzcnt .. | .movs .. | .stos ..
  | .rol _ .cl | .ror _ .cl | .shld _ _ .cl | .shrd _ _ .cl | .rcl .. | .rcr ..
  | .call .. | .jmp .. | .popcnt .. | .btc .. | .movsx .. | .setcc .. | .imul1 ..
  | .sarx .. | .cld | .std | .nopalign .. => events = none

theorem scalar_checked (w : Width) (op : Operation w) : scalar k p w op := by
  cases op <;> first
    | exact True.intro
    | rfl
    | (rename_i arg; cases arg <;> first | exact True.intro | rfl)
    | (rename_i level _; cases level <;> first | exact .inl rfl | exact .inr rfl)

/-- No floating point arithmetic or vector shift with a runtime count. -/
def vector (w : AvxWidth) (op : AvxOperation w) : Prop :=
  match op with
  | .movups .. | .movdqa .. | .movdqu .. | .vmovdqa .. | .vmovdqu .. | .vmovdqu32 ..
  | .vmovIn .. | .vmovOut .. | .vmovq .. | .vpadd .. | .vpshufb .. | .vpternlogd ..
  | .vinserti64x4 .. | .vzeroupper | .vpand .. | .vpandn .. | .vpor .. | .vpxor ..
  | .vpunpckl .. | .vpunpckh .. | .vpror .. | .vperm2i128 ..
  | .vpsll _ _ _ (.imm8 _) | .vpsrl _ _ _ (.imm8 _) | .padd .. | .pshufb ..
  | .palignr .. | .pblendw .. | .pshufd .. | .pand .. | .pandn .. | .por .. | .pxor ..
  | .punpckl .. | .punpckh .. | .psll _ _ (.imm8 _) | .psrl _ _ (.imm8 _)
  | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 .. => True
  | .subps .. | .addps .. | .vmovups .. | .movaps .. | .vmovaps .. | .vmovdqa32 ..
  | .vshufps .. | .vpermi2 .. | .vpsll .. | .vpsrl .. | .psll .. | .psrl .. =>
    before k p (.avx .W64 w op) = none

theorem vector_checked (w : AvxWidth) (op : AvxOperation w) : vector k p w op := by
  cases op <;> first
    | exact True.intro
    | rfl
    | (rename_i arg; cases arg <;> first | exact True.intro | rfl)

-- Mutate the real observer by deleting the first address or branch.
example (span : Std.Rco Kraken.AddressBound) (out : MachineState) :
    ¬ Covers (fun post => all (fun t => post t.tail)) := by
  intro h
  have dropped := h (.read (p := span) (c := fun _ => .done out) (.done out))
    (fun t _ => t = []) rfl
  cases dropped

example (cc : CondCode) (l : Label) :
    ¬ Branch k p (fun post => observe (.regular .W64 .W64 (.jcc cc l)) k p
      (fun t => post t.tail)) (cc.interp k.status) (Kraken.label! l) := by
  intro h
  have dropped := (h (fun t _ => t = [])).mp ((jcc k p .W64 cc l _).mpr rfl)
  cases dropped

end X86Observer.Check
