module
public import Kraken.X64.OmniSemantics
public import Rind.CallBuffers
@[expose] public section

/-!
# How Rust calls x86_64 code on Kraken's machine

**Trusted.** A `Call` is a Rust computation, the release's code it runs and
what it passes. `Sound` is what Rust may conclude from running that code on
Kraken, the audited x86_64 model: any fact of the result that every run from
every `Entry` reaches at its return, within its `Frame`.

Kraken runs assembly and has no decoder, so a `Line` puts an instruction's
bytes beside the instruction. That one is the other is GNU objdump's word and
Kraken's parser's, which `admin/kraken-objects` checks of the release build.

`Rind.X86_64.Kraken.Calls` proves such a fact from a routine's contract, and
that every call with a description is `Possible`.
-/

open Aeneas.Std
namespace rind.x86_64.kraken
open abi

/-- One line of the release's code. A label takes no bytes, and the linker
fills in those a relocation names. -/
structure Line where
  size : Nat
  bytes : BitVec (8 * size)
  directive : Directive

/-- `prog` holds the code from its directive `n` on, each line at its size. -/
def Holds (code : List Line) (prog : Program) [Kraken.Layout prog] (n : Nat) : Prop :=
  ∀ i line, code[i]? = some line →
    prog[n + i]? = some line.directive ∧ Kraken.Layout.size (p := prog) (n + i) = line.size

/-- Kraken has no MXCSR and no opmask registers, which a call must keep. These
instructions change neither, and no other is allowed. -/
def allowed : Directive → Bool
  | .label _ => true
  | .instr (.regular _ _ op) => match op with
    | .mov .. | .lea .. | .push .. | .add .. | .sub .. | .cmp .. | .and .. | .xor .. | .shl .. | .shr .. | .ror ..
    | .rol .. | .bswap .. | .jcc .. | .jmp .. | .ret | .nop .. | .test .. => true
    | _ => false
  | .instr (.avx _ _ op) => match op with
    | .movdqu .. | .movdqa .. | .padd .. | .pshufb .. | .pshufd .. | .palignr .. | .pblendw .. | .sha256rnds2 ..
    | .sha256msg1 .. | .sha256msg2 .. => true
    | _ => false
  | _ => false

/-- Where an argument is: in a register or, for a `static`, at its symbol. -/
inductive Place where
  | reg (r : Reg64)
  | symbol (label : String)
  deriving DecidableEq

/-- The registers a System V function may change. -/
def volatile : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- One call of a System V function, whose result, `α`, is its mutable buffers'
final contents. Memory has room for its return address too, and every buffer
ends below the top of the address space.

Aeneas has slices of up to `2^64` bytes. Rust's objects span at most
`isize::MAX`, so a call that takes a slice assumes it is shorter than `2^63`:
with none left for the stack, a longer one's call would have no entry state,
and `Sound` would then conclude anything. -/
structure CallDesc (α : Type) [abi.Layout α] where
  /-- What each place holds. -/
  args : List (Place × Arg)
  /-- How many bytes below the stack pointer the code may use. -/
  stack : Nat := 0
  -- The places are distinct, `rsp` passes nothing, any final bytes are some
  -- result, and memory has room for everything.
  regs : (args.map (·.1)).Nodup := by simp
  rsp : ∀ a ∈ args, a.1 ≠ .reg .rsp := by simp
  onto : ∀ m (at_ : Place → BitVec 64), ∃ r : α, bytes r = held m (writable args at_)
  room : stack + 8 + (args.map (·.2.room)).sum < 2 ^ 64 := by simp [Arg.room] <;> scalar_tac

def memory (k : MachineData) (x : BitVec 64) : BitVec 8 := (k.dmem[x]?.map UInt8.toBitVec).getD 0

section
variable {α : Type} [abi.Layout α] (d : CallDesc α) [Kraken.Labels] (k : MachineData)

def Place.at (k : MachineData) : Place → BitVec 64
  | reg r => k.regs.get64 r
  | symbol label => (Kraken.label! label).toBitVec

/-- The memory only the call uses, from the state it starts in: its stack, then its mutable buffers. -/
def CallDesc.own : List Buffer :=
  ⟨k.regs.get64 .rsp - BitVec.ofNat 64 d.stack, d.stack⟩ :: writable d.args (Place.at k)

/-- The memory it may only read: its return address, then its shared buffers. -/
def CallDesc.inputs : List Buffer := ⟨k.regs.get64 .rsp, 8⟩ :: shared d.args (Place.at k)

/-- `k` is the state right after a `call` that returns to `ra`. -/
structure Entry (ra : Int64) : Prop where
  args : ∀ a ∈ d.args, a.2.At (memory k) (a.1.at k)
  ret : memoryBytes (memory k) (k.regs.get64 .rsp) 8 = ra.toBitVec.toLEBytes
  own : (d.own k).Pairwise Buffer.Apart
  inputs : ∀ r ∈ d.inputs k, ∀ w ∈ d.own k, r.Apart w
  /-- Rust's allocations end below the top of the address space. -/
  mapped : ∀ b ∈ d.inputs k ++ d.own k, b.base.toNat + b.len < 2 ^ 64 ∧ ∀ x, b.Has x → x ∈ k.dmem
  df : k.df = false

/-- What the caller relies on back at `ra`. -/
structure Frame (ra : Int64) (out : MachineState) : Prop where
  pc : out.pc = ra
  rsp : out.data.regs.get64 .rsp = k.regs.get64 .rsp + 8
  gpr : ∀ r ≠ .rsp, r ∉ volatile → out.data.regs.get64 r = k.regs.get64 r
  mem : ∀ x ∈ k.dmem, (∀ b ∈ d.own k, ¬ b.Has x) → out.data.dmem[x]? = k.dmem[x]?
  df : out.data.df = false

/-- What Rust reads back. -/
def CallDesc.Returned (out : MachineData) (r : α) : Prop := bytes r = held (memory out) (writable d.args (Place.at k))

end

/-- Every byte an instruction writes is in one of the buffers. -/
def Writes (buffers : List Buffer) : Effects → Prop
  | .require_write_access span ok =>
    (∀ x : BitVec 64, span.lower.val ≤ x.toNat → x.toNat < span.upper.val → ∃ b ∈ buffers, b.Has x) ∧
      Writes buffers (ok ())
  | .require_read_access _ ok | .require_exec_access _ ok => Writes buffers (ok ())
  | @Kraken.Effects.undefined _ α _ ok => ∀ v : α, Writes buffers (ok v)
  | .done _ => True
  | _ => False

/-- One step of Kraken's that ends in `post` and writes only the buffers. -/
def step (e : Executable) (buffers : List Buffer) (s : MachineState) (post : MachineState → Prop) : Prop :=
  step1 e s post ∧ Writes buffers (Executable.step e s .done)

/-- A Rust computation that calls the release's code. -/
structure Call (α : Type) [abi.Layout α] where
  rust : Result α
  code : List Line
  desc : CallDesc α

/-- Rust's result is what the code leaves in memory, wherever it is linked and
whatever Kraken leaves undefined. -/
def Sound {α : Type} [abi.Layout α] (c : Call α) : Prop :=
  ∀ Q : α → Prop,
    (c.code.all (allowed ·.directive) = true ∧
      ∀ (prog : Program) [Kraken.WellFormedLayout prog] (n : Nat), Holds c.code prog n →
        letI := prog.toExecutable.labels
        ∀ k ra, Entry c.desc k ra →
          Eventually (step prog.toExecutable (c.desc.own k))
            (fun out => Frame c.desc k ra out ∧ ∀ r, c.desc.Returned k out.data r → Q r)
            ⟨k, prog.toExecutable.addrOf n⟩) →
    WP.spec c.rust Q

end rind.x86_64.kraken
