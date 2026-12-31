module
public import Kraken.X64.OmniSemantics
public import Rind.CallDesc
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

An `asm!` block has no return address, so `Block` and `Block.Sound` say the same
of one that takes and gives registers alone.

`Rind.X86_64.Kraken.Calls` proves such a fact from a routine's contract, and
that every call with a description is `Possible`.
-/

open Aeneas.Std VG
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
    | .mov .. | .lea .. | .push .. | .add .. | .adc .. | .sub .. | .sbb .. | .neg .. | .dec .. | .mul .. | .imul ..
    | .cmp .. | .and .. | .or .. | .xor .. | .shl .. | .shr .. | .rol .. | .ror .. | .bswap .. | .jcc .. | .jmp .. | .ret | .nop .. => true
    | _ => false
  | _ => false

/-- Where an argument is: in a register or, for a `static`, at its symbol. -/
inductive Place where
  | reg (r : Reg64)
  | symbol (label : String)
  deriving DecidableEq

/-- The registers a System V function may change. -/
def volatile : List Place := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11].map .reg

/-- One call of a System V function. Memory has room for its return address
too, and every buffer ends below the top of the address space.

Aeneas has slices of up to `2^64` bytes. Rust's objects span at most
`isize::MAX`, so a call that takes a slice assumes it is shorter than `2^63`:
with none left for the stack, a longer one's call would have no entry state,
and `Sound` would then conclude anything. -/
structure CallDesc (α : Type) [abi.Layout α] extends Operands Place α where
  function : clobbers = volatile := by rfl
  rsp : ∀ a ∈ args, a.1 ≠ .reg .rsp := by simp
  room : stack + 8 + (args.map (·.2.room)).sum < 2 ^ 64 := by simp [Arg.room] <;> scalar_tac

def memory (k : MachineData) : Mem := fun x => (k.dmem[x]?.map UInt8.toBitVec).getD 0

section
variable {α : Type} [abi.Layout α] (d : CallDesc α) [Kraken.Labels] (k : MachineData)

def Place.at (k : MachineData) : Place → Addr
  | reg r => k.regs.get64 r
  | symbol label => (Kraken.label! label).toBitVec

/-- The memory only the call uses, from the state it starts in. -/
def CallDesc.own : List Region := d.owned (Place.at k) (k.regs.get64 .rsp)

/-- `k` is the state right after a `call` that returns to `ra`. -/
structure Entry (ra : Int64) : Prop extends d.Passed (Place.at k) (k.regs.get64 .rsp) (memory k) where
  ret : memoryBytes (memory k) (k.regs.get64 .rsp) 8 = ra.toBitVec.toLEBytes
  apart : ∀ r ∈ d.own k, Region.Disjoint ⟨k.regs.get64 .rsp, 8⟩ r
  /-- Rust's allocations end below the top of the address space. -/
  mapped : ∀ r ∈ ⟨k.regs.get64 .rsp, 8⟩ :: refs d.args (Place.at k) ++ d.own k,
    r.base.toNat + r.len < 2 ^ 64 ∧ ∀ x, r.Contains x 1 → x ∈ k.dmem
  df : k.df = false

/-- What the caller relies on back at `ra`. -/
structure Frame (ra : Int64) (out : MachineState) : Prop where
  pc : out.pc = ra
  rsp : out.data.regs.get64 .rsp = k.regs.get64 .rsp + 8
  gpr : ∀ r ≠ .rsp, .reg r ∉ d.clobbers → out.data.regs.get64 r = k.regs.get64 r
  mem : ∀ x ∈ k.dmem, (∀ r ∈ d.own k, ¬ r.Contains x 1) → out.data.dmem[x]? = k.dmem[x]?
  df : out.data.df = false

end

/-- Every byte an instruction writes is in one of the regions. -/
def Writes (regions : List Region) : Effects → Prop
  | .require_write_access span ok =>
    (∀ x : Addr, span.lower.val ≤ x.toNat → x.toNat < span.upper.val → ∃ r ∈ regions, r.Contains x 1) ∧
      Writes regions (ok ())
  | .require_read_access _ ok | .require_exec_access _ ok => Writes regions (ok ())
  | @Kraken.Effects.undefined _ α _ ok => ∀ v : α, Writes regions (ok v)
  | .done _ => True
  | _ => False

/-- One step of Kraken's that ends in `post` and writes only the regions. -/
def step (e : Executable) (regions : List Region) (s : MachineState) (post : MachineState → Prop) : Prop :=
  step1 e s post ∧ Writes regions (Executable.step e s .done)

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
            (fun out => Frame c.desc k ra out ∧ ∀ r, c.desc.Returned (Place.at k) (memory out.data) r → Q r)
            ⟨k, prog.toExecutable.addrOf n⟩) →
    WP.spec c.rust Q

/-- An `asm!` block of a Rust function that passes it no memory and says
`nomem` and `nostack`. Rust learns only whether `result` is zero: Lean allows a
32-bit `usize`, which cannot equal every register. -/
structure Block where
  rust : Result Usize
  code : List Line
  args : List (Reg64 × BitVec 64)
  /-- The registers Rust lets it change, besides the status flags. -/
  clobbers : List Reg64
  result : Reg64

/-- The registers hold what Rust passes. -/
def Block.Entry (b : Block) (k : MachineData) : Prop := ∀ a ∈ b.args, k.regs.get64 a.1 = a.2

/-- What the compiler's code relies on at `stop`, where it goes on. -/
structure Block.Frame (b : Block) (k : MachineData) (stop : Int64) (out : MachineState) : Prop where
  pc : out.pc = stop
  gpr : ∀ r ∉ b.clobbers, out.data.regs.get64 r = k.regs.get64 r
  zmm : ∀ r, out.data.zmms.get512 r = k.zmms.get512 r
  mem : ∀ x ∈ k.dmem, out.data.dmem[x]? = k.dmem[x]?
  df : out.data.df = k.df

/-- What the block leaves in its result register, as Rust reads it. -/
def Block.Returned (b : Block) (out : MachineState) (r : Usize) : Prop := r.val = 0 ↔ out.data.regs.get64 b.result = 0

/-- `Sound` for a block, which writes no memory and ends at the address after its last line. -/
def Block.Sound (b : Block) : Prop :=
  ∀ Q : Usize → Prop,
    (b.code.all (allowed ·.directive) = true ∧
      ∀ (prog : Program) [Kraken.WellFormedLayout prog] (n : Nat), Holds b.code prog n → ∀ k, b.Entry k →
        Eventually (step prog.toExecutable [])
          (fun out => b.Frame k (prog.toExecutable.addrOf (n + b.code.length)) out ∧ ∀ r, b.Returned out r → Q r)
          ⟨k, prog.toExecutable.addrOf n⟩) →
    WP.spec b.rust Q

end rind.x86_64.kraken
