module
public import Rind.Aarch64.Machine
public import Rind.CallDesc
@[expose] public section

/-!
# How Rust calls aarch64 assembly

**Trusted.** A `CallDesc` lists what one Rust call passes, may change and
returns. This file says what that means for ArmPilot's machine: `Entry` holds when
the routine starts, Rust relies on `Frame` once it ends, and `Returned` is how
Rust reads the result. A call is an AAPCS64 function or an inline block, whose
operands and clobbers name their registers by number.

`admin/assembly-wrapper-bindings` writes each description from the Rust.
`Rind.Aarch64.Aapcs64Possible` proves that every description has an entry state, a
machine loaded with its code and a result, so no rule over them is vacuous
(https://github.com/kixel-ai/rind/issues/2552).
-/

open Aeneas.Std ArmPilot
namespace rind.aarch64.aapcs64
open abi

/-- The `len` bytes from `base`, wrapping modulo 2⁶⁴. -/
structure Buffer where
  base : BitVec 64
  len : Nat

def Buffer.Has (b : Buffer) (p : BitVec 64) : Prop := (p - b.base).toNat < b.len
def Buffer.Apart (b c : Buffer) : Prop := ∀ p, b.Has p → ¬ c.Has p

section
variable {R : Type} (args : List (R × Arg)) (addr : R → BitVec 64)

/-- The buffers that `args` lets the code only read, by where their pointers are. -/
def shared : List Buffer := args.filterMap fun
  | (r, .ref bytes _) => some ⟨addr r, bytes.length⟩
  | _ => none

/-- The buffers that it lets the code write. -/
def writable : List Buffer := args.filterMap fun
  | (r, .refMut bytes _) => some ⟨addr r, bytes.length⟩
  | (r, .out size _) => some ⟨addr r, size⟩
  | _ => none
end

def held (m : BitVec 64 → BitVec 8) (buffers : List Buffer) : List (BitVec 8) :=
  buffers.flatMap fun b => memoryBytes m b.base b.len

/-- The registers an AAPCS64 function may change. `Frame` keeps half of v8–v15. -/
def volatile : List (Fin 31) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
def volatileV : List (Fin 32) := List.finRange 32

/-- The start of a Rust `static`, at a multiple of `align`. -/
structure Static where
  symbol : String
  bytes : List (BitVec 8)
  align : ℕ+ := 1

/-- The code only reads a static, wherever it is. -/
def Static.arg (t : Static) : Arg := .ref t.bytes t.align

/-- One call of a Rust function, whose result, `α`, is its mutable buffers' final contents. -/
structure CallDesc (α : Type) [Layout α] where
  /-- What each general register holds. -/
  args : List (Fin 31 × Arg)
  /-- How many bytes below the stack pointer the code may use. -/
  stack : Nat := 0
  /-- The general registers the code may change. -/
  clobbers : List (Fin 31) := volatile
  /-- The vector registers the code may change. -/
  vectors : List (Fin 32) := volatileV
  /-- What the code's relocations name besides functions. -/
  statics : List Static := []
  -- The registers are distinct, any final bytes are some result, `sp` stays
  -- aligned, a symbol has one address, and a linker can put the statics in the
  -- code's reach with room left for the arguments.
  regs : (args.map (·.1)).Nodup := by simp
  onto : ∀ m (x : Fin 31 → BitVec 64), ∃ r : α, bytes r = held m (writable args x)
  aligned : stack % 16 = 0 := by omega
  symbols : (statics.map (·.symbol)).Nodup := by decide +kernel
  near : statics = [] ∨ stack + (statics.map (·.arg.room)).sum ≤ 2 ^ 31 := by
    first | exact .inl rfl | exact .inr (by decide +kernel)
  room : 2 ^ 31 + stack + (args.map (·.2.room)).sum < 2 ^ 64 := by simp [Arg.room] <;> scalar_tac

variable {α : Type} [Layout α] (d : CallDesc α)

def CallDesc.tables : List (String × Arg) := d.statics.map fun t => (t.symbol, t.arg)

/-- The buffers the call may write, by its registers at entry. -/
def CallDesc.outputs (a : Machine) : List Buffer := writable d.args fun r => a.x r

/-- The memory only the call uses: its stack, then those buffers. -/
def CallDesc.owned (a : Machine) : List Buffer := ⟨a.sp - BitVec.ofNat 64 d.stack, d.stack⟩ :: d.outputs a

/-- The buffers and statics it may only read. -/
def CallDesc.inputs (s : Running) : List Buffer :=
  shared d.args (fun r => s.cpu.x r) ++ shared d.tables s.image.symbols

/-- What holds when the code starts. Nothing overlaps what the call owns, and
the stack does not wrap around the address space, and every Rust object ends
below 2⁶⁴, as `core::ptr` guarantees of an allocation. -/
structure Entry (code : Code) (s : Running) : Prop where
  loaded : code.Loaded s.image s.cpu.pc
  align : s.cpu.sp.toNat % 16 = 0
  args : ∀ a ∈ d.args, a.2.At s.cpu.mem (s.cpu.x a.1)
  statics : ∀ t ∈ d.tables, t.2.At s.cpu.mem (s.image.symbols t.1)
  owned : (d.owned s.cpu).Pairwise Buffer.Apart
  inputs : ∀ r ∈ d.inputs s, ∀ w ∈ d.owned s.cpu, r.Apart w
  room : d.stack ≤ s.cpu.sp.toNat
  whole : ∀ b ∈ d.inputs s ++ d.outputs s.cpu, b.base.toNat + b.len < 2 ^ 64

/-- What the code keeps from its entry `a` to its exit `b`. The machine lacks
FPCR, which no code changes. -/
structure Frame (a b : Machine) : Prop where
  x : ∀ r ∉ d.clobbers, b.x r = a.x r
  v : ∀ r ∉ d.vectors, (b.z r).setWidth 128 = (a.z r).setWidth 128
  low : ∀ r < 16, 8 ≤ r → (b.z r).setWidth 64 = (a.z r).setWidth 64
  sp : b.sp = a.sp
  dit : b.dit = a.dit
  mem : ∀ p, (∀ w ∈ d.owned a, ¬ w.Has p) → b.mem p = a.mem p

/-- The final contents of the buffers that `a` passed. -/
def CallDesc.Returned (a b : Machine) (r : α) : Prop := bytes r = held b.mem (d.outputs a)

/-- A linker can place the code: each callee has one body, which no static
shares its symbol with, every address loaded is a static's or a callee's, every
call is to a callee, and it all fits in reach of a BL. If none could, no machine
would be in an entry state. -/
def Linkable (code : Code) (statics : List Static) : Bool :=
  let names := code.callees.map (·.1)
  let body := code.body ++ code.callees.flatMap (·.2)
  decide names.Nodup && names.all (fun f => statics.all (·.symbol != f)) &&
  decide (({ body } : Code).size < 2 ^ 25) && body.all fun
    | .words _ => true
    | .address _ symbol offset =>
      decide (offset < 2 ^ 25) && (names.contains symbol || statics.any (·.symbol == symbol))
    | .call symbol => names.contains symbol

/-- A call whose rule reads the machine's own run. -/
abbrev Call (α : Type) := Invocation Running (List (BitVec 64)) α Code Code.Runs

/-- Rust's `rust` calls `code` as described. -/
def CallDesc.call (rust : Result α) (code : Code) (d : CallDesc α)
    (_ : Linkable code d.statics = true := by dsimp only; decide +kernel) : Call α where
  rust := rust
  code := code
  entry := Entry d code
  frame s u := Frame d s.cpu u.cpu
  output s u := d.Returned s.cpu u.cpu

/-- `CallDesc.call` for code that returns the register `reg` alone, as a
`usize`. Every use asks whether the result is zero, and a 32-bit `usize` could
not equal every register. -/
def CallDesc.callUsize (rust : Result Usize) (code : Code) (reg : Fin 31) (d : CallDesc Unit)
    (_ : Linkable code d.statics = true := by dsimp only; decide +kernel) : Call Usize where
  rust := rust
  code := code
  entry := Entry d code
  frame s u := Frame d s.cpu u.cpu
  output _ u r := r.val = 0 ↔ u.cpu.x reg = 0

end rind.aarch64.aapcs64
