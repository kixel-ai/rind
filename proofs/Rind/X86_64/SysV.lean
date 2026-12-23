module
public import Aeneas
public import Rind.Abi
public import Rind.MemoryBytes
public import Rind.X86_64.AsmLayout
@[expose] public section

/-!
# How Rust calls x86_64 assembly

**Trusted.** A `CallDesc` lists what one Rust call passes, may change and
returns. This file says what that means for the machine: `Entry` holds when
the routine starts, Rust relies on `Frame` once it ends, and `Output` is how
Rust reads the result. A call is a System V function or an inline block, whose
operands and clobbers name their registers.

`admin/assembly-wrapper-bindings` writes each description from the Rust.
`Rind.X86_64.SysVProof` proves that every description has an entry state and a
result, so no rule over them is vacuous (https://github.com/kixel-ai/rind/issues/2552).
-/

open Aeneas.Std
open VG VG.X86_64
namespace rind.x86_64.sysv
open asm (S I)

/-- The bytes a Rust value occupies: integers are little-endian, and arrays and
slices hold their elements in order. -/
class Layout (α : Type) where
  bytes : α → List (BitVec 8)
export Layout (bytes)
instance {ty} : Layout (UScalar ty) := ⟨(·.bv.toLEBytes)⟩
instance {ty} : Layout (IScalar ty) := ⟨(·.bv.toLEBytes)⟩
instance {α n} [Layout α] : Layout (Aeneas.Std.Array α n) := ⟨(·.val.flatMap bytes)⟩
instance {α} [Layout α] : Layout (Slice α) := ⟨(·.val.flatMap bytes)⟩

/-- What a register holds: an integer, or a pointer to bytes that are shared
and constant (`ref`) or the call's alone (`refMut`), at a multiple of `align`. -/
inductive Arg where
  | imm (value : BitVec 64)
  | ref (bytes : List (BitVec 8)) (align : ℕ+ := 1)
  | refMut (bytes : List (BitVec 8)) (align : ℕ+ := 1)

/-- Register value `p` and memory `m` hold the argument. -/
def Arg.At (m : Mem) (p : BitVec 64) : Arg → Prop
  | imm value => p = value
  | ref bytes align | refMut bytes align => memoryBytes m p bytes.length = bytes ∧ p.toNat % align = 0

/-- The most memory the argument needs, with the padding that aligns it. -/
def Arg.room : Arg → Nat
  | imm _ => 0
  | ref bytes align | refMut bytes align => bytes.length + (align - 1)

def refs (args : List (Reg × Arg)) (gpr : Reg → Addr) : List Region := args.filterMap fun
  | (r, .ref bytes _) => some ⟨gpr r, bytes.length⟩
  | _ => none

def refMuts (args : List (Reg × Arg)) (gpr : Reg → Addr) : List Region := args.filterMap fun
  | (r, .refMut bytes _) => some ⟨gpr r, bytes.length⟩
  | _ => none

def contents (m : Mem) (regions : List Region) : List (BitVec 8) :=
  regions.flatMap fun r => memoryBytes m r.base r.len

/-- One call of a Rust function whose result, `α`, is its mutable buffers' final contents. -/
structure CallDesc (α : Type) [Layout α] where
  args : List (Reg × Arg)
  /-- How many bytes below the stack pointer the code may use. -/
  stack : Nat := 0
  /-- The general registers the code may change: `volatile` for a function. -/
  clobbers : List Reg
  /-- Whether it may change `zmm16`–`zmm31` and `k1`–`k7`. It may always change `zmm0`–`zmm15`. -/
  high : Bool := false
  -- The registers are distinct, memory has room for everything, and any final
  -- bytes are some result.
  regs : (.rsp :: args.map (·.1)).Nodup := by simp
  fits : stack < 2 ^ 64 ∧ stack + (args.map (·.2.room)).sum ≤ 2 ^ 64 := by simp [Arg.room] <;> scalar_tac
  onto : ∀ m gpr, ∃ r : α, bytes r = contents m (refMuts args gpr)

/-- The registers a System V function may change. -/
def volatile : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

variable {α : Type} [Layout α] (d : CallDesc α)

/-- The memory only the call uses: its stack, then its mutable buffers. -/
def owned (s : S) : List Region :=
  ⟨s.vg.gpr .rsp - BitVec.ofNat 64 d.stack, d.stack⟩ :: refMuts d.args s.vg.gpr

/-- `rd` and `wr` let the code access exactly its buffers and, by moving
`rsp`, its stack. -/
structure Entry (s : S) : Prop where
  args : ∀ a ∈ d.args, a.2.At s.vg.mem (s.vg.gpr a.1)
  stack : s.lo.toNat + d.stack ≤ (s.vg.gpr .rsp).toNat
  rd : s.vg.rd = refs d.args s.vg.gpr
  wr : s.vg.wr = (if d.stack = 0 then [] else [⟨s.vg.gpr .rsp, 0⟩]) ++ refMuts d.args s.vg.gpr
  owned : (owned d s).Pairwise Region.Disjoint
  shared : ∀ r ∈ refs d.args s.vg.gpr, ∀ w ∈ sysv.owned d s, r.Disjoint w

structure Frame (s u : S) : Prop where
  gpr : ∀ r ∉ d.clobbers, u.vg.gpr r = s.vg.gpr r
  high : d.high = false → (u.vg.ymmH, u.vg.zmmHiH, u.k) = (s.vg.ymmH, s.vg.zmmHiH, s.k)
  mxcsr : u.vg.mxcsr = s.vg.mxcsr
  mem : abi.Outside (owned d s) s.vg.mem u.vg.mem

def Output (s u : S) (r : α) : Prop := bytes r = contents u.vg.mem (refMuts d.args s.vg.gpr)

/-- Rust's `rust` runs `code` as described. -/
def CallDesc.call (rust : Result α) (code : Prog I) (d : CallDesc α) : abi.Call I α :=
  ⟨rust, code, Entry d, Frame d, Output d⟩

end rind.x86_64.sysv
