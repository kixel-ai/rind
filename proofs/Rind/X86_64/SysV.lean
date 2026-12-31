module
public import Rind.CallDesc
public import Rind.X86_64.AsmLayout
@[expose] public section

/-!
# How Rust calls x86_64 assembly

**Trusted.** A `CallDesc` lists what one Rust call passes, may change and
returns. This file and `Rind.CallDesc` say what that means for the machine:
`Entry` holds when the routine starts, Rust relies on `Frame` once it ends, and
`Operands.Returned` is how Rust reads the result. A call is a System V function
or an inline block, whose operands and clobbers name their registers.

`admin/assembly-wrapper-bindings` writes each description from the Rust.
`Rind.X86_64.SysVProof` proves that every description has an entry state and a
result, so no rule over them is vacuous (https://github.com/kixel-ai/rind/issues/2552).
-/

open Aeneas.Std VG VG.X86_64
namespace rind.x86_64.sysv
open abi
open asm (S I)

/-- The symbols and contents of the statics `registered_statics%` returns, each
a symbol, a Rust path and words, with the alignment of the path's Rust type. -/
def aligned (listed : List (String × String × List (BitVec 64))) (aligns : List (String × ℕ+)) : List (String × Arg) :=
  listed.map fun t => (t.1, .ref (t.2.2.flatMap BitVec.toLEBytes) ((aligns.lookup t.2.1).getD 1))

/-- One call of a Rust function. -/
structure CallDesc (α : Type) [Layout α] extends Operands Reg α where
  /-- Whether it may change `zmm0`–`zmm15`. -/
  low : Bool := false
  /-- Whether it may change `zmm16`–`zmm31`. -/
  high : Bool := false
  /-- Whether it may change `k1`–`k7`. -/
  masks : Bool := false
  /-- Whether it may use the return address, the 8 bytes at `rsp`, if it puts them back. -/
  ret : Bool := false
  /-- Whether it counts on the stack alignment System V gives a function: `rsp + 8` is a multiple of 16. -/
  sp16 : Bool := false
  /-- The integer arguments past the sixth, which Rust pushes above the return address. -/
  pushed : List (BitVec 64) := []
  /-- The Rust `static`s it reads, by the symbols its relocations name. -/
  statics : List (String × Arg) := []
  /-- Registers that repeat an argument, each with the register that holds it. -/
  same : List (Reg × Reg) := []
  /-- An address that all of its memory ends below, if it counts on one. No
  Rust allocation reaches `2 ^ 64`, and user space ends before `2 ^ 63`. -/
  limit : Option Nat := none
  -- Each register and symbol holds one thing, and memory has room for everything below the limit.
  distinct : (.rsp :: args.map (·.1) ++ same.map (·.1)).Nodup ∧ ∀ r ∈ same, r.2 ∉ same.map (·.1) := by simp
  symbols : (statics.map (·.1)).Nodup := by decide +kernel
  room : stack + (if sp16 then 15 else 0) + (if ret ∨ pushed ≠ [] then 8 + 8 * pushed.length else 0) + (statics.map (·.2.room)).sum +
      (args.map (·.2.room)).sum < min (2 ^ 64 + 1) (limit.getD (2 ^ 64 + 1)) := by
    first
    | simp [Arg.room] <;> scalar_tac
    | refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (show _ ≤ 2 ^ 31 by decide +kernel) _) _) ?_
      simp [Arg.room] <;> scalar_tac

/-- The registers a System V function may change. -/
def volatile : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

section
variable {α : Type} [Layout α] (d : CallDesc α)

/-- What Rust leaves for the code in memory alone, each with its address: the
pushed arguments, in one block above the return address, and the statics. -/
def CallDesc.constants (s : S) : List (Addr × Arg) :=
  (if d.pushed = [] then [] else [(s.vg.gpr .rsp + 8, .ref (d.pushed.flatMap BitVec.toLEBytes))]) ++
    d.statics.map (Prod.map s.vg.syms id)

/-- `rd` and `wr` let the code access exactly its buffers, its constants and,
by moving `rsp`, its stack. -/
structure Entry (s : S) : Prop extends d.Passed s.vg.gpr (s.vg.gpr .rsp) s.vg.mem where
  stack : s.lo.toNat + d.stack ≤ (s.vg.gpr .rsp).toNat
  rd : s.vg.rd = refs d.args s.vg.gpr ++ refs (d.constants s) id
  wr : s.vg.wr = (if d.ret then [⟨s.vg.gpr .rsp, 8⟩] else if d.stack = 0 then [] else [⟨s.vg.gpr .rsp, 0⟩]) ++
    refMuts d.args s.vg.gpr
  same : ∀ r ∈ d.same, s.vg.gpr r.1 = s.vg.gpr r.2
  constants : ∀ a ∈ d.constants s, a.2.At s.vg.mem a.1
  constant : ∀ r ∈ refs (d.constants s) id, ∀ w ∈ d.owned s.vg.gpr (s.vg.gpr .rsp), r.Disjoint w
  ret : d.ret → ∀ r ∈ s.vg.rd ++ refMuts d.args s.vg.gpr, r.Disjoint ⟨s.vg.gpr .rsp, 8⟩
  sp16 : d.sp16 → (s.vg.gpr .rsp).toNat % 16 = 8
  limit : ∀ l ∈ d.limit, ∀ r ∈ s.vg.rd ++ s.vg.wr, r.base.toNat + r.len < l

structure Frame (s u : S) : Prop where
  gpr : ∀ r ∉ d.clobbers, u.vg.gpr r = s.vg.gpr r
  low : d.low = false → (u.vg.xmm, u.vg.ymmHi, u.vg.zmmHi) = (s.vg.xmm, s.vg.ymmHi, s.vg.zmmHi)
  high : d.high = false → (u.vg.ymmH, u.vg.zmmHiH) = (s.vg.ymmH, s.vg.zmmHiH)
  masks : d.masks = false → u.k = s.k
  mxcsr : u.vg.mxcsr = s.vg.mxcsr
  mem : Outside (d.owned s.vg.gpr (s.vg.gpr .rsp)) s.vg.mem u.vg.mem

/-- Rust's `rust` runs `code` as described, where `run` says what running it means. -/
def CallDesc.callBy {Code : Type} (run : Code → S → List Leak → S → Prop) (rust : Result α) (code : Code)
    (d : CallDesc α) : Invocation S (List Leak) α Code run :=
  ⟨rust, code, Entry d, Frame d, fun s u => d.Returned s.vg.gpr u.vg.mem⟩

/-- Rust's `rust` runs `code` as described. -/
def CallDesc.call (rust : Result α) (code : Prog I) (d : CallDesc α) : Call I α := d.callBy (Exec I) rust code

/-- `CallDesc.call` for code that also returns a `u128`, its high half in `rdx` and its low half in `rax`. -/
def CallDesc.u128 (rust : Result (U128 × α)) (code : Prog I) (d : CallDesc α) : Call I (U128 × α) :=
  ⟨rust, code, Entry d, Frame d, fun s u r =>
    r.1.bv = u.vg.gpr .rdx ++ u.vg.gpr .rax ∧ d.Returned s.vg.gpr u.vg.mem r.2⟩

/-! ## VG's programs

These run on VG's own state, which has no limit on the stack but address 0 and
no opmask registers. VG's masked moves write `k1` without saying so, so a
description must let the code change them. -/

variable {β : Type} [Layout β]

/-- VG emits each constant table as a static aligned to 64 bytes. -/
def vgStatics (ts : List (String × List (BitVec 64))) : List (String × Arg) :=
  ts.map fun t => (t.1, .ref (t.2.flatMap BitVec.toLEBytes) 64)

/-- VG's state as a description reads it. -/
def ofVg (s : VG.X86_64.State) : S := { vg := s, lo := 0 }

/-- Rust's `rust` runs VG's `code` as described. Its result is `value` of the
buffers' final contents and of the `u32` that the code returns in `eax`. The
generator refuses to read that `u32` when Rust declares no result. -/
def CallDesc.vg (rust : Result α) (code : Prog VG.X86_64.isa) (d : CallDesc β) (value : β → U32 → α)
    (_ : d.masks = true := by rfl) : abi.Call VG.X86_64.isa α where
  rust := rust
  code := code
  entry s := Entry d (ofVg s)
  frame s u := Frame d (ofVg s) (ofVg u)
  output s u r := ∃ b, d.Returned s.gpr u.mem b ∧ r = value b ⟨(u.gpr .rax).setWidth 32⟩

/-- The `i`th word that Rust pushes above the return address. -/
def pushedWord (s : VG.X86_64.State) (i : Nat) : Addr := s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 (8 * (i + 1))) 64

/-- `s` with those words in the registers that stand for them. -/
def standIn (ptrs : List (Reg × Nat)) (s : VG.X86_64.State) : VG.X86_64.State :=
  { s with gpr := fun r => ((ptrs.lookup r).map (pushedWord s)).getD (s.gpr r) }

/-- `d`, pushing what `s` holds at each word that a register stands for. -/
def CallDesc.push (d : CallDesc β) (ptrs : List (Reg × Nat)) (s : VG.X86_64.State) : CallDesc β :=
  { d with
    pushed := d.pushed.mapIdx fun i w => if i ∈ ptrs.map (·.2) then pushedWord s i else w
    room := by simpa using d.room }

/-- `CallDesc.vg` for a call that pushes pointers to buffers. `d` describes each
such buffer as that of a register that stands for the pushed word, which `ptrs`
pairs with the word's place in `pushed`. The code finds the address on the stack
alone: this says nothing of what the machine's own register holds, and a
register that a function saves keeps that. -/
def CallDesc.vgPushed (rust : Result α) (code : Prog VG.X86_64.isa) (d : CallDesc β) (ptrs : List (Reg × Nat))
    (value : β → U32 → α) (_ : d.masks = true := by rfl)
    (_ : (.rsp :: ptrs.map (·.1)).Nodup ∧ (ptrs.map (·.2)).Nodup ∧ ∀ p ∈ ptrs, p.2 < d.pushed.length := by simp) :
    abi.Call VG.X86_64.isa α where
  rust := rust
  code := code
  entry s := Entry (d.push ptrs s) (ofVg (standIn ptrs s))
  frame s u := (∀ r ∉ d.clobbers, u.gpr r = s.gpr r) ∧
    Frame (d.push ptrs s) (ofVg (standIn ptrs s)) (ofVg { u with gpr := (standIn ptrs s).gpr })
  output s u r := ∃ b, d.Returned (standIn ptrs s).gpr u.mem b ∧ r = value b ⟨(u.gpr .rax).setWidth 32⟩

end

/-- Code whose Rust declaration returns `ρ` leaves it in the low bits of `rdx` and `rax`,
`rdx` above `rax`. System V leaves the bits above `ρ`'s own unspecified, so `read` drops them. -/
class Returns (ρ : Type) where
  read : BitVec 128 → ρ

instance : Returns Unit := ⟨fun _ => ()⟩
instance {ty : UScalarTy} : Returns (UScalar ty) := ⟨fun x => ⟨x.setWidth ty.numBits⟩⟩
instance {ty : IScalarTy} : Returns (IScalar ty) := ⟨fun x => ⟨x.setWidth ty.numBits⟩⟩

/-- `CallDesc.call` for code that returns a `ρ` or writes a buffer Rust drops. Rust's result
is `value` of the buffers' final contents and that `ρ`. -/
def CallDesc.callWith {α β ρ : Type} [Layout β] [Returns ρ] (rust : Result α) (code : Prog I)
    (d : CallDesc β) (value : β → ρ → α) : Call I α :=
  ⟨rust, code, Entry d, Frame d, fun s u r =>
    ∃ b, d.Returned s.vg.gpr u.vg.mem b ∧ r = value b (Returns.read (u.vg.gpr .rdx ++ u.vg.gpr .rax))⟩

end rind.x86_64.sysv
