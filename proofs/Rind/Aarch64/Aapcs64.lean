module
public import Rind.CallDesc
public import Rind.Aarch64.AsmLayout
public import Rind.Aarch64.SailCallLayout
public import Rind.Aarch64.SailMachineLayout
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

/-!
# How Rust calls aarch64 assembly

**Trusted.** A `CallDesc` lists what one Rust call passes, may change and
returns. This file and `Rind.CallDesc` say what that means for the machine:
`Entry` holds when the routine starts, Rust relies on `Frame` once it ends, and
`Operands.Returned` is how Rust reads the result. A call is an AAPCS64 function
or an inline block, whose operands and clobbers name their registers.

`admin/assembly-wrapper-bindings` writes each description from the Rust.
`Rind.Aarch64.Aapcs64Proof` proves that every description has an entry state, a
machine loaded with its code and a result, so no rule over them is vacuous
(https://github.com/kixel-ai/rind/issues/2552).
-/

open Aeneas.Std VG VG.AArch64 ArmPilot.Routine
namespace rind.aarch64.aapcs64
open abi
open asm (S I)

/-- One call of a Rust function. -/
structure CallDesc (α : Type) [Layout α] extends Operands Reg α where
  /-- The vector registers the code may change: `volatileV` for a function. -/
  vectors : List VReg
  /-- The bytes of each Rust `static` that the code's relocations name. -/
  statics : List (String × List (BitVec 8)) := []
  /-- An address that all of its buffers end below, if it counts on one. No
  Rust allocation reaches `2 ^ 64`. -/
  limit : Option Nat := none
  -- `sp` stays aligned, a symbol has one address, a linker can put the statics
  -- in the code's reach with room left for the arguments, and all of it fits
  -- below the limit.
  aligned : stack % 16 = 0 := by omega
  symbols : (statics.map (·.1)).Nodup := by decide +kernel
  near : statics = [] ∨ stack + (statics.map (·.2.length)).sum ≤ 2 ^ 31 := by
    first | exact .inl rfl | exact .inr (by decide +kernel)
  room : 2 ^ 31 + (args.map (·.2.room)).sum ≤ 2 ^ 64 := by simp [Arg.room] <;> scalar_tac
  below : ∀ l ∈ limit, stack + (statics.map (·.2.length)).sum + (args.map (·.2.room)).sum < l := by
    simp [Arg.room] <;> scalar_tac

/-- The symbols and bytes of the statics `registered_statics%` returns, each a symbol, a Rust path and words. -/
def staticBytes (listed : List (String × String × List (BitVec 32))) : List (String × List (BitVec 8)) :=
  listed.map fun t => (t.1, t.2.2.flatMap BitVec.toLEBytes)

/-- The general registers an AAPCS64 function may change. The model has no
`x18`, so no code changes it, and a function must also keep its link, `x30`. -/
def volatile : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14,
  .x15, .x16, .x17]

/-- The vector registers an AAPCS64 function may change. `Frame.low` keeps half of `v8`–`v15`. -/
def volatileV : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14,
  .v15, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31]

variable {α : Type} [Layout α] (d : CallDesc α)

def CallDesc.tables : List (String × Arg) := d.statics.map fun t => (t.1, .ref t.2)

/-- What holds of the registers, memory and symbols when the code starts. Only
the call's own memory is known to be apart from a static. -/
structure Held (gpr : Reg → Addr) (sp : Addr) (m : Mem) (syms : String → Addr) : Prop extends d.Passed gpr sp m where
  align : sp.toNat % 16 = 0
  statics : ∀ t ∈ d.tables, t.2.At m (syms t.1)
  constant : ∀ r ∈ refs d.tables syms, ∀ w ∈ d.owned gpr sp, r.Disjoint w
  limit : ∀ l ∈ d.limit, ∀ r ∈ refs d.args gpr ++ refMuts d.args gpr, r.base.toNat + r.len < l

/-- `rd` and `wr` let the code access exactly its buffers, its statics and its stack. -/
structure Entry (s : S) : Prop extends Held d s.vg.gpr s.vg.sp s.vg.mem s.vg.syms where
  rd : s.vg.rd = refs d.args s.vg.gpr ++ refs d.tables s.vg.syms
  wr : s.vg.wr = d.owned s.vg.gpr s.vg.sp

/-- The model also lacks FPCR, so no code changes it. -/
structure Frame (s u : S) : Prop where
  gpr : ∀ r ∉ d.clobbers, u.vg.gpr r = s.vg.gpr r
  v : ∀ r ∉ d.vectors, u.vg.v r = s.vg.v r
  low : ∀ r ∈ preservedV, (u.vg.v r).extractLsb' 0 64 = (s.vg.v r).extractLsb' 0 64
  rest : (u.vg.sp, u.x29, u.vg.dit) = (s.vg.sp, s.x29, s.vg.dit)
  mem : Outside (d.owned s.vg.gpr s.vg.sp) s.vg.mem u.vg.mem

/-- A machine can hold the code: every relocation names one of the call's
statics, so none is another function's. If no machine could, `SailRun` and
`SailBlock` would hold of every state. -/
abbrev Loads (code : Object) (statics : List (String × List (BitVec 8))) : Prop :=
  code.emitted.any (fun (ws, rs) => ws.length < 2 ^ 28 &&
    rs.all fun r => r.addend < 2 ^ 28 && statics.any (·.1 == r.sym)) = true

/-- Rust's `rust` calls the function `code` as described, on Arm's Sail model from its loaded words through RET. -/
def CallDesc.sail (rust : Result α) (code : Prog I) (d : CallDesc α)
    (_ : Loads code d.statics := by dsimp only; decide +kernel) : SailCall α :=
  ⟨rust, code, Entry d, Frame d, fun s u => d.Returned s.vg.gpr u.vg.mem⟩

/-- `CallDesc.sail` for an inline block, which has no RET and ends at the word after it. -/
def CallDesc.sailBlock (rust : Result α) (code : Prog I) (d : CallDesc α)
    (_ : Loads (inlineObject code) d.statics := by dsimp only; decide +kernel) : SailBlockCall α :=
  ⟨rust, code, Entry d, Frame d, fun s u => d.Returned s.vg.gpr u.vg.mem⟩

/-- `CallDesc.sailBlock` for a block that returns `reg` alone, as a `usize`.
Every use asks whether the result is zero, and a 32-bit `usize` could not equal
every register. -/
def CallDesc.sailBlockUsize (rust : Result Usize) (code : Prog I) (reg : Reg) (d : CallDesc Unit)
    (_ : Loads (inlineObject code) d.statics := by dsimp only; decide +kernel) : SailBlockCall Usize :=
  ⟨rust, code, Entry d, Frame d, fun _ u r => r.val = 0 ↔ u.vg.gpr reg = 0⟩

/-- `CallDesc.sail` for a function's loaded words, with no RindIsa program or
state, so `Preserves` says what an AAPCS64 function keeps. -/
def CallDesc.words (rust : Result α) (code : Object) (d : CallDesc α)
    (_ : Loads code d.statics := by dsimp only; decide +kernel)
    (_ : d.clobbers = volatile ∧ d.vectors = volatileV := by exact ⟨rfl, rfl⟩) : MachineCall α where
  rust := rust
  code := code
  entry s := LoadedCode s.image code s.cpu.pc ∧ Held d (s.cpu.x ·.index) s.cpu.sp s.cpu.mem s.image.symbols
  frame s u := Preserves (fun x => InRegions (d.owned (s.cpu.x ·.index) s.cpu.sp) x 1) s.cpu u.cpu
  output s u := d.Returned (s.cpu.x ·.index) u.cpu.mem

end rind.aarch64.aapcs64
