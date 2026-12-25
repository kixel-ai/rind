module
public import Rind.Aarch64.AsmLayout
public import Rind.Aarch64.SailCallLayout
public import Rind.Aarch64.SailMachineLayout
public import Rind.Aarch64.VgCallLayout
@[expose] public section

/-!
# A Rust call as proofs about RindIsa read it

`Rind.Aarch64.Aapcs64` trusts what a call means on Arm's machine. This file
says the same over RindIsa's state, whose registers a routine's proof names.
Nothing trusts it: `Rind.Aarch64.Aapcs64Proof` derives it from that rule.
-/

open Aeneas.Std VG VG.AArch64 ArmPilot.Routine
namespace rind.aarch64.model
open abi
open asm (S I)

/-- One call of a Rust function. -/
structure CallDesc (α : Type) [Layout α] extends Operands Reg α where
  /-- The vector registers the code may change: `volatileV` for a function. -/
  vectors : List VReg
  /-- The bytes of each Rust `static` that the code's relocations name. -/
  statics : List (String × List (BitVec 8)) := []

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
  whole : ∀ r ∈ refs d.args gpr ++ refMuts d.args gpr, r.base.toNat + r.len < 2 ^ 64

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

/-- Rust's `rust` calls the function `code` as described, on Arm's Sail model from its loaded words through RET. -/
def CallDesc.sail (rust : Result α) (code : Prog I) (d : CallDesc α) : SailCall α :=
  ⟨rust, code, Entry d, Frame d, fun s u => d.Returned s.vg.gpr u.vg.mem⟩

/-- `CallDesc.sail` for an inline block, which has no RET and ends at the word after it. -/
def CallDesc.sailBlock (rust : Result α) (code : Prog I) (d : CallDesc α) : SailBlockCall α :=
  ⟨rust, code, Entry d, Frame d, fun s u => d.Returned s.vg.gpr u.vg.mem⟩

/-- `CallDesc.sailBlock` for a block that returns `reg` alone, as a `usize` that Rust compares with zero. -/
def CallDesc.sailBlockUsize (rust : Result Usize) (code : Prog I) (reg : Reg) (d : CallDesc Unit) :
    SailBlockCall Usize :=
  ⟨rust, code, Entry d, Frame d, fun _ u r => r.val = 0 ↔ u.vg.gpr reg = 0⟩

/-- The process may use the call's memory. -/
structure Allowed (s : Running) : Prop where
  loads : ∀ p, InRegions (refs d.args (s.cpu.x ·.index) ++ refs d.tables s.image.symbols ++
    d.owned (s.cpu.x ·.index) s.cpu.sp) p 1 → s.image.loads p
  stores : ∀ p, InRegions (d.owned (s.cpu.x ·.index) s.cpu.sp) p 1 → s.image.stores p

/-- `CallDesc.sail` for a proof about the machine itself, with no RindIsa program or state. -/
def CallDesc.words (rust : Result α) (code : Object) (d : CallDesc α) : MachineCall α where
  rust := rust
  code := code
  entry s := LoadedCode s.image code s.cpu.pc ∧ Held d (s.cpu.x ·.index) s.cpu.sp s.cpu.mem s.image.symbols ∧
    Allowed d s
  frame s u := Preserves (fun x => InRegions (d.owned (s.cpu.x ·.index) s.cpu.sp) x 1) s.cpu u.cpu
  output s u := d.Returned (s.cpu.x ·.index) u.cpu.mem

end rind.aarch64.model
