module
public import Rind.X86_64.Kraken.Call
@[expose] public section

/-!
# How Rust runs an inline x86_64 block on Kraken's machine

**Trusted.** `Rind.X86_64.Kraken.Call` says how Rust calls a function. An
`asm!` block is no function: nothing pushes a return address, and it ends at
the first instruction after it. Rust relies on every register that the block
does not list as an output or a clobber, vectors included.

`Rind.X86_64.Kraken.Blocks` proves what a block's contract gives Rust, and that
every block with a description is `Possible`.
-/

open Aeneas.Std
namespace rind.x86_64.kraken
open abi

/-- One run of an inline block, whose places and memory are a call's. -/
structure BlockDesc (α : Type) [abi.Layout α] extends CallDesc α where
  /-- The general registers the block may change. -/
  clobbers : List Reg64
  /-- The vector registers it may change, at any width. -/
  vectors : List RegMm
  keeps_rsp : .rsp ∉ clobbers := by simp

section
variable {α : Type} [abi.Layout α] [Kraken.Labels] (k : MachineData)

/-- `k` is the state at the block's first instruction. -/
structure CallDesc.Start (d : CallDesc α) : Prop where
  args : ∀ a ∈ d.args, a.2.At (memory k) (a.1.at k)
  own : (d.own k).Pairwise Buffer.Apart
  inputs : ∀ r ∈ shared d.args (Place.at k), ∀ w ∈ d.own k, r.Apart w
  mapped : ∀ b ∈ shared d.args (Place.at k) ++ d.own k, b.base.toNat + b.len < 2 ^ 64 ∧ ∀ x, b.Has x → x ∈ k.dmem
  df : k.df = false

/-- What Rust relies on at `stop`, the address after the block. -/
structure BlockDesc.Stop (d : BlockDesc α) (stop : Int64) (out : MachineState) : Prop where
  pc : out.pc = stop
  gpr : ∀ r ∉ d.clobbers, out.data.regs.get64 r = k.regs.get64 r
  zmm : ∀ r ∉ d.vectors, out.data.zmms.get512 r = k.zmms.get512 r
  mem : ∀ x ∈ k.dmem, (∀ b ∈ d.own k, ¬ b.Has x) → out.data.dmem[x]? = k.dmem[x]?
  df : out.data.df = false

end

/-- A Rust computation that runs the release's code as an inline block. -/
structure Block (α : Type) [abi.Layout α] where
  rust : Result α
  code : List Line
  desc : BlockDesc α

/-- As `Sound` is for a call, from the block's first instruction to the address after its last. -/
def Block.Sound {α : Type} [abi.Layout α] (b : Block α) : Prop :=
  ∀ Q : α → Prop,
    (b.code.all (allowed ·.directive) = true ∧
      ∀ (prog : Program) [Kraken.WellFormedLayout prog] (n : Nat), Holds b.code prog n →
        letI := prog.toExecutable.labels
        ∀ k, b.desc.Start k →
          Eventually (step prog.toExecutable (b.desc.own k))
            (fun out => b.desc.Stop k (prog.toExecutable.addrOf (n + b.code.length)) out ∧
              ∀ r, b.desc.Returned k out.data r → Q r)
            ⟨k, prog.toExecutable.addrOf n⟩) →
    WP.spec b.rust Q

end rind.x86_64.kraken
