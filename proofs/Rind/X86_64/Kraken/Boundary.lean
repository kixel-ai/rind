module
public import Rind.X86_64.Boundary
public import Rind.X86_64.Kraken.Calls
public import Rind.X86_64.Kraken.Oblivious
@[expose] public section

/-! Kraken's calls and blocks name the release's code, which `binds` holds to the text of the proof. -/

def rind.x86_64.kraken.Timed (code : List kraken.Line) (Pre : Rind.X86_64.State → Prop)
    (Pub : Rind.X86_64.State → Rind.X86_64.State → Prop) : Prop :=
  ∃ N prog, Rind.X86_64.Ground.binds N prog code = true ∧ Rind.X86_64.Ground.ObliviousCall N prog Pre Pub

/-- `Timed` for an `asm!` block, which has no return. -/
def rind.x86_64.kraken.Block.Timed (code : List kraken.Line) (Pre : Rind.X86_64.State → Prop)
    (Pub : Rind.X86_64.State → Rind.X86_64.State → Prop) : Prop :=
  ∃ N prog, Rind.X86_64.Ground.binds N prog code [] = true ∧ Rind.X86_64.Ground.Oblivious N prog Pre Pub

instance : rind.abi.CallModel @rind.x86_64.kraken.Call.mk @rind.x86_64.kraken.Timed 0 := ⟨⟩
instance : rind.abi.CallModel @rind.x86_64.kraken.Block.mk @rind.x86_64.kraken.Block.Timed 0 := ⟨⟩
instance : rind.abi.CallModel @rind.x86_64.kraken.MemoryBlock.mk @rind.x86_64.kraken.Block.Timed 0 := ⟨⟩
