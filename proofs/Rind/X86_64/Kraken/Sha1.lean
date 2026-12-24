module
public import Rind.X86_64.Kraken.Returns
public import Rind.X86_64.Sha1Proof

/-! The integer SHA-1 blocks, in the linked text. -/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

set_option maxRecDepth 100000

theorem sha1_block_data_order_nohw : Returns { stack := true } Sha1.prog sha1.Pre sha1.Post :=
  returns (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := sha1.witness)
    ⟨sha1.pre_witness, by decide +kernel⟩ (leaf rfl) (by decide +kernel) sha1.correct.1
    (.inr fun p => p.saved _ (by decide))

/-- info: 'Rind.X86_64.Ground.sha1_block_data_order_nohw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha1_block_data_order_nohw

end Rind.X86_64.Ground
