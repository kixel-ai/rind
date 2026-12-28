module
public import Rind.X86_64.Kraken.Returns
public import Rind.X86_64.Sha2Proof

/-! The scalar SHA-2 blocks, in the linked text. -/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

set_option maxRecDepth 100000

theorem sha256_block_data_order_nohw :
    Returns { symbols := ["K256"], stack := true } (Sha2.prog .scalar256)
      (sha2asm.Pre .scalar256) (sha2asm.Post .scalar256) :=
  returns (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := sha2asm.witness .scalar256)
    ⟨sha2asm.pre_witness _, by decide +kernel⟩ (leaf rfl) (by decide +kernel)
    sha2asm.sha256_block_data_order_nohw_correct.1 (.inr fun p => p.abi.1 _ (by decide))

theorem sha512_block_data_order_nohw :
    Returns { symbols := ["K512"], stack := true } (Sha2.prog .scalar512)
      (sha2asm.Pre .scalar512) (sha2asm.Post .scalar512) :=
  returns (by decide +kernel) rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩ (start := sha2asm.witness .scalar512)
    ⟨sha2asm.pre_witness _, by decide +kernel⟩ (leaf rfl) (by decide +kernel)
    sha2asm.sha512_block_data_order_nohw_correct.1 (.inr fun p => p.abi.1 _ (by decide))

/-- info: 'Rind.X86_64.Ground.sha256_block_data_order_nohw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha256_block_data_order_nohw

/-- info: 'Rind.X86_64.Ground.sha512_block_data_order_nohw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sha512_block_data_order_nohw

end Rind.X86_64.Ground
