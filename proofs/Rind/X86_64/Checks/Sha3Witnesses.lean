module
import Rind.X86_64.AssemblyWitnesses
import Rind.X86_64.Sha3Witnesses
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal

#check_witness rind.x86_64.sha3_family_digest using rind.x86_64.witness.sha3Digest
#check_witness rind.x86_64.sha3_family_context using rind.x86_64.witness.sha3Context
#check_witness rind.x86_64.sha3_family_finish_reset using rind.x86_64.witness.sha3FinishReset
#check_witness rind.x86_64.sha3Family_fips202 using rind.witness.noArguments
#check_witness rind.x86_64.sponge_new_spec using rind.x86_64.witness.spongeNew
#check_witness rind.x86_64.sponge_absorb_spec using rind.x86_64.witness.absorb
#check_witness rind.x86_64.sponge_finish_spec using rind.x86_64.witness.spongeFinish
#check_witness rind.x86_64.squeezing_squeeze_spec using rind.x86_64.witness.squeeze
#check_witness rind.x86_64.shake128x4_new_spec using rind.x86_64.witness.shake128New
#check_witness rind.x86_64.shake128x4_squeeze_spec using rind.x86_64.witness.shake128Squeeze
#check_witness rind.x86_64.shake256_batch_spec using rind.x86_64.witness.shake256Batch
#check_witness rind.x86_64.s2n.sha3_keccak_f1600_ct using rind.x86_64.witness.assembly.sha3_keccak_f1600_ct
