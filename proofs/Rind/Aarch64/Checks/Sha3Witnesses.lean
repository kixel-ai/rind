module
import Rind.Aarch64.Sha3Witnesses
import Rind.Aarch64.WitnessMarks
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

#check_witness rind.aarch64.sha3_family_digest using rind.aarch64.witness.sha3Digest
#check_witness rind.aarch64.sha3_family_context using rind.aarch64.witness.sha3Context
#check_witness rind.aarch64.sha3_family_finish_reset using rind.aarch64.witness.sha3FinishReset
#check_witness rind.aarch64.sha3Family_fips202 using rind.witness.noArguments
#check_witness rind.aarch64.sponge_new_spec using rind.aarch64.witness.spongeNew
#check_witness rind.aarch64.sponge_absorb_spec using rind.aarch64.witness.absorb
#check_witness rind.aarch64.sponge_finish_spec using rind.aarch64.witness.spongeFinish
#check_witness rind.aarch64.squeezing_squeeze_spec using rind.aarch64.witness.squeeze
#check_witness rind.aarch64.shake128x4_new_spec using rind.aarch64.witness.shake128New
#check_witness rind.aarch64.shake128x4_squeeze_spec using rind.aarch64.witness.shake128Squeeze
#check_witness rind.aarch64.shake256_batch_spec using rind.aarch64.witness.shake256Batch
