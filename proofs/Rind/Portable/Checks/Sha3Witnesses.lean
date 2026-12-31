module
import Rind.Portable.Sha3Witnesses
import Rind.Portable.WitnessMarks
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.sha3_family_digest using rind.portable.witness.sha3Digest
#check_witness rind.portable.sha3_family_context using rind.portable.witness.sha3Context
#check_witness rind.portable.sha3_family_finish_reset using rind.portable.witness.sha3FinishReset
#check_witness rind.portable.sha3Family_fips202 using rind.witness.noArguments
#check_witness rind.portable.sponge_new_spec using rind.portable.witness.spongeNew
#check_witness rind.portable.sponge_absorb_spec using rind.portable.witness.absorb
#check_witness rind.portable.sponge_finish_spec using rind.portable.witness.spongeFinish
#check_witness rind.portable.squeezing_squeeze_spec using rind.portable.witness.squeeze
#check_witness rind.portable.shake128x4_new_spec using rind.portable.witness.shake128New
#check_witness rind.portable.shake128x4_squeeze_spec using rind.portable.witness.shake128Squeeze
#check_witness rind.portable.shake256_batch_spec using rind.portable.witness.shake256Batch
