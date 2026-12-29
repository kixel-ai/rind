module
import Rind.SpecWitnesses
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal

#check_witness rind.der.ecdsa_sig_from_bytes_panic_free using rind.witness.derBytesInput
#check_witness rind.der.der_to_fixed_panic_free using rind.witness.derFixedBuffer
#check_witness rind.der.decode_rsa_public_key_panic_free using rind.witness.derBytesInput
#check_witness rind.der.pkcs8_decode_panic_free using rind.witness.derWithAlgorithms
#check_witness rind.der.sec1_decode_panic_free using rind.witness.derWithOid
#check_witness rind.der.sec1_decode_pkcs8_panic_free using rind.witness.derWithOid
#check_witness rind.der.spki_decode_panic_free using rind.witness.derWithAlgorithms
#check_witness rind.der.pkcs1_components_panic_free using rind.witness.derBytesInput
#check_witness rind.der.spki_components_panic_free using rind.witness.derBytesInput
#check_witness rind.der.private_components_panic_free using rind.witness.derBytesInput
#check_witness rind.der.pkcs8_private_components_panic_free using rind.witness.derBytesInput
