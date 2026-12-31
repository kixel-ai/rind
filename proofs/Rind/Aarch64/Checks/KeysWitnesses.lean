module
import Rind.Aarch64.WitnessMarks
import Rind.SpecWitnesses
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

#check_witness rind.der.decodeSec1_der using rind.witness.derDecodeSec1
#check_witness rind.der.decodeSec1Pkcs8_der using rind.witness.derDecodeSec1Pkcs8
#check_witness rind.der.pkcs1Components_der using rind.witness.derPkcs1Components
#check_witness rind.der.privateComponents_der using rind.witness.derPrivate
#check_witness rind.der.pkcs8PrivateComponents_der using rind.witness.derPkcs8Private
#check_witness rind.der.readSpki_der using rind.witness.derReadSpki
#check_witness rind.der.decodeMlDsa_der using rind.witness.derMlDsa
#check_witness rind.der.ml_dsa_decode_pkcs8_spec using rind.witness.derWithOid
#check_witness rind.der.ml_dsa_decode_spki_spec using rind.witness.derWithOid
#check_witness rind.der.decodeSpki_der using rind.witness.derDecodeSpki
