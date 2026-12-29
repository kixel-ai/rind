module
import Rind.Mcu.ChaChaWitnesses
import Rind.Mcu.PanicFree
import Rind.Mcu.PolyWitnesses
import Rind.Mcu.WitnessMarks
import all Rind.FunsExternal
import all Rind.Mcu.FunsExternal

#check_witness rind.mcu.chacha20_new using rind.mcu.witness.chachaKey
#check_witness rind.mcu.chacha20_mask using rind.mcu.witness.mask
#check_witness rind.mcu.chacha.hchacha20_spec using rind.mcu.witness.hChaCha
#check_witness rind.mcu.chacha.cipher_spec using rind.mcu.witness.cipher
#check_witness rind.mcu.poly.absorb using rind.mcu.witness.absorb
#check_witness rind.mcu.poly.dot_spec using rind.mcu.witness.dot
#check_witness rind.mcu.poly.column_val using rind.mcu.witness.column
#check_witness rind.mcu.poly.normalize using rind.mcu.witness.normalize
#check_witness rind.mcu.poly.mac_spec using rind.mcu.witness.mac
#check_witness rind.mcu.chacha20poly1305.seal_spec using rind.mcu.witness.sealSpec
#check_witness rind.mcu.chacha20poly1305.open_spec using rind.mcu.witness.openTag
#check_witness rind.mcu.chacha20poly1305.encrypt_spec using rind.mcu.witness.encrypt
#check_witness rind.mcu.chacha20poly1305.decrypt_spec using rind.mcu.witness.decrypt
#check_witness rind.mcu.chacha20poly1305.xencrypt_spec using rind.mcu.witness.xencrypt
#check_witness rind.mcu.chacha20poly1305.xdecrypt_spec using rind.mcu.witness.xdecrypt
#check_witness rind.mcu.chacha20poly1305.chacha20_poly1305_new using rind.mcu.witness.chachaKey
#check_witness rind.mcu.chacha20poly1305.chacha20_poly1305_seal using rind.mcu.witness.chachaSeal
#check_witness rind.mcu.chacha20poly1305.chacha20_poly1305_seal_append_tag using rind.mcu.witness.chachaAppend
#check_witness rind.mcu.chacha20poly1305.chacha20_poly1305_open_separate_tag using rind.mcu.witness.chachaOpenTag
#check_witness rind.mcu.chacha20poly1305.chacha20_poly1305_open using rind.mcu.witness.chachaOpen
#check_witness rind.mcu.chacha20poly1305.randomized_nonce_key_new using rind.mcu.witness.bytes32
#check_witness rind.mcu.chacha20poly1305.randomized_nonce_key_seal_append_tag using rind.mcu.witness.randomAppend
#check_witness rind.mcu.chacha20poly1305.randomized_nonce_key_seal_append_tag_vec using rind.mcu.witness.randomAppendVec
#check_witness rind.mcu.chacha20poly1305.randomized_nonce_key_open using rind.mcu.witness.randomOpen
#check_witness rind.mcu.chacha20_poly1305_open_panic_free using rind.mcu.witness.chachaOpen
#check_witness rind.mcu.chacha20_poly1305_open_separate_tag_panic_free using rind.mcu.witness.chachaOpenTag
#check_witness rind.mcu.randomized_nonce_key_open_panic_free using rind.mcu.witness.randomOpen
