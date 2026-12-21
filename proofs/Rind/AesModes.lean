module
public import Rind.Exec.AesModes
public import Rind.Aes
meta import Rind.Exec.AesModes
@[expose] public section
open Aeneas Aeneas.Std

/-!
# SP 800-38A's CTR and CBC modes, on bytes

The modes rind's `cipher::AesCtr`, `AesCbcEncryptingKey`, and
`AesCbcDecryptingKey` compute, over FIPS 197's AES on bytes, `aesBlock` and
`aesBlockDecrypt`, with CBC's PKCS#7 padding (RFC 5652, section 6.3). CTR's
counter blocks are SP 800-38A's standard incrementing function (appendix
B.1): the block read as a big-endian integer, whose low `m` bits count up
modulo `2^m` and whose other bits stay fixed. Nothing here is a target's.
-/

namespace rind.vale

-- SP 800-38A's appendix F: F.2.1 CBC-AES128.Encrypt and F.5.1
-- CTR-AES128.Encrypt, their first two blocks.
private def hex (s : String) : List (BitVec 8) :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List (BitVec 8)
    | a :: b :: rest => BitVec.ofNat 8 (16 * d a + d b) :: go rest
    | _ => []
  go s.toList

#guard cbcEncrypt .AES_128 (hex "2b7e151628aed2a6abf7158809cf4f3c") (hex "000102030405060708090a0b0c0d0e0f")
  (hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51") ==
  hex "7649abac8119b246cee98e9b12e9197d5086cb9b507219ee95db113a917678b2"
#guard cbcDecrypt .AES_128 (hex "2b7e151628aed2a6abf7158809cf4f3c") (hex "000102030405060708090a0b0c0d0e0f")
  (hex "7649abac8119b246cee98e9b12e9197d5086cb9b507219ee95db113a917678b2") ==
  hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51"
#guard aesCtr .AES_128 (hex "2b7e151628aed2a6abf7158809cf4f3c") 128 (hex "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")
  (hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51") ==
  hex "874d6191b620e3261bef6864990db6ce9806f66b7970fdff8617187bb9fffdff"
-- The same, its counter wrapping in its low 8 bits: the second block's counter
-- is `...fe00`, so it differs from the 128-bit count's `...ff00`.
#guard aesCtr .AES_128 (hex "2b7e151628aed2a6abf7158809cf4f3c") 8 (hex "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")
  (hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51") ==
  hex "874d6191b620e3261bef6864990db6cee3256531c56fd498e4670c36587faba6"
#guard pkcs7Unpad (pkcs7Pad (hex "0102")) == some (hex "0102")
#guard (pkcs7Pad []).length == 16
#guard pkcs7Unpad (hex "0102030405060708090a0b0c0d0e0f00") == none

end rind.vale
