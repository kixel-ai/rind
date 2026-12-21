module
public import Rind.Exec.AesInverse
@[expose] public section

namespace rind.vale

/-- FIPS 197's cipher of the 16 bytes `block` under the key bytes `key`, as
Vale's `aes_encrypt_LE` reads both, little-endian. -/
def aesBlock (alg : Algorithm) (key block : List (BitVec 8)) : List (BitVec 8) :=
  leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 block))

/-- RFC 9001's AES header-protection mask: the first five bytes of the sample's
AES cipher under the header-protection key. -/
def aesHeaderMask (alg : Algorithm) (key sample : List (BitVec 8)) : List (BitVec 8) :=
  (aesBlock alg key sample).take 5

/-- FIPS 197's decryption of the 16 bytes `block` under the key bytes `key`,
both read little-endian as `aesBlock` reads them. -/
def aesBlockDecrypt (alg : Algorithm) (key block : List (BitVec 8)) : List (BitVec 8) :=
  leQuad32ToBytes (aesDecrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 block))

end rind.vale
