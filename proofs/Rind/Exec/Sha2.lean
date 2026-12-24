module
public import Rind.Exec.Prelude
public import Rind.Exec.Fips512
@[expose] public section

open rind.exec

namespace rind.spec.sha2

/-- The word that eight big-endian bytes encode. -/
def beWord (b : List Byte) : BitVec 64 :=
  (BitVec.packBE b).setWidth 64

/-- The bytes `u64::to_be_bytes` writes. -/
def beBytes (w : BitVec 64) : List Byte :=
  w.bytesBE

/-- A 128-byte block's sixteen big-endian words: Cryptol's
`split (join block) : [16][64]`. -/
def blockWords (block : List Byte) : List (BitVec 64) :=
  (List.range 16).map fun i => beWord ((block.drop (8 * i)).take 8)

/-- SHA-512's compression function, of the eight-word chaining value and a
block's sixteen words: cryptol-specs' `processBlock_Common`, defined in
`Primitive/Keyless/Hash/SHA.cry` at
https://github.com/GaloisInc/cryptol-specs/blob/fba861b858fc62e6f77e7bc033d81eff6c0af9df/Primitive/Keyless/Hash/SHA.cry#L65
with `SHA512.cry`'s constants and sigma functions, which is FIPS 180-4
section 6.4.2's, `fips512.compressBlock`. Irreducible, so that unification
never unfolds its 80 rounds. -/
@[irreducible]
def processBlock (h w : List (BitVec 64)) : List (BitVec 64) :=
  fips512.compressBlock h w

/-- The chaining value `h` takes after each 128-byte block of `bytes` in
turn: cryptol-specs' `processBlocks h bytes 0 (len / 128)` for at least one
block, which processes blocks from index 0 until `num * 128`, and the identity
for none. -/
def compress (h : List (BitVec 64)) (bytes : List Byte) : List (BitVec 64) :=
  if 128 ≤ bytes.length then
    compress (processBlock h (blockWords (bytes.take 128))) (bytes.drop 128)
  else h
termination_by bytes.length

/-- FIPS 180-4 5.1.2's padding of a message of bytes: a one bit, as the byte
0x80, then the fewest zeros that end it 128 bits short of a whole block, then
its length in bits as 128 big-endian bits. Cryptol's `pad`, for a message of
fewer than 2^125 bytes, whose length in bits fits. -/
def sha512Pad (m : List Byte) : List Byte :=
  m ++ 0x80 :: List.replicate ((239 - m.length % 128) % 128) 0 ++
    (BitVec.ofNat 128 (8 * m.length)).bytesBE

/-- SHA-512's initial value, `SHA512.cry`'s `H0`. -/
def sha512Iv : List (BitVec 64) :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- SHA-384's initial value, `SHA384.cry`'s `H0`. -/
def sha384Iv : List (BitVec 64) :=
  [0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
   0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4]

/-- SHA-512/256's initial value, `SHA512_256.cry`'s `H0`. -/
def sha512_256Iv : List (BitVec 64) :=
  [0x22312194fc2bf72c, 0x9f555fa3c84c64c2, 0x2393b86b6f53b151, 0x963877195940eabd,
   0x96283ee2a88effe3, 0xbe5e1e2553863992, 0x2b0199fc2c85b8aa, 0x0eb72ddc81c52ca2]

/-- The SHA-512 family's chaining value after a message, from initial value
`iv`, written out big-endian: Cryptol's `join (SHA_2_Common' ...)`. -/
def sha512Words (iv : List (BitVec 64)) (m : List Byte) : List Byte :=
  (compress iv (sha512Pad m)).flatMap beBytes

/-- SHA-512, Cryptol's `SHA512::sha` on a message of bytes. -/
def sha512 (m : List Byte) : List Byte := sha512Words sha512Iv m

/-- SHA-384, Cryptol's `SHA384::sha`: the first 48 bytes from its own
initial value. -/
def sha384 (m : List Byte) : List Byte := (sha512Words sha384Iv m).take 48

/-- SHA-512/256, Cryptol's `SHA512_256::sha`: the first 32 bytes from its own
initial value. -/
def sha512_256 (m : List Byte) : List Byte := (sha512Words sha512_256Iv m).take 32

end rind.spec.sha2
