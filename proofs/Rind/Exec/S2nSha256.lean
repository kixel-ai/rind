module
@[expose] public section

/-!
# s2n-bignum's SHA-256 spec

The block wrapper comes from `x86/proofs/utils/sha256_spec.ml` in
https://github.com/awslabs/s2n-bignum/pull/415 at
`79120e64ed55e37c9652565ff272b7ef17f76738` in rind's fork. It uses the round
functions from upstream `arm/proofs/sha256.ml` at
`aa59eba476b9f08fd1f09b6db5ede656f2f48eb0`. HOL Light's `EL n l` is `l[n]!`,
`word_ror` is `rotateRight`, `word_ushr` is `>>>`, and `word_add` is `+`,
grouped as in HOL Light.

`Rind.S2nSha256` proves `block_eq` against the Cryptol block function in
`Rind.Exec.Fips256`. The proof does not rely on upstream accepting the wrapper.
-/

namespace rind.spec.s2n

/-- `sha_msg_sigma_0`. -/
def msgSigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 7 ^^^ (x.rotateRight 18 ^^^ x >>> 3)
/-- `sha_msg_sigma_1`. -/
def msgSigma1 (x : BitVec 32) : BitVec 32 := x.rotateRight 17 ^^^ (x.rotateRight 19 ^^^ x >>> 10)
/-- `sha_choose`. -/
def choose (x y z : BitVec 32) : BitVec 32 := ((y ^^^ z) &&& x) ^^^ z
/-- `sha_maj`. -/
def maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ||| ((x ||| y) &&& z)
/-- `sha_hash_sigma_0`. -/
def hashSigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 2 ^^^ (x.rotateRight 13 ^^^ x.rotateRight 22)
/-- `sha_hash_sigma_1`. -/
def hashSigma1 (x : BitVec 32) : BitVec 32 := x.rotateRight 6 ^^^ (x.rotateRight 11 ^^^ x.rotateRight 25)

/-- `sha256_constants`. -/
def constants : List (BitVec 32) :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- `sha256_msg_schedule`. -/
def msgSchedule (m : List (BitVec 32)) (t : Nat) : BitVec 32 :=
  if t < 16 then m[t]!
  else msgSigma1 (msgSchedule m (t - 2)) + msgSchedule m (t - 7) +
    (msgSigma0 (msgSchedule m (t - 15)) + msgSchedule m (t - 16))
termination_by t
decreasing_by all_goals omega

/-- `sha256_round`. -/
def round (hsh : List (BitVec 32)) (k w : BitVec 32) : List (BitVec 32) :=
  let a := hsh[0]!; let b := hsh[1]!; let c := hsh[2]!; let d := hsh[3]!
  let e := hsh[4]!; let f := hsh[5]!; let g := hsh[6]!; let h := hsh[7]!
  let t1 := h + (hashSigma1 e + (choose e f g + (k + w)))
  let t2 := hashSigma0 a + maj a b c
  [t1 + t2, a, b, c, d + t1, e, f, g]

/-- `sha256_compress_rounds`. -/
def compressRounds (m hsh : List (BitVec 32)) : Nat → List (BitVec 32)
  | 0 => hsh
  | n + 1 => round (compressRounds m hsh n) constants[n]! (msgSchedule m n)

/-- `sha256_block`. -/
def block (m hsh : List (BitVec 32)) : List (BitVec 32) :=
  let res := compressRounds m hsh 64
  [res[0]! + hsh[0]!, res[1]! + hsh[1]!, res[2]! + hsh[2]!, res[3]! + hsh[3]!,
   res[4]! + hsh[4]!, res[5]! + hsh[5]!, res[6]! + hsh[6]!, res[7]! + hsh[7]!]

/-- `sha256_hash_blocks`. -/
def hashBlocks (m : Nat → List (BitVec 32)) (hsh : List (BitVec 32)) : Nat → List (BitVec 32)
  | 0 => hsh
  | n + 1 => block (m n) (hashBlocks m hsh n)

end rind.spec.s2n
