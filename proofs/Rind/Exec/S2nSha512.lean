module
@[expose] public section

/-!
# s2n-bignum's SHA-512 spec

These definitions come from `x86/proofs/utils/sha512_spec.ml` in
https://github.com/awslabs/s2n-bignum/pull/420 at
`7ef7ba7c2d830d9c713512035ae6eb4aa8fe0a2b` in rind's fork. HOL Light's
`EL n l` is `l[n]!`, `word_ror` is `rotateRight`, `word_ushr` is `>>>`, and
`word_add` is `+`, grouped as in HOL Light.

In `Rind.S2nSha512`, `block_eq` proves `block` computes `fips512.compressBlock`,
the Cryptol block function used by `Rind.Sha2`. Its `hashBlocks_eq` lifts
this equality to `compress` on any sequence of whole blocks.
-/

namespace rind.spec.s2n.sha512

/-- `sha512_choose`. -/
def choose (x y z : BitVec 64) : BitVec 64 := ((y ^^^ z) &&& x) ^^^ z
/-- `sha512_maj`. -/
def maj (x y z : BitVec 64) : BitVec 64 := (x &&& y) ||| ((x ||| y) &&& z)
/-- `sha512_hash_sigma_0`. -/
def hashSigma0 (x : BitVec 64) : BitVec 64 := x.rotateRight 28 ^^^ (x.rotateRight 34 ^^^ x.rotateRight 39)
/-- `sha512_hash_sigma_1`. -/
def hashSigma1 (x : BitVec 64) : BitVec 64 := x.rotateRight 14 ^^^ (x.rotateRight 18 ^^^ x.rotateRight 41)
/-- `sha512_msg_sigma_0`. -/
def msgSigma0 (x : BitVec 64) : BitVec 64 := x.rotateRight 1 ^^^ (x.rotateRight 8 ^^^ x >>> 7)
/-- `sha512_msg_sigma_1`. -/
def msgSigma1 (x : BitVec 64) : BitVec 64 := x.rotateRight 19 ^^^ (x.rotateRight 61 ^^^ x >>> 6)

/-- `sha512_constants`. -/
def constants : List (BitVec 64) :=
  [0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
   0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
   0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
   0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
   0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
   0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
   0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
   0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
   0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
   0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
   0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
   0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
   0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
   0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
   0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
   0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
   0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
   0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
   0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
   0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- `sha512_msg_schedule`. -/
def msgSchedule (m : List (BitVec 64)) (t : Nat) : BitVec 64 :=
  if t < 16 then m[t]!
  else msgSigma1 (msgSchedule m (t - 2)) + msgSchedule m (t - 7) +
    (msgSigma0 (msgSchedule m (t - 15)) + msgSchedule m (t - 16))
termination_by t
decreasing_by all_goals omega

/-- `sha512_round`. -/
def round (hsh : List (BitVec 64)) (k w : BitVec 64) : List (BitVec 64) :=
  let a := hsh[0]!; let b := hsh[1]!; let c := hsh[2]!; let d := hsh[3]!
  let e := hsh[4]!; let f := hsh[5]!; let g := hsh[6]!; let h := hsh[7]!
  let t1 := h + (hashSigma1 e + (choose e f g + (k + w)))
  let t2 := hashSigma0 a + maj a b c
  [t1 + t2, a, b, c, d + t1, e, f, g]

/-- `sha512_compress_rounds`. -/
def compressRounds (m hsh : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => hsh
  | n + 1 => round (compressRounds m hsh n) constants[n]! (msgSchedule m n)

/-- `sha512_block`. -/
def block (m hsh : List (BitVec 64)) : List (BitVec 64) :=
  let res := compressRounds m hsh 80
  [res[0]! + hsh[0]!, res[1]! + hsh[1]!, res[2]! + hsh[2]!, res[3]! + hsh[3]!,
   res[4]! + hsh[4]!, res[5]! + hsh[5]!, res[6]! + hsh[6]!, res[7]! + hsh[7]!]

/-- `sha512_hash_blocks`. -/
def hashBlocks (m : Nat → List (BitVec 64)) (hsh : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => hsh
  | n + 1 => block (m n) (hashBlocks m hsh n)

end rind.spec.s2n.sha512
