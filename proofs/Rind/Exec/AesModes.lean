module
public import Rind.Exec.Aes
@[expose] public section

namespace rind.vale

/-- The 16 bytes of the 128-bit big-endian integer `n`. -/
def be128 (n : Nat) : List (BitVec 8) :=
  (List.range 16).map fun i => BitVec.ofNat 8 (n / 256 ^ (15 - i))

/-- The 4 bytes of the 32-bit big-endian integer `n`. -/
def be32 (n : Nat) : List (BitVec 8) := (be128 n).drop 12

/-- The bytes `l` read as a big-endian integer. -/
def ofBe (l : List (BitVec 8)) : Nat :=
  l.foldl (fun a b => 256 * a + b.toNat) 0

/-- SP 800-38A's counter block `j` after `t0`, incrementing its low `m` bits. -/
def ctrBlock (m t0 j : Nat) : Nat :=
  t0 / 2 ^ m * 2 ^ m + (t0 % 2 ^ m + j) % 2 ^ m

/-- SP 800-38A's CTR mode: `data` XORed with the cipher of the counter blocks
from the 16 bytes `t0`, whose low `m` bits count. A final partial block uses
the first bytes of its keystream block. -/
def aesCtr (alg : Algorithm) (key : List (BitVec 8)) (m : Nat) (t0 data : List (BitVec 8)) :
    List (BitVec 8) :=
  (List.range data.length).map fun i =>
    data[i]! ^^^ (aesBlock alg key (be128 (ctrBlock m (ofBe t0) (i / 16))))[i % 16]!

def Ctr128Inputs (alg : Algorithm) (key t0 data : List (BitVec 8)) : Prop :=
  (alg = .AES_128 ∧ key.length = 16 ∨ alg = .AES_256 ∧ key.length = 32) ∧ t0.length = 16 ∧
    data.length < 2 ^ 32

def aesCtr128 (alg : Algorithm) (key t0 data : List (BitVec 8)) (_ : Ctr128Inputs alg key t0 data) :
    List (BitVec 8) :=
  (List.range data.length).map fun i =>
    data[i]! ^^^ (aesBlock alg key (be128 ((ofBe t0 + i / 16) % 2 ^ 128)))[i % 16]!

/-- SP 800-38A's CBC encryption of the whole blocks of `p`, the first chained
from `iv`. -/
def cbcEncrypt (alg : Algorithm) (key iv p : List (BitVec 8)) : List (BitVec 8) :=
  if p.length < 16 then [] else
    let c := aesBlock alg key (List.zipWith (· ^^^ ·) (p.take 16) iv)
    c ++ cbcEncrypt alg key c (p.drop 16)
termination_by p.length
decreasing_by simp; omega

/-- SP 800-38A's CBC decryption of the whole blocks of `c`, the first chained
from `iv`. -/
def cbcDecrypt (alg : Algorithm) (key iv c : List (BitVec 8)) : List (BitVec 8) :=
  if c.length < 16 then [] else
    List.zipWith (· ^^^ ·) (aesBlockDecrypt alg key (c.take 16)) iv ++
      cbcDecrypt alg key (c.take 16) (c.drop 16)
termination_by c.length
decreasing_by simp; omega

/-- PKCS#7 padding to a whole number of 16-byte blocks: from one to 16 bytes,
each the count. -/
def pkcs7Pad (p : List (BitVec 8)) : List (BitVec 8) :=
  p ++ List.replicate (16 - p.length % 16) (BitVec.ofNat 8 (16 - p.length % 16))

/-- The message PKCS#7 padded to the nonempty `d`, if its last byte `n` is
from 1 to 16 and its last `n` bytes are each `n`. -/
def pkcs7Unpad (d : List (BitVec 8)) : Option (List (BitVec 8)) :=
  match d.getLast? with
  | none => none
  | some last =>
    let n := last.toNat
    if 1 ≤ n ∧ n ≤ 16 ∧ n ≤ d.length ∧ ∀ b ∈ d.drop (d.length - n), b = last then
      some (d.take (d.length - n))
    else none

end rind.vale
