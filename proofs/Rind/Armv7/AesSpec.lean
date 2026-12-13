module
public import Rind.Armv7.AesInverseTables
public import Rind.Aes
public import Rind.S2nGcmAe
public import Rind.Bytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.s2n rind.s2n.gcm

/-!
# The AES specs of armv7's HOL Light proofs

Transliterations of the definitions `proofs/hol-light/armv7/`'s AES theorems
state their results in, as `Rind.S2nGcm` does s2n-bignum's: the
crypto-extension cipher `aesv8_encrypt` over s2n-bignum's `aese` and `aesmc`
(`arm/proofs/utils/aes.ml`, over `common/aes.ml`'s tables), its inverse, the
key schedules and counter block of `aesv8_spec.ml` and `aes_ctr32_spec.ml`,
CBC's chaining in `aes_hw_cbc_encrypt.ml`, FIPS 197's cipher
`aes_fips_cipher` (`aes_cipher_spec.ml`) and AES-192 schedule
(`common/fips197_192.ml`) that the NEON theorems state, their equivalent inverse keys
(`vpaes_set_decrypt_key.ml`), their key forms `vpaes_schedule`,
`vpaes_dec_schedule` and `bsaes_schedule`, and the chaining value in
`bsaes_cbc_encrypt.ml`. `Rind.Armv7.Generated.HolLight`'s
axioms name them through `admin/hol-axioms-armv7.toml`'s vocabulary, and
`Rind.Armv7.AesHw` and `Rind.Armv7.AesNeon` prove them Vale's.
-/

namespace rind.armv7

/-! ## The instructions, from s2n-bignum's `common/aes.ml` and
`arm/proofs/utils/aes.ml` at rind's pin (ff331f43) -/

/-- `aes_shift_rows`. -/
def aesShiftRows (op : BitVec 128) : BitVec 128 :=
  wordJoinList16x8 ([88, 48, 8, 96, 56, 16, 104, 64, 24, 112, 72, 32, 120, 80, 40, 0].map fun p => op.extractLsb' p 8)

/-- `aes_mix_columns`. -/
def aesMixColumns (op : BitVec 128) : BitVec 128 :=
  wordJoinList16x8
    [aesMixWord op 120 96 104 112, aesMixWord op 112 120 96 104, aesMixWord op 104 112 120 96,
     aesMixWord op 96 104 112 120, aesMixWord op 88 64 72 80, aesMixWord op 80 88 64 72,
     aesMixWord op 72 80 88 64, aesMixWord op 64 72 80 88, aesMixWord op 56 32 40 48,
     aesMixWord op 48 56 32 40, aesMixWord op 40 48 56 32, aesMixWord op 32 40 48 56,
     aesMixWord op 24 0 8 16, aesMixWord op 16 24 0 8, aesMixWord op 8 16 24 0, aesMixWord op 0 8 16 24]

/-- `aese`: `AESE`, the key XORed in, then `ShiftRows` and `SubBytes`. -/
def aese (d n : BitVec 128) : BitVec 128 := aesSubBytes joinedGf2 (aesShiftRows (d ^^^ n))

/-- `aesmc`: `AESMC`, `MixColumns`. -/
def aesmc (n : BitVec 128) : BitVec 128 := aesMixColumns n

/-! ## `aesv8_spec.ml` and `aes_ctr32_spec.ml` -/

/-- `aesv8_rounds`: `AESE` and `AESMC` with each key in turn. -/
def aesv8Rounds : List (BitVec 128) → BitVec 128 → BitVec 128
  | [], s => s
  | k :: ks, s => aesv8Rounds ks (aesmc (aese s k))

/-- `aesv8_encrypt`: the rounds with all keys but the last two, `AESE` with
the second to last, then the last XORed in. -/
def aesv8Encrypt (ks : List (BitVec 128)) (b : BitVec 128) : BitVec 128 :=
  aese (aesv8Rounds ks.dropLast.dropLast b) ks.dropLast.getLast! ^^^ ks.getLast!

/-- `aesv8_dec_rounds`: `AESD` and `AESIMC` with each key in turn. -/
def aesv8DecRounds : List Quad32 → Quad32 → Quad32
  | [], s => s
  | k :: ks, s => aesv8DecRounds ks (aesimc (aesd s k))

/-- `aesv8_decrypt`: the inverse rounds, with `AESD` and XOR in the last round. -/
def aesv8Decrypt (ks : List Quad32) (b : Quad32) : Quad32 :=
  aesd (aesv8DecRounds ks.dropLast.dropLast b) ks.dropLast.getLast! ^^^ ks.getLast!

/-- `aesv8_rcon`. -/
def aesv8Rcon (i : Nat) : BitVec 32 :=
  [0x01#32, 0x02#32, 0x04#32, 0x08#32, 0x10#32, 0x20#32, 0x40#32, 0x80#32, 0x1b#32, 0x36#32][i]!

/-- `aesv8_next_key`. -/
def aesv8NextKey (t : BitVec 128) (c : BitVec 32) : BitVec 128 :=
  let w0 := t.extractLsb' 0 32 ^^^ c
  let w1 := t.extractLsb' 32 32 ^^^ w0
  let w2 := t.extractLsb' 64 32 ^^^ w1
  let w3 := t.extractLsb' 96 32 ^^^ w2
  (w3 ++ w2) ++ (w1 ++ w0)

/-- `aesv8_rot_sub`. -/
def aesv8RotSub (w : BitVec 32) (i : Nat) : BitVec 32 := gcm.aesSubword (w.rotateRight 8) ^^^ aesv8Rcon i

/-- `aesv8_key128`. -/
def aesv8Key128 (k : BitVec 128) : Nat → BitVec 128
  | 0 => k
  | r + 1 => aesv8NextKey (aesv8Key128 k r) (aesv8RotSub ((aesv8Key128 k r).extractLsb' 96 32) r)

/-- `aesv8_key192`. -/
def aesv8Key192 (q : BitVec 128) (d : BitVec 64) : Nat → BitVec 128 × BitVec 64
  | 0 => (q, d)
  | j + 1 =>
    let x' := aesv8NextKey (aesv8Key192 q d j).1 (aesv8RotSub ((aesv8Key192 q d j).2.extractLsb' 32 32) j)
    let w0 := (aesv8Key192 q d j).2.extractLsb' 0 32 ^^^ x'.extractLsb' 96 32
    (x', ((aesv8Key192 q d j).2.extractLsb' 32 32 ^^^ w0) ++ w0)

/-- `aesv8_key256`. -/
def aesv8Key256 (a b : BitVec 128) : Nat → BitVec 128 × BitVec 128
  | 0 => (a, b)
  | s + 1 =>
    let x' := aesv8NextKey (aesv8Key256 a b s).1 (aesv8RotSub ((aesv8Key256 a b s).2.extractLsb' 96 32) s)
    (x', aesv8NextKey (aesv8Key256 a b s).2 (gcm.aesSubword (x'.extractLsb' 96 32)))

/-- `aesv8_key_schedule`: the `nk + 7` round keys of the key of `nk` words
that memory holds as the number `k`. -/
def aesv8KeySchedule (nk k : Nat) : List (BitVec 128) :=
  if nk = 4 then listOfSeq (aesv8Key128 (BitVec.ofNat 128 k)) 11
  else if nk = 6 then
    listOfSeq (fun i =>
      let p := aesv8Key192 (BitVec.ofNat 128 k) (BitVec.ofNat 64 (k / 2 ^ 128))
      if i % 3 = 0 then (p (2 * (i / 3))).1
      else if i % 3 = 1 then (p (2 * (i / 3) + 1)).1.extractLsb' 0 64 ++ (p (2 * (i / 3))).2
      else (p (2 * (i / 3) + 1)).2 ++ (p (2 * (i / 3) + 1)).1.extractLsb' 64 64) 13
  else
    listOfSeq (fun i =>
      let p := aesv8Key256 (BitVec.ofNat 128 k) (BitVec.ofNat 128 (k / 2 ^ 128))
      if i % 2 = 0 then (p (i / 2)).1 else (p (i / 2)).2) 15

/-- `aesv8_dec_key_schedule`: reverse the encryption keys, applying
`AESIMC` to the middle keys. -/
def aesv8DecKeySchedule (nk k : Nat) : List Quad32 :=
  listOfSeq (fun i =>
    let rk := (aesv8KeySchedule nk k)[nk + 6 - i]!
    if i = 0 ∨ i = nk + 6 then rk else aesimc rk) (nk + 7)

/-- `aes_ctr32_block`: the counter block `i` after `iv`, whose top 32 bits,
bytes 12 to 15 read big-endian, add `i` modulo `2^32`. `word_bytereverse` on
a word is `Rind.S2nGcmAe`'s `bswap`. -/
def aesCtr32Block (iv : BitVec 128) (i : Nat) : BitVec 128 :=
  gcm.bswap (gcm.bswap (iv.extractLsb' 96 32) + BitVec.ofNat 32 i) ++ iv.extractLsb' 0 96

/-! ## `aes_hw_cbc_encrypt.ml` -/

/-- `aes_cbc_encrypt`: block `i` of CBC encryption, the cipher of input block
`i` XORed with the previous output block, or `iv` for the first. -/
def aesCbcEncrypt (ks : List (BitVec 128)) (iv : BitVec 128) (inp : Nat → BitVec 128) : Nat → BitVec 128
  | 0 => aesv8Encrypt ks (inp 0 ^^^ iv)
  | i + 1 => aesv8Encrypt ks (inp (i + 1) ^^^ aesCbcEncrypt ks iv inp i)

/-- `aes_cbc_decrypt`: block `i` of CBC decryption, the inverse cipher of
input block `i` XORed with input block `i - 1`, or `iv` for the first. -/
def aesCbcDecrypt (ks : List (BitVec 128)) (iv : BitVec 128) (inp : Nat → BitVec 128) (i : Nat) : BitVec 128 :=
  aesv8Decrypt ks (inp i) ^^^ if i = 0 then iv else inp (i - 1)

/-! ## `aes_cipher_spec.ml` -/

/-- `aes_fips_rounds`: `n` FIPS 197 rounds, round `i` with key `i`. -/
def aesFipsRounds : Nat → BitVec 128 → List (BitVec 128) → BitVec 128
  | 0, s, _ => s
  | i + 1, s, ks => fips197Round (aesFipsRounds i s ks) ks[i + 1]!

/-- `aes_fips_cipher`: FIPS 197's cipher with `n` middle rounds. -/
def aesFipsCipher (n : Nat) (x : BitVec 128) (ks : List (BitVec 128)) : BitVec 128 :=
  fips197FinalRound (aesFipsRounds n (x ^^^ ks[0]!) ks) ks[n + 1]!

/-! ## `common/fips197_192.ml` -/

/-- `aes192_key_word`: word `i` of FIPS 197's AES-192 schedule, the first
the key's most significant. -/
def aes192KeyWord (key : BitVec 192) (i : Nat) : BitVec 32 :=
  if i < 6 then key.extractLsb' (32 * (5 - i)) 32
  else if i % 6 = 0 then aesKexpCore gcm.aesRcon[i / 6 - 1]! (aes192KeyWord key (i - 1)) (aes192KeyWord key (i - 6))
  else aes192KeyWord key (i - 6) ^^^ aes192KeyWord key (i - 1)
termination_by i
decreasing_by all_goals omega

/-- `aes192_key_expansion`: the 13 round keys. -/
def aes192KeyExpansion (key : BitVec 192) : List (BitVec 128) :=
  listOfSeq (fun r => wordJoin4 (aes192KeyWord key (4 * r), aes192KeyWord key (4 * r + 1),
    aes192KeyWord key (4 * r + 2), aes192KeyWord key (4 * r + 3))) 13

/-! ## `bsaes_schedule.ml` -/

/-- `bsaes_schedule`: round keys `0` to `n + 1`, each with its 32-bit words
reversed. -/
def bsaesSchedule (n : Nat) (ks : List (BitVec 128)) : List (BitVec 128) :=
  listOfSeq (fun j => wordReversefields 32 ks[j]!) (n + 2)

/-! ## `vpaes_set_encrypt_key.ml`, `vpaes_encrypt.ml`, and `bsaes_ctr32.ml` -/

/-- `vpaes_192_quad`: words `i` to `i + 3` of the AES-192 schedule, joined
with the first most significant. -/
def vpaes192Quad (key : BitVec 192) (i : Nat) : BitVec 128 :=
  wordJoin4 (aes192KeyWord key i, aes192KeyWord key (i + 1), aes192KeyWord key (i + 2), aes192KeyWord key (i + 3))

/-- `word_bytereverse` on a 64-bit word: its 8 bytes in reverse order. -/
def bytereverse64 (w : BitVec 64) : BitVec 64 :=
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 ++ w.extractLsb' 32 8 ++
    w.extractLsb' 40 8 ++ w.extractLsb' 48 8 ++ w.extractLsb' 56 8

/-- The form vpaes reads round key `j` of `n + 2` in: `vpaes_schedule`'s
`vpaes_tmap`, `vpaes_key j`, or `vpaes_key_last (n + 1)` of the key's bytes
reversed. Left opaque: a composition of vpaes's byte transforms that only
links the key setup's conclusion to the ciphers' and the bsaes conversion's
premises, so no proof unfolds it. The axioms that name it are trusted with it
read as that HOL Light transform, which satisfies them all together. -/
opaque vpaesKey : Nat → Nat → BitVec 128 → BitVec 128

/-- `vpaes_schedule n ks`: the `n + 2` round keys `ks`, each in the form vpaes
reads it. -/
def vpaesSchedule (n : Nat) (ks : List (BitVec 128)) : List (BitVec 128) :=
  listOfSeq (fun j => vpaesKey n j ks[j]!) (n + 2)

/-- `bsaes_ctr32_stream`: the keystream block `i`, FIPS 197's cipher of the
counter block, bytes reversed on the way in and out. -/
def bsaesCtr32Stream (n : Nat) (ks : List (BitVec 128)) (iv : BitVec 128) (i : Nat) : BitVec 128 :=
  reverseBytesQuad32 (aesFipsCipher n (reverseBytesQuad32 (aesCtr32Block iv i)) ks)

/-! ## `vpaes_set_decrypt_key.ml`, `vpaes_decrypt_key_to_bsaes.ml`, and `bsaes_cbc_encrypt.ml` -/

/-- HOL Light's `aes_fips_dec_keys`. The schedule has big-endian blocks,
while AESIMC takes its argument little-endian. -/
def aesFipsDecKeys (n : Nat) (ks : List Quad32) : List Quad32 :=
  listOfSeq (fun j =>
    let k := ks[n + 1 - j]!
    if j = 0 ∨ j = n + 1 then k else reverseBytesQuad32 (aesimc (reverseBytesQuad32 k))) (n + 2)

/-- The byte transform of decryption round key `j`, as opaque as `vpaesKey`.
In HOL Light this is `vpaes_dec_schedule`'s conditional over `vpaes_dmap`
and the column and row permutations of the byte-reversed key. -/
opaque vpaesDecKey : Nat → Nat → Quad32 → Quad32

/-- `vpaes_dec_schedule` stores equivalent inverse keys in vpaes form. -/
def vpaesDecSchedule (n : Nat) (ks : List Quad32) : List Quad32 :=
  listOfSeq (fun j => vpaesDecKey n j ks[j]!) (n + 2)

/-- `bsaes_cbc_prev` takes the IV or the preceding original ciphertext. -/
def bsaesCbcPrev (iv : Quad32) (inp : Nat → Quad32) (i : Nat) : Quad32 :=
  if i = 0 then iv else inp (i - 1)

end rind.armv7
