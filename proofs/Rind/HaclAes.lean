-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
@[expose] public section

/-!
# HACL*'s AES and CTR specs

What HACL*'s specs state AES-128, AES-256 and their counter mode compute,
transliterated from `specs` and `lib` at HACL*
f557259007db9933442dde10aa995c1b00bd3446, the revision `admin/import-hacl`
imports Vale's routines from:

- `Spec.GaloisField`: GF(2^8)'s `fadd`, `fmul`, `fexp` and `finv`;
- `Spec.AES`: the cipher and its key expansion (`aes_encrypt_block` and
  `aes_key_expansion`);
- `Spec.Agile.Cipher` and `Spec.Agile.CTR`: the AES counter block, its
  stream and `counter_mode`;
- `Lib.LoopCombinators`, `Lib.Sequence` and `Lib.ByteSequence`: the loops,
  sequence operations and big-endian conversions those use.

A `uint8` is a `BitVec 8`, and an `lseq` or `bytes` a `List (BitVec 8)`. F*'s
refinement types carry lengths and bounds (the key's length, the nonce's at
most 16 bytes, a stream below `2^32` bytes) that the theorems about these
definitions take as hypotheses. `Lib.IntTypes`' `eq_mask` is its specification,
all ones when equal and zero otherwise. Of `Spec.Agile.Cipher`'s three
algorithms only AES-128 and AES-256 are here, and of `Spec.AES` only
encryption: rind grounds no ChaCha20 or AES decryption in them.
`Rind.HaclAesEq` proves the cipher Vale's and `counter_mode` rind's
`aesCtr128`.
-/

namespace rind.hacl

/-! ## `Lib.LoopCombinators`, `Lib.Sequence` and `Lib.ByteSequence` -/

/-- `repeati n f acc`, which is `repeat_right 0 n`: `f (n - 1) (… (f 0 acc))`. -/
def repeati {α : Type} : Nat → (Nat → α → α) → α → α
  | 0, _, acc => acc
  | n + 1, f, acc => f n (repeati n f acc)

/-- `create len init`. -/
def create (len : Nat) (init : BitVec 8) : List (BitVec 8) := List.replicate len init

/-- `slice s start fin`: `Seq.slice`, the elements from `start` below `fin`. -/
def slice {α : Type} (s : List α) (start fin : Nat) : List α := (s.drop start).take (fin - start)

/-- `sub s start n`: `Seq.slice s start (start + n)`. -/
def sub {α : Type} (s : List α) (start n : Nat) : List α := slice s start (start + n)

/-- `update_sub s start n x`: `s` with its `n` elements from `start` replaced by `x`. -/
def updateSub {α : Type} (s : List α) (start n : Nat) (x : List α) : List α :=
  slice s 0 start ++ x ++ slice s (start + n) s.length

/-- `generate_blocks len max n a f acc0`: the blocks `f` makes for `0` to
`n - 1`, appended, and its last accumulator. `len` and `max` only type the
blocks. -/
def generateBlocks {α β : Type} (n : Nat) (f : Nat → α → α × List β) (acc0 : α) : α × List β :=
  repeati n (fun i acc => let (acc', block) := f i acc.1; (acc', acc.2 ++ block)) (acc0, [])

/-- `nat_from_bytes_be`, `nat_from_intseq_be_`: the last byte plus `2^8` times
the rest's value. -/
def natFromBytesBe (b : List (BitVec 8)) : Nat :=
  if h : b.length = 0 then 0 else
    (b[b.length - 1]'(by omega)).toNat + 2 ^ 8 * natFromBytesBe (b.take (b.length - 1))
termination_by b.length
decreasing_by simp; omega

/-- `nat_to_bytes_be len n`, `nat_to_intseq_be_`: the bytes of `n`'s first
`len - 1` digits, then its last. -/
def natToBytesBe : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | len + 1, n => natToBytesBe len (n / 2 ^ 8) ++ [BitVec.ofNat 8 (n % 2 ^ 8)]

/-- `max_size_t`. -/
def maxSizeT : Nat := 2 ^ 32 - 1

/-- `eq_mask a b`: all ones when `a` is `b`, else zero. -/
def eqMask (a b : BitVec 8) : BitVec 8 := if a = b then 0xff else 0

/-! ## `Spec.GaloisField`, at `gf U8 (u8 0x1b)` -/

/-- `irred`: `u8 0x1b`, `Spec.AES`'s field polynomial's low terms. -/
def irred : BitVec 8 := 0x1b

/-- `fadd`. -/
def fadd (a b : BitVec 8) : BitVec 8 := a ^^^ b

/-- `fmul`: seven shift-and-add steps, then the last bit. -/
def fmul (a b : BitVec 8) : BitVec 8 :=
  let (p, a, b) := repeati 7 (fun _ (pab : BitVec 8 × BitVec 8 × BitVec 8) =>
      let (p, a, b) := pab
      let b0 := eqMask (b &&& 1) 1
      let p := p ^^^ (b0 &&& a)
      let carryMask := eqMask (a >>> 7) 1
      let a := a <<< 1
      let a := a ^^^ (carryMask &&& irred)
      let b := b >>> 1
      (p, a, b)) (0, a, b)
  let b0 := eqMask (b &&& 1) 1
  p ^^^ (b0 &&& a)

/-- `fexp a x`, by squaring. F* requires `x ≥ 1`; at zero, outside that, this
is `a`. -/
def fexp (a : BitVec 8) (x : Nat) : BitVec 8 :=
  if h : x ≤ 1 then a else
  if x = 2 then fmul a a else
  let r := fexp a (x / 2)
  let r' := fmul r r
  if x % 2 = 0 then r' else fmul a r'
termination_by x
decreasing_by omega

/-- `finv a`: `a ^ (maxint U8 - 1)`. -/
def finv (a : BitVec 8) : BitVec 8 := fexp a 254

/-! ## `Spec.AES` -/

/-- `to_elem`. -/
def toElem (n : Nat) : BitVec 8 := BitVec.ofNat 8 n

/-- `zero`. -/
def zero : BitVec 8 := toElem 0

/-- `two`. -/
def two : BitVec 8 := toElem 2

/-- `three`. -/
def three : BitVec 8 := toElem 3

/-- `variant`. -/
inductive Variant where
  | AES128
  | AES256

/-- `num_rounds`. -/
def numRounds : Variant → Nat
  | .AES128 => 10
  | .AES256 => 14

/-- `key_size`. -/
def keySize : Variant → Nat
  | .AES128 => 16
  | .AES256 => 32

/-- `sub_byte`: the field inverse, then the affine transformation. F*, like
OCaml, groups `^.` to the right. -/
def subByte (input : BitVec 8) : BitVec 8 :=
  let s := finv input
  s ^^^ (s.rotateLeft 1 ^^^ (s.rotateLeft 2 ^^^ (s.rotateLeft 3 ^^^ (s.rotateLeft 4 ^^^ toElem 99))))

/-- `subBytes`. -/
def subBytes (state : List (BitVec 8)) : List (BitVec 8) := state.map subByte

/-- `shiftRow i shift`: row `i` rotated left by `shift`. -/
def shiftRow (i shift : Nat) (state : List (BitVec 8)) : List (BitVec 8) :=
  let tmp0 := state[i + 4 * (shift % 4)]!
  let tmp1 := state[i + 4 * ((shift + 1) % 4)]!
  let tmp2 := state[i + 4 * ((shift + 2) % 4)]!
  let tmp3 := state[i + 4 * ((shift + 3) % 4)]!
  let state := state.set i tmp0
  let state := state.set (i + 4) tmp1
  let state := state.set (i + 8) tmp2
  let state := state.set (i + 12) tmp3
  state

/-- `shiftRows`. -/
def shiftRows (state : List (BitVec 8)) : List (BitVec 8) :=
  let state := shiftRow 1 1 state
  let state := shiftRow 2 2 state
  let state := shiftRow 3 3 state
  state

/-- `mix4`. -/
def mix4 (s0 s1 s2 s3 : BitVec 8) : BitVec 8 :=
  fadd (fadd (fadd (fmul s0 two) (fmul s1 three)) s2) s3

/-- `mixColumn c`. -/
def mixColumn (c : Nat) (state : List (BitVec 8)) : List (BitVec 8) :=
  let i0 := 4 * c
  let s0 := state[i0]!
  let s1 := state[i0 + 1]!
  let s2 := state[i0 + 2]!
  let s3 := state[i0 + 3]!
  let state := state.set i0 (mix4 s0 s1 s2 s3)
  let state := state.set (i0 + 1) (mix4 s1 s2 s3 s0)
  let state := state.set (i0 + 2) (mix4 s2 s3 s0 s1)
  let state := state.set (i0 + 3) (mix4 s3 s0 s1 s2)
  state

/-- `mixColumns`. -/
def mixColumns (state : List (BitVec 8)) : List (BitVec 8) :=
  let state := mixColumn 0 state
  let state := mixColumn 1 state
  let state := mixColumn 2 state
  let state := mixColumn 3 state
  state

/-- `xor_block`: `map2 logxor`. -/
def xorBlock (b1 b2 : List (BitVec 8)) : List (BitVec 8) := List.zipWith (· ^^^ ·) b1 b2

/-- `addRoundKey`. -/
def addRoundKey (key state : List (BitVec 8)) : List (BitVec 8) := xorBlock state key

/-- `aes_enc`. -/
def aesEnc (key state : List (BitVec 8)) : List (BitVec 8) :=
  let state := subBytes state
  let state := shiftRows state
  let state := mixColumns state
  let state := addRoundKey key state
  state

/-- `aes_enc_last`. -/
def aesEncLast (key state : List (BitVec 8)) : List (BitVec 8) :=
  let state := subBytes state
  let state := shiftRows state
  let state := addRoundKey key state
  state

/-- `rcon_spec`: `0x8d`, then `1`, then each `two` times the one before. -/
def rconSpec : Nat → BitVec 8
  | 0 => toElem 0x8d
  | 1 => toElem 1
  | i + 2 => fmul two (rconSpec (i + 1))

/-- `aes_keygen_assist`, as written: it sets byte 6 twice and byte 5 never,
which the callers below overwrite. -/
def aesKeygenAssist (rcon : BitVec 8) (s : List (BitVec 8)) : List (BitVec 8) :=
  let st := create 16 (toElem 0)
  let st := st.set 0 (subByte s[4]!)
  let st := st.set 1 (subByte s[5]!)
  let st := st.set 2 (subByte s[6]!)
  let st := st.set 3 (subByte s[7]!)

  let st := st.set 4 (rcon ^^^ subByte s[5]!)
  let st := st.set 6 (subByte s[6]!)
  let st := st.set 6 (subByte s[7]!)
  let st := st.set 7 (subByte s[4]!)

  let st := st.set 8 (subByte s[12]!)
  let st := st.set 9 (subByte s[13]!)
  let st := st.set 10 (subByte s[14]!)
  let st := st.set 11 (subByte s[15]!)

  let st := st.set 12 (rcon ^^^ subByte s[13]!)
  let st := st.set 13 (subByte s[14]!)
  let st := st.set 14 (subByte s[15]!)
  let st := st.set 15 (subByte s[12]!)
  st

/-- `keygen_assist0`. -/
def keygenAssist0 (rcon : BitVec 8) (s : List (BitVec 8)) : List (BitVec 8) :=
  let st := aesKeygenAssist rcon s
  let st := updateSub st 8 4 (sub st 12 4)
  let st := updateSub st 0 8 (sub st 8 8)
  st

/-- `keygen_assist1`. -/
def keygenAssist1 (s : List (BitVec 8)) : List (BitVec 8) :=
  let st := aesKeygenAssist zero s
  let st := updateSub st 12 4 (sub st 8 4)
  let st := updateSub st 0 8 (sub st 8 8)
  st

/-- `key_expansion_step`. -/
def keyExpansionStep (p assist : List (BitVec 8)) : List (BitVec 8) :=
  let p0 := create 16 (toElem 0)
  let k := p
  let k := xorBlock k (updateSub p0 4 12 (sub k 0 12))
  let k := xorBlock k (updateSub p0 4 12 (sub k 0 12))
  let k := xorBlock k (updateSub p0 4 12 (sub k 0 12))
  xorBlock k assist

/-- `aes128_key_expansion`. -/
def aes128KeyExpansion (key : List (BitVec 8)) : List (BitVec 8) :=
  let keyEx := create (11 * 16) (toElem 0)
  let keyEx := updateSub keyEx 0 16 key
  let keyEx :=
    repeati 10
      (fun i kex =>
        let p := sub kex (i * 16) 16
        let a := keygenAssist0 (rconSpec (i + 1)) p
        let n := keyExpansionStep p a
        updateSub kex ((i + 1) * 16) 16 n)
      keyEx
  keyEx

/-- `aes256_key_expansion`. -/
def aes256KeyExpansion (key : List (BitVec 8)) : List (BitVec 8) :=
  let keyEx := create (15 * 16) (toElem 0)
  let keyEx := updateSub keyEx 0 32 key
  let keyEx :=
    repeati 6
      (fun i keyEx =>
        let p0 := sub keyEx (2 * i * 16) 16
        let p1 := sub keyEx ((2 * i + 1) * 16) 16
        let a0 := keygenAssist0 (rconSpec (i + 1)) p1
        let n0 := keyExpansionStep p0 a0
        let a1 := keygenAssist1 n0
        let n1 := keyExpansionStep p1 a1
        let keyEx := updateSub keyEx ((2 * i + 2) * 16) 16 n0
        updateSub keyEx ((2 * i + 3) * 16) 16 n1)
      keyEx
  let p0 := sub keyEx (12 * 16) 16
  let p1 := sub keyEx (13 * 16) 16
  let a14 := keygenAssist0 (rconSpec 7) p1
  let n14 := keyExpansionStep p0 a14
  updateSub keyEx (14 * 16) 16 n14

/-- `aes_key_expansion`. -/
def aesKeyExpansion : Variant → List (BitVec 8) → List (BitVec 8)
  | .AES128, key => aes128KeyExpansion key
  | .AES256, key => aes256KeyExpansion key

/-- `aes_enc_rounds`. -/
def aesEncRounds (v : Variant) (key state : List (BitVec 8)) : List (BitVec 8) :=
  repeati (numRounds v - 1) (fun i => aesEnc (sub key (16 * i) 16)) state

/-- `aes_encrypt_block`. -/
def aesEncryptBlock (v : Variant) (key input : List (BitVec 8)) : List (BitVec 8) :=
  let state := input
  let k0 := slice key 0 16
  let k := sub key 16 ((numRounds v - 1) * 16)
  let kn := sub key (numRounds v * 16) 16
  let state := addRoundKey k0 state
  let state := aesEncRounds v k state
  let state := aesEncLast kn state
  state

/-! ## `Spec.Agile.Cipher` and `Spec.Agile.CTR`, for AES -/

/-- `cipher_alg`'s AES algorithms. -/
inductive CipherAlg where
  | AES128
  | AES256

/-- `aes_alg_of_alg`. -/
def aesAlgOfAlg : CipherAlg → Variant
  | .AES128 => .AES128
  | .AES256 => .AES256

/-- `key_length`. -/
def keyLength (a : CipherAlg) : Nat := keySize (aesAlgOfAlg a)

/-- `block_length`. -/
def blockLength (_ : CipherAlg) : Nat := 16

/-- `aes_ctr_block_add_counter`: the block plus `incr`, modulo `2^128`, big-endian. -/
def aesCtrBlockAddCounter (block : List (BitVec 8)) (incr : Nat) : List (BitVec 8) :=
  let n := natFromBytesBe block
  let n' := (n + incr) % 2 ^ 128
  natToBytesBe 16 n'

/-- `expand`. -/
def expand (a : CipherAlg) (k : List (BitVec 8)) : List (BitVec 8) :=
  aesKeyExpansion (aesAlgOfAlg a) k

/-- `ctr_block`: the cipher of the nonce, zero-padded to a block, plus `c`. -/
def ctrBlock (a : CipherAlg) (k iv : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  let k := expand a k
  let block := create 16 (toElem 0)
  let block := repeati iv.length (fun i b => b.set i iv[i]!) block
  let block := aesCtrBlockAddCounter block c
  aesEncryptBlock (aesAlgOfAlg a) k block

/-- `ctr_stream`: the first `len` bytes of the counter blocks from zero. -/
def ctrStream (a : CipherAlg) (k iv : List (BitVec 8)) (len : Nat) : List (BitVec 8) :=
  let nBlocks :=
    if len % blockLength a = 0 then len / blockLength a else len / blockLength a + 1
  let ((), blocks) := generateBlocks nBlocks (fun i _ => ((), ctrBlock a k iv i)) ()
  slice blocks 0 len

/-- `Spec.Agile.CTR.counter_mode`: `plain` XORed with the stream. -/
def counterMode (a : CipherAlg) (k n plain : List (BitVec 8)) : List (BitVec 8) :=
  let stream := ctrStream a k n plain.length
  List.zipWith (· ^^^ ·) plain stream

-- SP 800-38A's F.5.1 CTR-AES128.Encrypt and F.5.5 CTR-AES256.Encrypt, their
-- first two blocks, and FIPS 197's C.1 and C.3.
private def hex (s : String) : List (BitVec 8) :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List (BitVec 8)
    | a :: b :: rest => BitVec.ofNat 8 (16 * d a + d b) :: go rest
    | _ => []
  go s.toList

#guard counterMode .AES128 (hex "2b7e151628aed2a6abf7158809cf4f3c") (hex "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")
  (hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51") ==
  hex "874d6191b620e3261bef6864990db6ce9806f66b7970fdff8617187bb9fffdff"
#guard counterMode .AES256 (hex "603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4")
  (hex "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")
  (hex "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e51") ==
  hex "601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59aca84e990cacaf5c5"
#guard aesEncryptBlock .AES128 (aesKeyExpansion .AES128 (hex "000102030405060708090a0b0c0d0e0f"))
  (hex "00112233445566778899aabbccddeeff") == hex "69c4e0d86a7b0430d8cdb78070b4c55a"
#guard aesEncryptBlock .AES256
  (aesKeyExpansion .AES256 (hex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"))
  (hex "00112233445566778899aabbccddeeff") == hex "8ea2b7ca516745bfeafc49904b496089"

end rind.hacl
