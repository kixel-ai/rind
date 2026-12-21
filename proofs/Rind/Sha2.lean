module
public import Rind.Exec.Sha2
public import Rind.ExecBytes
@[expose] public section
open Aeneas Aeneas.Std

/-!
# What rind's SHA-512 computes

FIPS 180-4's SHA-512, SHA-384, and SHA-512/256 of a message of bytes, as
cryptol-specs' `Primitive::Keyless::Hash::SHA` defines them at the revision
aws-lc-verification's proofs import (fba861b8, commit
`fba861b858fc62e6f77e7bc033d81eff6c0af9df`): the message padded, parsed into
128-byte blocks of sixteen big-endian words, each compressed into the chaining
value in turn from the initial value, which is then written out big-endian and
truncated. Its compression function, `processBlock_Common`, is FIPS 180-4
section 6.4.2's, transliterated as `fips512.compressBlock`:
aws-lc-verification's theorems, restated in `Rind.<Arch>.AwsLc`, and rind's
HOL Light proof, restated in `Rind.Aarch64.AwsLc` through `Rind.S2nSha512`, are
what tie it to rind's routines.
-/

namespace rind.spec

/-- The word that eight big-endian bytes encode. -/
def beWord (b : List U8) : U64 :=
  ⟨(BitVec.fromBEBytes (b.map (·.bv))).setWidth 64⟩

/-- The bytes `u64::to_be_bytes` writes. -/
def beBytes (w : U64) : List U8 :=
  w.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)

/-- A 128-byte block's sixteen big-endian words: Cryptol's
`split (join block) : [16][64]`. -/
def blockWords (block : List U8) : List U64 :=
  (List.range 16).map fun i => beWord ((block.drop (8 * i)).take 8)

/-- SHA-512's compression function, of the eight-word chaining value and a
block's sixteen words: cryptol-specs' `processBlock_Common`, defined in
`Primitive/Keyless/Hash/SHA.cry` at
https://github.com/GaloisInc/cryptol-specs/blob/fba861b858fc62e6f77e7bc033d81eff6c0af9df/Primitive/Keyless/Hash/SHA.cry#L65
with `SHA512.cry`'s constants and sigma functions, which is FIPS 180-4
section 6.4.2's, `fips512.compressBlock`. Irreducible, so that unification
never unfolds its 80 rounds. -/
@[irreducible]
def processBlock (h w : List U64) : List U64 :=
  (fips512.compressBlock (h.map (·.bv)) (w.map (·.bv))).map (@UScalar.mk UScalarTy.U64)

/-- The chaining value `h` takes after each 128-byte block of `bytes` in
turn: cryptol-specs' `processBlocks h bytes 0 (len / 128)` for at least one
block, which processes blocks from index 0 until `num * 128`, and the identity
for none. -/
def compress (h : List U64) (bytes : List U8) : List U64 :=
  if 128 ≤ bytes.length then
    compress (processBlock h (blockWords (bytes.take 128))) (bytes.drop 128)
  else h
termination_by bytes.length

/-- FIPS 180-4 5.1.2's padding of a message of bytes: a one bit, as the byte
0x80, then the fewest zeros that end it 128 bits short of a whole block, then
its length in bits as 128 big-endian bits. Cryptol's `pad`, for a message of
fewer than 2^125 bytes, whose length in bits fits. -/
def sha512Pad (m : List U8) : List U8 :=
  m ++ 0x80#u8 :: List.replicate ((239 - m.length % 128) % 128) 0#u8 ++
    (BitVec.ofNat 128 (8 * m.length)).toBEBytes.map (@UScalar.mk UScalarTy.U8)

def sha512Iv : List U64 := sha2.sha512Iv.map (@UScalar.mk UScalarTy.U64)

def sha384Iv : List U64 := sha2.sha384Iv.map (@UScalar.mk UScalarTy.U64)

def sha512_256Iv : List U64 := sha2.sha512_256Iv.map (@UScalar.mk UScalarTy.U64)

/-- The SHA-512 family's chaining value after a message, from initial value
`iv`, written out big-endian: Cryptol's `join (SHA_2_Common' ...)`. -/
def sha512Words (iv : List U64) (m : List U8) : List U8 :=
  (compress iv (sha512Pad m)).flatMap beBytes

/-- SHA-512, Cryptol's `SHA512::sha` on a message of bytes. -/
def sha512 (m : List U8) : List U8 := sha512Words sha512Iv m

/-- SHA-384, Cryptol's `SHA384::sha`: the first 48 bytes from its own
initial value. -/
def sha384 (m : List U8) : List U8 := (sha512Words sha384Iv m).take 48

/-- SHA-512/256, Cryptol's `SHA512_256::sha`: the first 32 bytes from its own
initial value. -/
def sha512_256 (m : List U8) : List U8 := (sha512Words sha512_256Iv m).take 32

/-! The equations above are the Aeneas word view used by the Rust proofs.
Projecting the words commutes with each block, including a short tail. -/

theorem blockWords_bv (b : List U8) :
    (blockWords b).map (·.bv) = sha2.blockWords (b.map (·.bv)) := by
  have word (l : List U8) : (beWord l).bv = sha2.beWord (l.map (·.bv)) := by
    rw [sha2.beWord, exec.packBE_eq]; rfl
  simp [blockWords, sha2.blockWords, List.map_map, Function.comp_def, word,
    List.map_take, List.map_drop]

theorem compress_bv (h : List U64) (b : List U8) :
    (compress h b).map (·.bv) = sha2.compress (h.map (·.bv)) (b.map (·.bv)) := by
  rw [compress, sha2.compress, List.length_map]
  split
  · rw [compress_bv, ← List.map_take, List.map_drop, processBlock, sha2.processBlock]
    simp [blockWords_bv, List.map_map, Function.comp_def]
  · rfl
termination_by b.length
decreasing_by simp; omega

theorem sha512Pad_bv (m : List U8) : (sha512Pad m).map (·.bv) = sha2.sha512Pad (m.map (·.bv)) := by
  simp [sha512Pad, sha2.sha512Pad, List.map_map, Function.comp_def]

theorem sha512Words_bv (iv : List U64) (m : List U8) :
    (sha512Words iv m).map (·.bv) = sha2.sha512Words (iv.map (·.bv)) (m.map (·.bv)) := by
  rw [sha512Words, sha2.sha512Words, ← sha512Pad_bv, ← compress_bv]
  simp [List.map_flatMap, List.flatMap_map, beBytes, sha2.beBytes, List.map_map, Function.comp_def]

@[simp] theorem sha512_bv (m : List U8) :
    (sha512 m).map (·.bv) = sha2.sha512 (m.map (·.bv)) := by
  rw [sha512, sha512Words_bv]; rfl

@[simp] theorem sha384_bv (m : List U8) :
    (sha384 m).map (·.bv) = sha2.sha384 (m.map (·.bv)) := by
  rw [sha384, List.map_take, sha512Words_bv]; rfl

@[simp] theorem sha512_256_bv (m : List U8) :
    (sha512_256 m).map (·.bv) = sha2.sha512_256 (m.map (·.bv)) := by
  rw [sha512_256, List.map_take, sha512Words_bv]; rfl

end rind.spec
