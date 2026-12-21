-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
@[expose] public section

/-!
# HACL*'s BLAKE2b spec

HACL*'s `specs/Spec.Blake2.fst` and `specs/Spec.Blake2.Definitions.fst` at
f557259007db9933442dde10aa995c1b00bd3446, instantiated at `a = Blake2B`, with
the `Lib.*` helpers they call. It imports nothing of rind's, so
`Rind.Argon2.HaclBlakeSpec` proves rind's BLAKE2b equal to it rather than
restating it.

HACL*'s types carry its preconditions as refinements. Here, a fixed-length
`lseq` of words is a `Vector`, and a byte sequence, of fixed length or not, is
a `List (BitVec 8)`: the refinements bound the inputs, and the functions on the
inputs they admit are HACL*'s. `uint64` and `uint128` are `BitVec 64` and
`BitVec 128`, whose `+`, `^^^`, `<<<`, `>>>`, `rotateRight` and `setWidth` are
`Lib.IntTypes`'s wrapping `+.`, `^.`, `<<.`, `>>.`, `rotate_right` and
truncating `to_u64` or widening `to_u128`; `secret` is the identity.
-/

namespace rind.hacl.blake2

/-! ## `Lib.*` -/

/-- `Lib.LoopCombinators.repeati n f acc`, which is `repeat_right 0 n`:
`f (n - 1) (... (f 0 acc))`. -/
def repeati {α : Type} : Nat → (Nat → α → α) → α → α
  | 0, _, acc => acc
  | n + 1, f, acc => f n (repeati n f acc)

/-- `Lib.Sequence.sub s start n`, `Seq.slice s start (start + n)`. -/
def sub {α : Type} (s : List α) (start n : Nat) : List α := (s.drop start).take n

/-- `Lib.Sequence.update_sub s start n x`: `Seq.slice s 0 start`, then `x`,
then `Seq.slice s (start + n) (length s)`. -/
def updateSub {α : Type} (s : List α) (start n : Nat) (x : List α) : List α :=
  s.take start ++ x ++ s.drop (start + n)

/-- `Lib.ByteSequence.nat_from_intseq_le` of bytes. -/
def natFromBytesLe : List (BitVec 8) → Nat
  | [] => 0
  | b :: tt => b.toNat + 2 ^ 8 * natFromBytesLe tt

/-- `Lib.ByteSequence.nat_to_intseq_le len n` into bytes. -/
def natToBytesLe : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | len + 1, n => BitVec.ofNat 8 (n % 2 ^ 8) :: natToBytesLe len (n / 2 ^ 8)

/-- `Lib.ByteSequence.uints_from_bytes_le` into `len` 64-bit words:
`createi len (fun i -> uint_from_bytes_le (sub b (i * 8) 8))`. -/
def uintsFromBytesLe (len : Nat) (b : List (BitVec 8)) : Vector (BitVec 64) len :=
  Vector.ofFn fun i => BitVec.ofNat 64 (natFromBytesLe (sub b (i.val * 8) 8))

/-- `Lib.ByteSequence.uints_to_bytes_le` of 64-bit words: `generate_blocks`
appends each word's `uint_to_bytes_le`, `nat_to_bytes_le 8 (v w)`, in turn. -/
def uintsToBytesLe {len : Nat} (ul : Vector (BitVec 64) len) : List (BitVec 8) :=
  ul.toList.flatMap fun w => natToBytesLe 8 w.toNat

/-- `Lib.UpdateMulti.split_at_last_lazy_nb_rem l d`, through
`split_at_last_nb_rem l d = (d / l, d % l)`: a whole final block stays
unprocessed. -/
def splitAtLastLazyNbRem (l d : Nat) : Nat × Nat :=
  let n := d / l
  let rem := d % l
  if n > 0 && rem = 0 then
    let n' := n - 1
    (n', d - n' * l)
  else (n, rem)

/-! ## `Spec.Blake2.Definitions` -/

abbrev Word := BitVec 64
abbrev Limb := BitVec 128
abbrev Row := Vector Word 4
abbrev State := Vector Row 4

def rounds : Nat := 12
def sizeBlock : Nat := 128

/-- `blake2_params Blake2B`. -/
structure Params where
  digestLength : BitVec 8
  keyLength : BitVec 8
  fanout : BitVec 8
  depth : BitVec 8
  leafLength : BitVec 32
  nodeOffset : BitVec 64
  nodeDepth : BitVec 8
  innerLength : BitVec 8
  salt : List (BitVec 8)
  personal : List (BitVec 8)

def blake2DefaultParams : Params where
  digestLength := 64
  keyLength := 0
  fanout := 1
  depth := 1
  leafLength := 0
  nodeOffset := 0
  nodeDepth := 0
  innerLength := 0
  salt := List.replicate 16 0
  personal := List.replicate 16 0

/-- `nat_to_limb Blake2B x`. -/
def natToLimb (x : Nat) : Limb :=
  let h := BitVec.ofNat 64 (x / 2 ^ 64)
  let l := BitVec.ofNat 64 (x % 2 ^ 64)
  (h.setWidth 128 <<< 64) + l.setWidth 128

/-- `limb_to_word Blake2B x`, `to_u64 x`. -/
def limbToWord (x : Limb) : Word := x.setWidth 64

def createRow (x0 x1 x2 x3 : Word) : Row := #v[x0, x1, x2, x3]

/-- `( ^| )`. -/
def xorRow (r1 r2 : Row) : Row := Vector.zipWith (· ^^^ ·) r1 r2

/-- `( +| )`. -/
def addRow (r1 r2 : Row) : Row := Vector.zipWith (· + ·) r1 r2

/-- `( >>>| )`. -/
def rotateRow (r1 : Row) (r : Nat) : Row := r1.map (·.rotateRight r)

def rotr (r1 : Row) (r : Nat) : Row := Vector.ofFn fun i => r1[(i.val + r) % 4]

/-! ## `Spec.Blake2` -/

def serializeBlake2bParams (p : Params) : Vector Word 8 :=
  let s0 := p.digestLength.setWidth 64 ^^^
    (p.keyLength.setWidth 64 <<< 8) ^^^
    (p.fanout.setWidth 64 <<< 16) ^^^
    (p.depth.setWidth 64 <<< 24) ^^^
    (p.leafLength.setWidth 64 <<< 32)
  let s1 := p.nodeOffset
  let s2 := p.nodeDepth.setWidth 64 ^^^ (p.innerLength.setWidth 64 <<< 8)
  let s3 : Word := 0
  let salt_u64 : Vector Word 2 := uintsFromBytesLe 2 p.salt
  let s4 := salt_u64[0]
  let s5 := salt_u64[1]
  let personal_u64 : Vector Word 2 := uintsFromBytesLe 2 p.personal
  let s6 := personal_u64[0]
  let s7 := personal_u64[1]
  #v[s0, s1, s2, s3, s4, s5, s6, s7]

/-- `rTable Blake2B`, `rTable_list_B`. -/
def rTable : Vector Nat 4 := #v[32, 24, 16, 63]

/-- `ivTable Blake2B`, `list_iv_B`. -/
def ivTable : Vector Word 8 := #v[
  0x6A09E667F3BCC908, 0xBB67AE8584CAA73B,
  0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
  0x510E527FADE682D1, 0x9B05688C2B3E6C1F,
  0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179]

/-- `sigmaTable`, `list_sigma`. -/
def sigmaTable : Vector (Fin 16) 160 := #v[
   0,  1,  2,  3,  4,  5,  6,  7,
   8,  9, 10, 11, 12, 13, 14, 15,
  14, 10,  4,  8,  9, 15, 13,  6,
   1, 12,  0,  2, 11,  7,  5,  3,
  11,  8, 12,  0,  5,  2, 15, 13,
  10, 14,  3,  6,  7,  1,  9,  4,
   7,  9,  3,  1, 13, 12, 11, 14,
   2,  6,  5, 10,  4,  0, 15,  8,
   9,  0,  5,  7,  2,  4, 10, 15,
  14,  1, 11, 12,  6,  8,  3, 13,
   2, 12,  6, 10,  0, 11,  8,  3,
   4, 13,  7,  5, 15, 14,  1,  9,
  12,  5,  1, 15, 14, 13,  4, 10,
   0,  7,  6,  3,  9,  2,  8, 11,
  13, 11,  7, 14, 12,  1,  3,  9,
   5,  0, 15,  4,  8,  6,  2, 10,
   6, 15, 14,  9, 11,  3,  0,  8,
  12,  2, 13,  7,  1,  4, 10,  5,
  10,  2,  8,  4,  7,  6,  1,  5,
  15, 11,  9, 14,  3, 12, 13,  0]

def g1 (wv : State) (i j : Fin 4) (r : Nat) : State :=
  wv.set i (rotateRow (xorRow wv[i] wv[j]) r)

def g2 (wv : State) (i j : Fin 4) (x : Row) : State :=
  wv.set i (addRow (addRow wv[i] wv[j]) x)

def g2z (wv : State) (i j : Fin 4) : State :=
  wv.set i (addRow wv[i] wv[j])

def blake2Mixing (wv : State) (x y : Row) : State :=
  let a : Fin 4 := 0
  let b : Fin 4 := 1
  let c : Fin 4 := 2
  let d : Fin 4 := 3
  let rt := rTable
  let wv := g2 wv a b x
  let wv := g1 wv d a rt[0]
  let wv := g2z wv c d
  let wv := g1 wv b c rt[1]
  let wv := g2 wv a b y
  let wv := g1 wv d a rt[2]
  let wv := g2z wv c d
  let wv := g1 wv b c rt[3]
  wv

def diag (wv : State) : State :=
  let wv := wv.set 1 (rotr wv[1] 1)
  let wv := wv.set 2 (rotr wv[2] 2)
  let wv := wv.set 3 (rotr wv[3] 3)
  wv

def undiag (wv : State) : State :=
  let wv := wv.set 1 (rotr wv[1] 3)
  let wv := wv.set 2 (rotr wv[2] 2)
  let wv := wv.set 3 (rotr wv[3] 1)
  wv

def gatherRow (m : Vector Word 16) (i0 i1 i2 i3 : Fin 16) : Row :=
  createRow m[i0] m[i1] m[i2] m[i3]

/-- `gather_state`, whose `start` HACL* bounds by 144. -/
def gatherState (m : Vector Word 16) (start : Nat) : State :=
  let s (k : Nat) := sigmaTable[start + k]!
  let x := gatherRow m (s 0) (s 2) (s 4) (s 6)
  let y := gatherRow m (s 1) (s 3) (s 5) (s 7)
  let z := gatherRow m (s 8) (s 10) (s 12) (s 14)
  let w := gatherRow m (s 9) (s 11) (s 13) (s 15)
  #v[x, y, z, w]

def blake2Round (m : Vector Word 16) (i : Nat) (wv : State) : State :=
  let start := (i % 10) * 16
  let m_s := gatherState m start
  let wv := blake2Mixing wv m_s[0] m_s[1]
  let wv := diag wv
  let wv := blake2Mixing wv m_s[2] m_s[3]
  undiag wv

def blake2Compress0 (m : List (BitVec 8)) : Vector Word 16 := uintsFromBytesLe 16 m

def blake2Compress1 (s_iv : State) (offset : Limb) (flag lastNodeFlag : Bool) : State :=
  let wv := s_iv
  let low_offset := limbToWord offset
  let high_offset := limbToWord (offset >>> 64)
  let m_12 := low_offset
  let m_13 := high_offset
  let m_14 : Word := if flag then BitVec.allOnes 64 else 0
  let m_15 : Word := if lastNodeFlag then BitVec.allOnes 64 else 0
  let mask := createRow m_12 m_13 m_14 m_15
  let wv := wv.set 3 (xorRow wv[3] mask)
  wv

def blake2Compress2 (wv : State) (m : Vector Word 16) : State :=
  repeati rounds (blake2Round m) wv

def blake2Compress3 (wv s : State) : State :=
  let s := s.set 0 (xorRow (xorRow s[0] wv[0]) wv[2])
  let s := s.set 1 (xorRow (xorRow s[1] wv[1]) wv[3])
  s

def blake2Compress (s_iv : State) (m : List (BitVec 8)) (offset : Limb)
    (flag lastNodeFlag : Bool) : State :=
  let m_w := blake2Compress0 m
  let wv := blake2Compress1 s_iv offset flag lastNodeFlag
  let wv := blake2Compress2 wv m_w
  let s_iv := blake2Compress3 wv s_iv
  s_iv

def blake2UpdateBlock (flag lastNodeFlag : Bool) (totlen : Nat) (d : List (BitVec 8))
    (s : State) : State :=
  let offset := natToLimb totlen
  blake2Compress s d offset flag lastNodeFlag

def getBlocki (m : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  sub m (i * sizeBlock) sizeBlock

def blake2Update1 (prev : Nat) (m : List (BitVec 8)) (i : Nat) (s : State) : State :=
  let totlen := prev + (i + 1) * sizeBlock
  let d := getBlocki m i
  blake2UpdateBlock false false totlen d s

def getLastPaddedBlock (m : List (BitVec 8)) (rem : Nat) : List (BitVec 8) :=
  let last := sub m (m.length - rem) rem
  let last_block := List.replicate sizeBlock (0 : BitVec 8)
  let last_block := updateSub last_block 0 rem last
  last_block

def blake2UpdateLast (lastNodeFlag : Bool) (prev rem : Nat) (m : List (BitVec 8))
    (s : State) : State :=
  let inlen := m.length
  let totlen := prev + inlen
  let last_block := getLastPaddedBlock m rem
  blake2UpdateBlock true lastNodeFlag totlen last_block s

def split (len : Nat) : Nat × Nat := splitAtLastLazyNbRem sizeBlock len

def blake2UpdateBlocks (lastNodeFlag : Bool) (prev : Nat) (m : List (BitVec 8))
    (s : State) : State :=
  let (nb, rem) := split m.length
  let s := repeati nb (blake2Update1 prev m) s
  blake2UpdateLast lastNodeFlag prev rem m s

def blake2InitHash (p : Params) : State :=
  let iv0 := ivTable[0]
  let iv1 := ivTable[1]
  let iv2 := ivTable[2]
  let iv3 := ivTable[3]
  let iv4 := ivTable[4]
  let iv5 := ivTable[5]
  let iv6 := ivTable[6]
  let iv7 := ivTable[7]
  let r0 := createRow iv0 iv1 iv2 iv3
  let r1 := createRow iv4 iv5 iv6 iv7
  let s := serializeBlake2bParams p
  let iv0' := iv0 ^^^ s[0]
  let iv1' := iv1 ^^^ s[1]
  let iv2' := iv2 ^^^ s[2]
  let iv3' := iv3 ^^^ s[3]
  let iv4' := iv4 ^^^ s[4]
  let iv5' := iv5 ^^^ s[5]
  let iv6' := iv6 ^^^ s[6]
  let iv7' := iv7 ^^^ s[7]
  let r0' := createRow iv0' iv1' iv2' iv3'
  let r1' := createRow iv4' iv5' iv6' iv7'
  let s_iv := #v[r0', r1', r0, r1]
  s_iv

def blake2KeyBlock (kk : Nat) (k : List (BitVec 8)) : List (BitVec 8) :=
  let key_block := List.replicate sizeBlock (0 : BitVec 8)
  let key_block := updateSub key_block 0 kk k
  key_block

/-- `blake2_update_key`, which HACL* calls only for a key of 1 to 64 bytes. -/
def blake2UpdateKey (lastNodeFlag : Bool) (kk : Nat) (k : List (BitVec 8)) (ll : Nat)
    (s : State) : State :=
  let key_block := blake2KeyBlock kk k
  if ll = 0 then
    blake2UpdateBlock true lastNodeFlag sizeBlock key_block s
  else
    blake2UpdateBlock false false sizeBlock key_block s

def blake2Update (lastNode : Bool) (kk : Nat) (k d : List (BitVec 8)) (s : State) : State :=
  let ll := d.length
  if kk > 0 then
    let s := blake2UpdateKey lastNode kk k ll s
    if ll = 0 then s
    else blake2UpdateBlocks lastNode sizeBlock d s
  else blake2UpdateBlocks lastNode 0 d s

def blake2Finish (s : State) (nn : Nat) : List (BitVec 8) :=
  let full := uintsToBytesLe s[0] ++ uintsToBytesLe s[1]
  sub full 0 nn

def blake2 (lastNode : Bool) (d : List (BitVec 8)) (p : Params) (k : List (BitVec 8)) :
    List (BitVec 8) :=
  let kk := p.keyLength.toNat
  let nn := p.digestLength.toNat
  let s := blake2InitHash p
  let s := blake2Update lastNode kk k d s
  blake2Finish s nn

/-- `blake2b d kk k nn`, BLAKE2b of `d` under a key `k` of `kk` bytes, with a
digest of `nn` bytes, for `kk ≤ 64` and `1 ≤ nn ≤ 64`. -/
def blake2b (d : List (BitVec 8)) (kk : Nat) (k : List (BitVec 8)) (nn : Nat) :
    List (BitVec 8) :=
  blake2 false d
    { blake2DefaultParams with keyLength := BitVec.ofNat 8 kk, digestLength := BitVec.ofNat 8 nn } k

end rind.hacl.blake2
