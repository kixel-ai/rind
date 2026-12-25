-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.HolSha1
@[expose] public section

/-!
# HACL*'s 32-bit Merkle–Damgård hashes

https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Hash.MD.fst
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Hash.Definitions.fst
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Agile.Hash.fst
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.SHA1.fst
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.SHA2.fst
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.SHA2.Constants.fst
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.MD5.fst

Sequences are lists, uint32 is BitVec 32, and repeat_range/repeati fold in
increasing index order. We erase refinements. HACL* covers lengths below
2^61 bytes. Beyond that the Lean definitions extend the bit count modulo 2^64.
-/

namespace rind.spec.hacl

/-- Hash.MD.pad returns only the suffix. Hash.Definitions.pad0_length
uses integer subtraction followed by Euclidean remainder. -/
def pad (encode : BitVec 64 → List Byte) (n : Nat) : List Byte :=
  [0x80] ++ List.replicate ((64 - ((n : Int) + 8 + 1)) % 64).toNat 0 ++
    encode (BitVec.ofNat 64 (n * 8))

/-- Agile.Hash.update_multi slices each successive 64-byte block.
finish_md serializes the whole state for these three untruncated hashes. -/
def digest (encode : BitVec 32 → List Byte) (update : List (BitVec 32) → List Byte → List (BitVec 32))
    (iv : List (BitVec 32)) (bytes : List Byte) : List Byte :=
  let chunks := (List.range (bytes.length / 64)).map fun i => (bytes.drop (64 * i)).take 64
  (chunks.foldl update iv).flatMap encode

/-- Hash.Definitions.words_of_bytes for four-byte words. -/
def parse (decode : Byte → Byte → Byte → Byte → BitVec 32) (b : List Byte) :=
  (List.range (b.length / 4)).map fun i => decode b[4*i]! b[4*i+1]! b[4*i+2]! b[4*i+3]!

def big := parse fun a b c d => BitVec.fromBEBytes [a,b,c,d]
def little := parse fun a b c d => BitVec.fromLEBytes [a,b,c,d]

/-- SHA1.f has a single parity case for both intervals. -/
def f (t : Nat) (x y z : BitVec 32) :=
  if t < 20 then (x &&& y) ^^^ (~~~x &&& z)
  else if 39 < t ∧ t < 60 then (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
  else x ^^^ y ^^^ z

def k (t : Nat) : BitVec 32 :=
  if t < 20 then 0x5a827999 else if t < 40 then 0x6ed9eba1
  else if t < 60 then 0x8f1bbcdc else 0xca62c1d6

/-- SHA1.compute_w copies the first 16 words, then snocs at n = t + 16.
step3_body'_aux consumes the resulting sequence, step4_aux adds each word. -/
def update1 (h : List (BitVec 32)) (b : List Byte) :=
  let w := (List.range 64).foldl (fun a t =>
    a ++ [(a[t+13]! ^^^ a[t+8]! ^^^ a[t+2]! ^^^ a[t]!).rotateLeft 1]) (big b)
  let step := fun (s : List (BitVec 32)) t =>
    [s[0]!.rotateLeft 5 + f t s[1]! s[2]! s[3]! + s[4]! + k t + w[t]!,
     s[0]!, s[1]!.rotateLeft 30, s[2]!, s[3]!]
  List.zipWith (· + ·) ((List.range 80).foldl step h) h

def sha1Hash (m : List Byte) :=
  digest BitVec.toBEBytes update1 [0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]
    (m ++ pad BitVec.toBEBytes m.length)

/-- SHA2.update_pre specialized to SHA2_256, except that Cryptol's
`processBlock_Common` (`Rind.Exec.Fips256`, a trusted transliteration)
replaces HACL*'s shuffle and feed-forward. Only padding, blocking and output
come from HACL* here. -/
def sha256Hash (m : List Byte) :=
  digest BitVec.toBEBytes (fun h b => fips256.compressBlock h (big b))
    [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
    (m ++ pad BitVec.toBEBytes m.length)

def md5F (x y z : BitVec 32) : BitVec 32 := (x &&& y) ||| (~~~x &&& z)
def md5G (x y z : BitVec 32) : BitVec 32 := (x &&& z) ||| (y &&& ~~~z)
def md5H (x y z : BitVec 32) : BitVec 32 := x ^^^ y ^^^ z
def md5I (x y z : BitVec 32) : BitVec 32 := y ^^^ (x ||| ~~~z)

def table : List (BitVec 32) :=
  [0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
   0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
   0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
   0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
   0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
   0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x4881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
   0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
   0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

def ia := 0
def ib := 1
def ic := 2
def id := 3

/-- Spec.MD5.round_op_gen_aux writes only slot a. Operation numbers start at 1. -/
def roundOp (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32)
    (abcd x : List (BitVec 32)) (a b c d k s i : Nat) :=
  let va := abcd[a]!
  let vb := abcd[b]!
  let vc := abcd[c]!
  let vd := abcd[d]!
  abcd.set a (vb + (va + f vb vc vd + x[k]! + table[i - 1]!).rotateLeft s)

def round1Op := roundOp md5F

def round1 (abcd x : List (BitVec 32)) :=
  let abcd := round1Op abcd x ia ib ic id 0 7 1
  let abcd := round1Op abcd x id ia ib ic 1 12 2
  let abcd := round1Op abcd x ic id ia ib 2 17 3
  let abcd := round1Op abcd x ib ic id ia 3 22 4
  let abcd := round1Op abcd x ia ib ic id 4 7 5
  let abcd := round1Op abcd x id ia ib ic 5 12 6
  let abcd := round1Op abcd x ic id ia ib 6 17 7
  let abcd := round1Op abcd x ib ic id ia 7 22 8
  let abcd := round1Op abcd x ia ib ic id 8 7 9
  let abcd := round1Op abcd x id ia ib ic 9 12 10
  let abcd := round1Op abcd x ic id ia ib 10 17 11
  let abcd := round1Op abcd x ib ic id ia 11 22 12
  let abcd := round1Op abcd x ia ib ic id 12 7 13
  let abcd := round1Op abcd x id ia ib ic 13 12 14
  let abcd := round1Op abcd x ic id ia ib 14 17 15
  let abcd := round1Op abcd x ib ic id ia 15 22 16
  abcd

def round2Op := roundOp md5G

def round2 (abcd x : List (BitVec 32)) :=
  let abcd := round2Op abcd x ia ib ic id 1 5 17
  let abcd := round2Op abcd x id ia ib ic 6 9 18
  let abcd := round2Op abcd x ic id ia ib 11 14 19
  let abcd := round2Op abcd x ib ic id ia 0 20 20
  let abcd := round2Op abcd x ia ib ic id 5 5 21
  let abcd := round2Op abcd x id ia ib ic 10 9 22
  let abcd := round2Op abcd x ic id ia ib 15 14 23
  let abcd := round2Op abcd x ib ic id ia 4 20 24
  let abcd := round2Op abcd x ia ib ic id 9 5 25
  let abcd := round2Op abcd x id ia ib ic 14 9 26
  let abcd := round2Op abcd x ic id ia ib 3 14 27
  let abcd := round2Op abcd x ib ic id ia 8 20 28
  let abcd := round2Op abcd x ia ib ic id 13 5 29
  let abcd := round2Op abcd x id ia ib ic 2 9 30
  let abcd := round2Op abcd x ic id ia ib 7 14 31
  let abcd := round2Op abcd x ib ic id ia 12 20 32
  abcd

def round3Op := roundOp md5H

def round3 (abcd x : List (BitVec 32)) :=
  let abcd := round3Op abcd x ia ib ic id 5 4 33
  let abcd := round3Op abcd x id ia ib ic 8 11 34
  let abcd := round3Op abcd x ic id ia ib 11 16 35
  let abcd := round3Op abcd x ib ic id ia 14 23 36
  let abcd := round3Op abcd x ia ib ic id 1 4 37
  let abcd := round3Op abcd x id ia ib ic 4 11 38
  let abcd := round3Op abcd x ic id ia ib 7 16 39
  let abcd := round3Op abcd x ib ic id ia 10 23 40
  let abcd := round3Op abcd x ia ib ic id 13 4 41
  let abcd := round3Op abcd x id ia ib ic 0 11 42
  let abcd := round3Op abcd x ic id ia ib 3 16 43
  let abcd := round3Op abcd x ib ic id ia 6 23 44
  let abcd := round3Op abcd x ia ib ic id 9 4 45
  let abcd := round3Op abcd x id ia ib ic 12 11 46
  let abcd := round3Op abcd x ic id ia ib 15 16 47
  let abcd := round3Op abcd x ib ic id ia 2 23 48
  abcd

def round4Op := roundOp md5I

def round4 (abcd x : List (BitVec 32)) :=
  let abcd := round4Op abcd x ia ib ic id 0 6 49
  let abcd := round4Op abcd x id ia ib ic 7 10 50
  let abcd := round4Op abcd x ic id ia ib 14 15 51
  let abcd := round4Op abcd x ib ic id ia 5 21 52
  let abcd := round4Op abcd x ia ib ic id 12 6 53
  let abcd := round4Op abcd x id ia ib ic 3 10 54
  let abcd := round4Op abcd x ic id ia ib 10 15 55
  let abcd := round4Op abcd x ib ic id ia 1 21 56
  let abcd := round4Op abcd x ia ib ic id 8 6 57
  let abcd := round4Op abcd x id ia ib ic 15 10 58
  let abcd := round4Op abcd x ic id ia ib 6 15 59
  let abcd := round4Op abcd x ib ic id ia 13 21 60
  let abcd := round4Op abcd x ia ib ic id 4 6 61
  let abcd := round4Op abcd x id ia ib ic 11 10 62
  let abcd := round4Op abcd x ic id ia ib 2 15 63
  let abcd := round4Op abcd x ib ic id ia 9 21 64
  abcd

def rounds (abcd x : List (BitVec 32)) :=
  let abcd := round1 abcd x
  let abcd := round2 abcd x
  let abcd := round3 abcd x
  let abcd := round4 abcd x
  abcd

def overwrite (abcd : List (BitVec 32)) (a b c d : BitVec 32) :=
  let abcd := abcd.set ia a
  let abcd := abcd.set ib b
  let abcd := abcd.set ic c
  let abcd := abcd.set id d
  abcd

/-- Spec.MD5.update_aux saves the input words before the four rounds. -/
def update5 (abcd : List (BitVec 32)) (b : List Byte) :=
  let x := little b
  let aa := abcd[ia]!
  let bb := abcd[ib]!
  let cc := abcd[ic]!
  let dd := abcd[id]!
  let abcd := rounds abcd x
  overwrite abcd (abcd[ia]! + aa) (abcd[ib]! + bb) (abcd[ic]! + cc) (abcd[id]! + dd)

def md5Hash (m : List Byte) :=
  digest BitVec.toLEBytes update5 [0x67452301,0xefcdab89,0x98badcfe,0x10325476]
    (m ++ pad BitVec.toLEBytes m.length)

private theorem zeros (n : Nat) :
    ((64 - ((n : Int) + 8 + 1)) % 64).toNat = (64 - (n + 9) % 64) % 64 := by omega

theorem pad_eq (m : List Byte) : spec.pad m = m ++ pad BitVec.toBEBytes m.length := by
  simp only [spec.pad, pad, zeros, exec.bytesBE_eq, Nat.mul_comm m.length, List.append_assoc]

theorem md5_pad_eq (m : List Byte) : md5.pad m = m ++ pad BitVec.toLEBytes m.length := by
  simp only [md5.pad, pad, zeros, exec.bytesLE_eq, Nat.mul_comm m.length, List.append_assoc]

theorem update1_eq : update1 = sha1.compress := by
  have hf : f = sha1.f := by
    funext t x y z
    unfold f sha1.f ch maj
    split_ifs <;> first | rfl | omega
  unfold update1
  rw [hf, big, ← exec.packBE_eq]
  rfl

theorem hol_eq (h : List (BitVec 32)) (b : List Byte) (hh : h.length = 5) (hb : b.length = 64) :
    holSha1.block (words b) h = update1 h b := by
  rw [update1_eq, holSha1.block_words h b hh hb]

theorem sha1_eq (m : List Byte) : sha1.hash m = sha1Hash m := by
  rw [sha1.hash, pad_eq, s2n.blocks_eq, sha1Hash, digest, update1_eq, exec.bytesBE_eq]
  rfl

theorem sha256_eq (m : List Byte) : sha256.hash m = sha256Hash m := by
  have hu : sha256.compress = fun h b => fips256.compressBlock h (big b) := by
    funext h b
    rw [sha256.compress_eq_fips, big, ← exec.packBE_eq]
    rfl
  rw [sha256.hash, pad_eq, s2n.blocks_eq, hu, sha256Hash, digest, exec.bytesBE_eq]
  rfl

/-- Instantiate HACL*'s four index permutations with the parameters of four
successive Rind operations. Only the proof uses this grouped schedule. -/
private def four (x abcd : List (BitVec 32)) (t : Nat) :=
  let step := fun j st a b c d =>
    roundOp (md5.fn j) st x a b c d md5.ops[j]!.1 md5.ops[j]!.2 (j + 1)
  let abcd := step t abcd ia ib ic id
  let abcd := step (t+1) abcd id ia ib ic
  let abcd := step (t+2) abcd ic id ia ib
  step (t+3) abcd ib ic id ia

/-- Rind's rotating buffer is back in physical order after four operations. -/
private theorem four_eq (x st : List (BitVec 32)) (t : Nat) (hs : st.length = 4) :
    four x st t = md5.op x (md5.op x (md5.op x (md5.op x st t) (t+1)) (t+2)) (t+3) := by
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hs
  have ht : table = md5.T := by decide
  simp only [four, roundOp, md5.op, ia, ib, ic, id, ht, Nat.add_sub_cancel,
    List.set_cons_zero, List.set_cons_succ, List.getElem!_cons_zero, List.getElem!_cons_succ]

private theorem groups_eq (x st : List (BitVec 32)) (hs : st.length = 4) (n : Nat) :
    (List.range n).foldl (fun s j => four x s (4*j)) st =
      (List.range (4*n)).foldl (md5.op x) st ∧
    ((List.range (4*n)).foldl (md5.op x) st).length = 4 := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih.1,
      four_eq _ _ _ ih.2, Nat.mul_succ]
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [true_and, md5.op, List.length_cons, List.length_nil]

/-- Check every literal call against the grouped schedule without evaluating
the rounds on any particular state or message. -/
private theorem schedule_eq (st x : List (BitVec 32)) :
    rounds st x = (List.range 16).foldl (fun s j => four x s (4*j)) st := by
  simp only [rounds, round1, round2, round3, round4, round1Op, round2Op, round3Op, round4Op,
    List.range, List.range.loop, List.foldl, four, Nat.reduceMul, Nat.reduceAdd, md5.fn,
    Nat.reduceLT, ite_true, ite_false, md5.ops, List.getElem!_cons_zero, List.getElem!_cons_succ,
    show md5F = md5.F by funext x y z; simp only [md5F, md5.F],
    show md5G = md5.G by funext x y z; simp only [md5G, md5.G],
    show md5H = md5.H by funext x y z; simp only [md5H, md5.H],
    show md5I = md5.I by funext x y z; simp only [md5I, md5.I]]

theorem update5_eq (st : List (BitVec 32)) (b : List Byte) (hs : st.length = 4) :
    update5 st b = md5.compress st b ∧ (md5.compress st b).length = 4 := by
  obtain ⟨hr, hl⟩ := groups_eq (md5.words b) st hs 16
  rw [← schedule_eq] at hr
  change rounds st (md5.words b) = (List.range 64).foldl (md5.op (md5.words b)) st at hr
  rw [← hr] at hl
  have hw : little b = md5.words b := by
    simp only [little, parse, md5.words, exec.packLE_eq]
  simp only [update5, md5.compress, ← hr, hw]
  generalize rounds st (md5.words b) = out at hl ⊢
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hs
  obtain ⟨e, f, g, i, rfl⟩ := List.length_eq_four.mp hl
  simp [overwrite, ia, ib, ic, id]

private theorem blocks_eq (bs : List (List Byte)) (st : List (BitVec 32)) (hs : st.length = 4) :
    bs.foldl md5.compress st = bs.foldl update5 st := by
  induction bs generalizing st with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨he, hl⟩ := update5_eq st b hs
    rw [List.foldl_cons, List.foldl_cons, he, ih _ hl]

theorem md5_eq (m : List Byte) : md5.hash m = md5Hash m := by
  rw [md5.hash, md5_pad_eq, s2n.blocks_eq, md5Hash, digest,
    blocks_eq _ md5.H0 (by decide), md5.H0, exec.bytesLE_eq]

end rind.spec.hacl
