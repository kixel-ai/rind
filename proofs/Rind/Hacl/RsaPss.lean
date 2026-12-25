-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- Copyright 2008-2014 Nikhil Swamy and Microsoft Research
-- SPDX-License-Identifier: Apache-2.0

module
@[expose] public section

/-!
# HACL*'s RSA-PSS spec

HACL*'s `specs/Spec.RSAPSS.fst` at f557259007db9933442dde10aa995c1b00bd3446,
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.RSAPSS.fst,
transliterated with the definitions it uses from the same commit's
`lib/Lib.IntTypes.fsti`, `lib/Lib.Sequence.fst`, `lib/Lib.LoopCombinators.fst`,
`lib/Lib.ByteSequence.fst`, `lib/Lib.NatMod.fst`, and
`specs/Spec.Hash.Definitions.fst`, and from F*'s `ulib/FStar.Seq.Base.fst`.
It imports nothing of rind's: `Rind.RsaPssHacl` proves `Rind.Rsa` equal to it.

- `uint8` is `BitVec 8`, and `seq`, `lseq`, and `lbytes` are lists, as
  `FStar.Seq.Base` models a sequence. Lib.IntTypes' `size_t` and `nat` are
  `Nat`.
- F*'s refinements of arguments are dropped: outside them these total functions
  compute what F* leaves undefined, and the theorems over them assume what the
  refinements state. Where F* reads a length from an implicit argument
  (`#len`), these read the list's length, which F*'s type makes equal, and
  arguments that only appear in types, such as `generate_blocks`'s `len` and
  `max`, are dropped.
- `Spec.Agile.Hash.hash` is the argument `hash`: SHA-2 is outside this file,
  and the theorems assume only what its type `lbytes (hash_length a)` states.
- `Lib.ByteSequence.lbytes_eq` is equality, as its type
  `b:bool{b <==> b1 == b2}` states, rather than its constant-time mask.
- Not transliterated: the lemma `os2ip_lemma`, and loading keys from bytes,
  `rsapss_load_pkey`, `rsapss_load_skey`, `rsapss_skey_sign`, and
  `rsapss_pkey_verify`, which `Rind.Rsa` has no counterpart of.
-/

namespace rind.hacl

variable {α β : Type}

/-! ## Machine integers, `Lib.IntTypes` -/

/-- `max_size_t`: `maxint U32`, `pow2 32 - 1`. -/
def maxSizeT : Nat := 2 ^ 32 - 1

/-- `u8 n`. -/
def u8 (n : Nat) : BitVec 8 := BitVec.ofNat 8 n

/-! ## Sequences, `FStar.Seq.Base` and `Lib.Sequence` -/

/-- `index s n`, `s.[n]`, for `n < length s`: `Seq.index`, `List.index`. -/
def index (s : List (BitVec 8)) (n : Nat) : BitVec 8 := s.getD n 0

/-- `create len init`: `Seq.create`, `len` copies of `init`. -/
def create (len : Nat) (init : α) : List α := List.replicate len init

/-- `upd s n x`, `s.[n] <- x`, for `n < length s`: `Seq.upd`. -/
def upd (s : List α) (n : Nat) (x : α) : List α := s.set n x

/-- `Seq.slice s i j`, for `i ≤ j ≤ length s`: elements `i` to `j`. -/
def slice (s : List α) (i j : Nat) : List α := (s.drop i).take (j - i)

/-- `sub s start n`. -/
def sub (s : List α) (start n : Nat) : List α := slice s start (start + n)

/-- `update_sub s start n x`, for `x` of length `n`. -/
def updateSub (s : List α) (start n : Nat) (x : List α) : List α :=
  (slice s 0 start ++ x) ++ slice s (start + n) s.length

/-! ## Loops, `Lib.LoopCombinators` -/

/-- `repeat_gen n a f acc0`, which is `repeat_right 0 n a f acc0`: the
accumulator family `a` only refines the type. -/
def repeatGen : Nat → (Nat → β → β) → β → β
  | 0, _, acc0 => acc0
  | n + 1, f, acc0 => f n (repeatGen n f acc0)

/-- `createi len init_f`: `repeat_gen_inductive`, which computes `repeat_gen`,
of `createi_step`, which appends `init_f i` with `Seq.snoc`. -/
def createi (len : Nat) (initF : Nat → α) : List α :=
  repeatGen len (fun i si => si ++ [initF i]) []

/-- `map2 #len f s1 s2`, for `s1` and `s2` of length `len`. -/
def map2 (f : BitVec 8 → BitVec 8 → BitVec 8) (s1 s2 : List (BitVec 8)) :
    List (BitVec 8) :=
  createi s1.length fun i => f (index s1 i) (index s2 i)

/-- `generate_blocks_inner`: appends `f`'s block to the output. -/
def generateBlocksInner (f : Nat → β → β × List α) (i : Nat) (acc : β × List α) :
    β × List α :=
  let (acc, o) := acc
  let (acc', block) := f i acc
  (acc', o ++ block)

/-- `generate_blocks len max n a f acc0`. -/
def generateBlocks (n : Nat) (f : Nat → β → β × List α) (acc0 : β) : β × List α :=
  repeatGen n (generateBlocksInner f) (acc0, [])

/-! ## Byte strings, `Lib.ByteSequence` -/

/-- `nat_from_intseq_be_` over `U8`: the last byte plus `pow2 8` times the
number the others encode. -/
def natFromIntseqBe (b : List (BitVec 8)) : Nat :=
  if h : b.length = 0 then 0
  else
    let l := (index b (b.length - 1)).toNat
    let shift := 2 ^ 8
    let n' := natFromIntseqBe (slice b 0 (b.length - 1))
    l + shift * n'
termination_by b.length
decreasing_by simp only [slice, List.length_take, List.drop_zero]; omega

/-- `nat_to_intseq_be_ len n` over `U8`, for `n < pow2 (8 * len)`. -/
def natToIntseqBe : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | len' + 1, n =>
    let tt := u8 (n % 2 ^ 8)
    let n' := n / 2 ^ 8
    let b' := natToIntseqBe len' n'
    b' ++ create 1 tt

/-- `lbytes_eq b1 b2`, for `b1` and `b2` of one length: whether they are
equal. -/
def lbytesEq (b1 b2 : List (BitVec 8)) : Bool := decide (b1 = b2)

/-! ## Modular arithmetic, `Lib.NatMod` -/

/-- `mul_mod #m a b`. -/
def mulMod (m a b : Nat) : Nat := a * b % m

/-- `pow_mod_ #m a b`, for `1 < m` and `a < m`, by squaring. -/
def powMod_ (m a b : Nat) : Nat :=
  if b = 0 then 1
  else if b % 2 = 0 then powMod_ m (mulMod m a a) (b / 2)
  else mulMod m a (powMod_ m (mulMod m a a) (b / 2))
termination_by b
decreasing_by all_goals omega

/-- `pow_mod #m a b`. -/
def powMod (m a b : Nat) : Nat := powMod_ m a b

/-! ## Hash algorithms, `Spec.Hash.Definitions` -/

/-- `hash_alg`. -/
inductive HashAlg where
  | SHA2_224
  | SHA2_256
  | SHA2_384
  | SHA2_512
  | SHA1
  | MD5
  | Blake2S
  | Blake2B
  | SHA3_256
  | SHA3_224
  | SHA3_384
  | SHA3_512
  | Shake128
  | Shake256
deriving DecidableEq

/-- `is_md`. -/
def isMd : HashAlg → Bool
  | .MD5 | .SHA1 | .SHA2_224 | .SHA2_256 | .SHA2_384 | .SHA2_512 => true
  | _ => false

/-- `max_input_length`, in bytes. -/
def maxInputLength : HashAlg → Option Nat
  | .MD5 | .SHA1 | .SHA2_224 | .SHA2_256 => some (2 ^ 61 - 1)
  | .SHA2_384 | .SHA2_512 => some (2 ^ 125 - 1)
  | .Blake2S => some (2 ^ 64 - 1)
  | .Blake2B => some (2 ^ 128 - 1)
  | .SHA3_224 | .SHA3_256 | .SHA3_384 | .SHA3_512 | .Shake128 | .Shake256 => none

/-- `word_length`, in bytes. -/
def wordLength : HashAlg → Nat
  | .MD5 | .SHA1 | .SHA2_224 | .SHA2_256 => 4
  | .SHA2_384 | .SHA2_512 => 8
  | .SHA3_224 | .SHA3_256 | .SHA3_384 | .SHA3_512 | .Shake128 | .Shake256 => 8
  | .Blake2S => 4
  | .Blake2B => 8

/-- `hash_word_length`, which F* defines on `md_alg` alone: the others' `0`
is never read. -/
def hashWordLength : HashAlg → Nat
  | .MD5 => 4
  | .SHA1 => 5
  | .SHA2_224 => 7
  | .SHA2_256 => 8
  | .SHA2_384 => 6
  | .SHA2_512 => 8
  | _ => 0

/-- `hash_length`, in bytes, which F* defines for all but SHAKE: theirs, `0`,
is never read. -/
def hashLength (a : HashAlg) : Nat :=
  if isMd a then wordLength a * hashWordLength a
  else
    match a with
    | .SHA3_224 => 28
    | .SHA3_256 => 32
    | .SHA3_384 => 48
    | .SHA3_512 => 64
    | .Blake2S => 4 * 8
    | .Blake2B => 8 * 8
    | _ => 0

/-- `less_than_max_input_length l a`, which despite its name is `l <= max`. -/
def lessThanMaxInputLength (l : Nat) (a : HashAlg) : Bool :=
  match maxInputLength a with
  | some max => decide (l ≤ max)
  | none => true

/-! ## RSA-PSS, `Spec.RSAPSS` -/

/-- `blocks x m`, for positive `x` and `m`. -/
def blocks (x m : Nat) : Nat := (x - 1) / m + 1

/-- `xor_bytes #len b1 b2`. -/
def xorBytes (b1 b2 : List (BitVec 8)) : List (BitVec 8) := map2 (fun x y => x ^^^ y) b1 b2

/-- `hash_is_supported a`. -/
def hashIsSupported : HashAlg → Bool
  | .SHA2_256 => true
  | .SHA2_384 => true
  | .SHA2_512 => true
  | _ => false

/-- `rsapss_pkey modBits`. -/
structure RsapssPkey (modBits : Nat) where
  n : Nat
  e : Nat
  n_pos : 0 < n
  n_range : 2 ^ (modBits - 1) < n ∧ n < 2 ^ modBits
  e_pos : 0 < e

/-- `rsapss_skey modBits`. -/
structure RsapssSkey (modBits : Nat) where
  pkey : RsapssPkey modBits
  d : Nat
  d_pos : 0 < d

/-- `db_zero #len db emBits`, for nonempty `db`. -/
def dbZero (db : List (BitVec 8)) (emBits : Nat) : List (BitVec 8) :=
  let msBits := emBits % 8
  if msBits > 0 then upd db 0 (index db 0 &&& (u8 0xff >>> (8 - msBits)))
  else db

/-- `os2ip #len b`: `nat_from_bytes_be b`. -/
def os2ip (b : List (BitVec 8)) : Nat := natFromIntseqBe b

/-- `i2osp len n`: `nat_to_intseq_be len n`, for `n < pow2 (8 * len)`. -/
def i2osp (len n : Nat) : List (BitVec 8) := natToIntseqBe len n

section
variable (hash : HashAlg → List (BitVec 8) → List (BitVec 8))

/-- `mgf_hash_f a len i mgfseed_counter`. -/
def mgfHashF (a : HashAlg) (len i : Nat) (mgfseedCounter : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) :=
  let counter := natToIntseqBe 4 i
  let mgfseedCounter := updateSub mgfseedCounter len 4 counter
  let block := hash a mgfseedCounter
  (mgfseedCounter, block)

/-- `mgf_hash a len mgfseed maskLen`. -/
def mgfHash (a : HashAlg) (len : Nat) (mgfseed : List (BitVec 8)) (maskLen : Nat) :
    List (BitVec 8) :=
  let mgfseedCounter := create (len + 4) (u8 0)
  let mgfseedCounter := updateSub mgfseedCounter 0 len mgfseed
  let hLen := hashLength a
  let n := blocks maskLen hLen
  let (_, acc) := generateBlocks n (mgfHashF hash a len) mgfseedCounter
  sub acc 0 maskLen

/-- `pss_encode a sLen salt msgLen msg emBits`. -/
def pssEncode (a : HashAlg) (sLen : Nat) (salt : List (BitVec 8)) (_msgLen : Nat)
    (msg : List (BitVec 8)) (emBits : Nat) : List (BitVec 8) :=
  let mHash := hash a msg
  let hLen := hashLength a
  -- m1 = [8 * 0x00; mHash; salt]
  let m1Len := 8 + hLen + sLen
  let m1 := create m1Len (u8 0)
  let m1 := updateSub m1 8 hLen mHash
  let m1 := updateSub m1 (8 + hLen) sLen salt
  let m1Hash := hash a m1
  -- db = [0x00;..; 0x00; 0x01; salt]
  let emLen := blocks emBits 8
  let dbLen := emLen - hLen - 1
  let db := create dbLen (u8 0)
  let lastBeforeSalt := dbLen - sLen - 1
  let db := upd db lastBeforeSalt (u8 1)
  let db := updateSub db (lastBeforeSalt + 1) sLen salt
  let dbMask := mgfHash hash a hLen m1Hash dbLen
  let maskedDB := xorBytes db dbMask
  let maskedDB := dbZero maskedDB emBits
  -- em = [maskedDB; m1Hash; 0xbc]
  let em := create emLen (u8 0)
  let em := updateSub em 0 dbLen maskedDB
  let em := updateSub em dbLen hLen m1Hash
  upd em (emLen - 1) (u8 0xbc)

/-- `pss_verify_ a sLen msgLen msg emBits em`. -/
def pssVerify_ (a : HashAlg) (sLen _msgLen : Nat) (msg : List (BitVec 8)) (emBits : Nat)
    (em : List (BitVec 8)) : Bool :=
  let hLen := hashLength a
  let emLen := blocks emBits 8
  let dbLen := emLen - hLen - 1
  let maskedDB := sub em 0 dbLen
  let m1Hash := sub em dbLen hLen
  let dbMask := mgfHash hash a hLen m1Hash dbLen
  let db := xorBytes dbMask maskedDB
  let db := dbZero db emBits
  let padLen := emLen - sLen - hLen - 1
  let pad2 := create padLen (u8 0)
  let pad2 := upd pad2 (padLen - 1) (u8 0x01)
  let pad := sub db 0 padLen
  let salt := sub db padLen sLen
  if !lbytesEq pad pad2 then false
  else
    let mHash := hash a msg
    let m1Len := 8 + hLen + sLen
    let m1 := create m1Len (u8 0)
    let m1 := updateSub m1 8 hLen mHash
    let m1 := updateSub m1 (8 + hLen) sLen salt
    let m1Hash0 := hash a m1
    lbytesEq m1Hash0 m1Hash

/-- `pss_verify a sLen msgLen msg emBits em`. -/
def pssVerify (a : HashAlg) (sLen msgLen : Nat) (msg : List (BitVec 8)) (emBits : Nat)
    (em : List (BitVec 8)) : Bool :=
  let emLen := blocks emBits 8
  let msBits := emBits % 8
  let em_0 := if msBits > 0 then index em 0 &&& (u8 0xff <<< msBits) else u8 0
  let em_last := index em (emLen - 1)
  if emLen < sLen + hashLength a + 2 then false
  else
    if !(em_last == 0xbc && em_0 == 0) then false
    else pssVerify_ hash a sLen msgLen msg emBits em

/-- `rsapss_sign_ a modBits skey sLen salt msgLen msg`. -/
def rsapssSign_ (a : HashAlg) (modBits : Nat) (skey : RsapssSkey modBits) (sLen : Nat)
    (salt : List (BitVec 8)) (msgLen : Nat) (msg : List (BitVec 8)) :
    Bool × List (BitVec 8) :=
  let pkey := skey.pkey
  let n := pkey.n
  let e := pkey.e
  let d := skey.d
  let k := blocks modBits 8
  let emBits := modBits - 1
  let em := pssEncode hash a sLen salt msgLen msg emBits
  let m := os2ip em
  let s := powMod n m d
  let m' := powMod n s e
  let eq_m := m == m'
  let s := if eq_m then s else 0
  (eq_m, i2osp k s)

/-- `rsapss_sign a modBits skey sLen salt msgLen msg`. -/
def rsapssSign (a : HashAlg) (modBits : Nat) (skey : RsapssSkey modBits) (sLen : Nat)
    (salt : List (BitVec 8)) (msgLen : Nat) (msg : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  let b :=
    decide (sLen + hashLength a + 8 ≤ maxSizeT) &&
    lessThanMaxInputLength (sLen + hashLength a + 8) a &&
    lessThanMaxInputLength msgLen a &&
    decide (sLen + hashLength a + 2 ≤ blocks (modBits - 1) 8)
  if b then
    let (eq_m, sgnt) := rsapssSign_ hash a modBits skey sLen salt msgLen msg
    if eq_m then some sgnt else none
  else
    none

/-- `rsapss_verify_ a modBits pkey sLen sgnt msgLen msg`. -/
def rsapssVerify_ (a : HashAlg) (modBits : Nat) (pkey : RsapssPkey modBits) (sLen : Nat)
    (sgnt : List (BitVec 8)) (msgLen : Nat) (msg : List (BitVec 8)) : Bool :=
  let n := pkey.n
  let e := pkey.e
  let emBits := modBits - 1
  let emLen := blocks emBits 8
  let s := os2ip sgnt
  if s < n then
    let m := powMod n s e
    if m < 2 ^ (emLen * 8) then
      let em := i2osp emLen m
      pssVerify hash a sLen msgLen msg emBits em
    else false
  else false

/-- `rsapss_verify a modBits pkey sLen k sgnt msgLen msg`. -/
def rsapssVerify (a : HashAlg) (modBits : Nat) (pkey : RsapssPkey modBits) (sLen k : Nat)
    (sgnt : List (BitVec 8)) (msgLen : Nat) (msg : List (BitVec 8)) : Bool :=
  let b :=
    decide (sLen + hashLength a + 8 ≤ maxSizeT) &&
    lessThanMaxInputLength (sLen + hashLength a + 8) a &&
    lessThanMaxInputLength msgLen a &&
    k == blocks modBits 8
  if b then rsapssVerify_ hash a modBits pkey sLen sgnt msgLen msg
  else false

end

end rind.hacl
