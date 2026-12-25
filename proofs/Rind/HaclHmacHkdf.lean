-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- Copyright 2015-2016 Jonathan Protzenko and Microsoft Research
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.HashSpec
@[expose] public section

/-!
# HACL*'s agile HMAC and HKDF specifications

A transliteration of HACL* commit `f557259007db9933442dde10aa995c1b00bd3446`'s
* https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Agile.HMAC.fst
  (with `xor` from its `Spec.Agile.HMAC.fsti`),
* https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Agile.HKDF.fst,
* and the library functions they call: `Lib.Sequence.generate_blocks` and `sub`
  (https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/lib/Lib.Sequence.fst),
  `Lib.LoopCombinators.repeat_gen` and `repeat_right`
  (https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/lib/Lib.LoopCombinators.fst),
  and `Spec.Loops.seq_map` from the karamel revision that commit's `flake.lock`
  pins
  (https://github.com/FStarLang/karamel/blob/bd2d4fa8a61344042c7cd7a31013d72bfe4568ce/krmllib/Spec.Loops.fst).

The hash algorithm `a` becomes its hash function `H`, `block_length a`
becomes `B`, and `hash_length a` becomes `hashLen`. `bytes` and `seq t` become
`List`, `u8 n` becomes `BitVec.ofNat 8 n`, and F*'s `@|` (`Seq.append`, right
associative) becomes `++` with its grouping kept. F*'s refinement types and the
index-dependent accumulator types of `generate_blocks` and `repeat_gen` carry
only lengths and bounds, so they are dropped, along with the parameters only
they mention (`generate_blocks`'s `len`, `max` and `a`); the theorems below
state the one length fact they need, that `H` returns `hashLen` bytes, as a
hypothesis.

The `correspondence` theorems prove `rind.spec.hmac`, `rind.spec.hkdfExtract`
and `rind.spec.hkdfExpand` compute the same bytes, for any hash.
-/

namespace rind.hacl

/-- karamel `Spec.Loops.seq_map`. -/
def seqMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: s => f x :: seqMap f s

/-- HACL* `Lib.LoopCombinators.repeat_right`, whose precondition `lo ≤ hi`
makes `lo = hi` and `¬ lo < hi` the same test. -/
def repeatRight {α : Type} (lo hi : Nat) (f : Nat → α → α) (acc : α) : α :=
  if lo < hi then f (hi - 1) (repeatRight lo (hi - 1) f acc) else acc
termination_by hi - lo

/-- HACL* `Lib.LoopCombinators.repeat_gen`. -/
def repeatGen {α : Type} (n : Nat) (f : Nat → α → α) (acc0 : α) : α :=
  repeatRight 0 n f acc0

/-- HACL* `Lib.Sequence.generate_blocks_inner`. -/
def generateBlocksInner {α t : Type} (f : Nat → α → α × List t) (i : Nat)
    (acc : α × List t) : α × List t :=
  let (acc, o) := acc
  let (acc', block) := f i acc
  let o' := o ++ block
  (acc', o')

/-- HACL* `Lib.Sequence.generate_blocks`. -/
def generateBlocks {α t : Type} (n : Nat) (f : Nat → α → α × List t) (acc0 : α) : α × List t :=
  let a0 := (acc0, ([] : List t))
  repeatGen n (generateBlocksInner f) a0

/-- HACL* `Lib.Sequence.sub`, which is F*'s `Seq.slice s start (start + n)`. -/
def sub {t : Type} (s : List t) (start n : Nat) : List t :=
  (s.drop start).take (start + n - start)

/-- HACL* `Spec.Agile.HMAC.xor`. -/
def xor (x : Byte) (v : List Byte) : List Byte :=
  seqMap (x ^^^ ·) v

/-- HACL* `Spec.Agile.HMAC.wrap`. -/
def wrap (H : List Byte → List Byte) (B : Nat) (key : List Byte) : List Byte :=
  let key0 := if key.length ≤ B then key else H key
  let paddingLength := B - key0.length
  key0 ++ List.replicate paddingLength 0

/-- HACL* `Spec.Agile.HMAC.hmac`. -/
def hmac (H : List Byte → List Byte) (B : Nat) (key data : List Byte) : List Byte :=
  let k := wrap H B key
  let h1 := H (xor 0x36 k ++ data)
  let h2 := H (xor 0x5c k ++ h1)
  h2

/-- HACL* `Spec.Agile.HKDF.extract`, which is `Spec.Agile.HMAC.hmac`. -/
def extract (H : List Byte → List Byte) (B : Nat) (salt ikm : List Byte) : List Byte :=
  hmac H B salt ikm

/-- HACL* `Spec.Agile.HKDF.expand_loop`, computing `T(i + 1)` from `T(i)`. -/
def expandLoop (H : List Byte → List Byte) (B : Nat) (prk info : List Byte) (_n i : Nat)
    (tag : List Byte) : List Byte × List Byte :=
  let t := hmac H B prk (tag ++ (info ++ List.replicate 1 (BitVec.ofNat 8 (i + 1))))
  (t, t)

/-- HACL* `Spec.Agile.HKDF.expand`: the `len / hashLen` whole blocks from
`generate_blocks`, then a final partial block if `len` is not a multiple. -/
def expand (H : List Byte → List Byte) (B hashLen : Nat) (prk info : List Byte) (len : Nat) :
    List Byte :=
  let tlen := hashLen
  let n := len / tlen
  let (tag, output) := generateBlocks n (expandLoop H B prk info n) ([] : List Byte)
  if n * tlen < len then
    let t := hmac H B prk (tag ++ (info ++ List.replicate 1 (BitVec.ofNat 8 (n + 1))))
    output ++ sub t 0 (len - n * tlen)
  else
    output

namespace correspondence

theorem seqMap_eq {α β : Type} (f : α → β) (s : List α) : seqMap f s = s.map f := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [seqMap, ih]

theorem repeatGen_zero {α : Type} (f : Nat → α → α) (acc : α) : repeatGen 0 f acc = acc := by
  simp [repeatGen, repeatRight]

theorem repeatGen_succ {α : Type} (n : Nat) (f : Nat → α → α) (acc : α) :
    repeatGen (n + 1) f acc = f n (repeatGen n f acc) := by
  rw [repeatGen, repeatRight]
  simp [repeatGen]

/-- `repeat_gen` is a left fold over `0, ..., n - 1`. -/
theorem repeatGen_eq_foldl {α : Type} (n : Nat) (f : Nat → α → α) (acc : α) :
    repeatGen n f acc = (List.range n).foldl (fun acc i => f i acc) acc := by
  induction n with
  | zero => simp [repeatGen_zero]
  | succ n ih => simp [repeatGen_succ, ih, List.range_succ, List.foldl_append]

/-- HACL* and Rind HMAC compute the same bytes. -/
theorem hmac_eq (H : List Byte → List Byte) (B : Nat) (key data : List Byte) :
    hmac H B key data = rind.spec.hmac H B key data := by
  simp [hmac, wrap, xor, seqMap_eq, rind.spec.hmac, BitVec.xor_comm]

/-- HACL* and Rind HKDF-Extract compute the same bytes. -/
theorem extract_eq (H : List Byte → List Byte) (B : Nat) (salt ikm : List Byte) :
    extract H B salt ikm = rind.spec.hkdfExtract (rind.spec.hmac H B) salt ikm := by
  simp [extract, rind.spec.hkdfExtract, hmac_eq]

/-- Rind's HKDF-Expand step. -/
private def step (prf : List Byte → List Byte → List Byte) (prk info : List Byte)
    (acc : List Byte × List Byte) (i : Nat) : List Byte × List Byte :=
  let t := prf prk (acc.1 ++ info ++ [BitVec.ofNat 8 (i + 1)])
  (t, acc.2 ++ t)

/-- `generate_blocks` over `expand_loop` is Rind's HKDF-Expand fold. -/
private theorem generateBlocks_eq (H : List Byte → List Byte) (B : Nat) (prk info : List Byte)
    (n m : Nat) :
    generateBlocks n (expandLoop H B prk info m) [] =
      (List.range n).foldl (step (rind.spec.hmac H B) prk info) ([], []) := by
  rw [generateBlocks, repeatGen_eq_foldl]
  congr 1
  funext acc i
  simp [generateBlocksInner, expandLoop, step, hmac_eq, List.append_assoc]

/-- Each step appends one `hashLen`-byte block. -/
private theorem foldl_step_length (prf : List Byte → List Byte → List Byte) (hashLen : Nat)
    (hprf : ∀ k x, (prf k x).length = hashLen) (prk info : List Byte) (n : Nat) :
    ((List.range n).foldl (step prf prk info) ([], [])).2.length = n * hashLen := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, List.foldl_append, step, hprf, ih, Nat.succ_mul]

/-- `⌈L / h⌉`, as Rind's `(L + h - 1) / h` states it, is `⌊L / h⌋` plus one
for a partial block. -/
private theorem ceil_div (L h : Nat) (hh : 0 < h) :
    (L + h - 1) / h = L / h + (if L % h = 0 then 0 else 1) := by
  have hdm := Nat.div_add_mod L h
  have hm := Nat.mod_lt L hh
  have e : L + h - 1 = (L % h + h - 1) + h * (L / h) := by omega
  rw [e, Nat.add_mul_div_left _ _ hh, Nat.add_comm]
  congr 1
  split
  · exact Nat.div_eq_of_lt (by omega)
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- HACL* and Rind HKDF-Expand compute the same bytes for any hash `H` of
`hashLen`-byte outputs, which HACL*'s `lbytes (hash_length a)` result type of
`hmac` states. -/
theorem expand_eq (H : List Byte → List Byte) (B hashLen : Nat)
    (hH : ∀ x, (H x).length = hashLen) (prk info : List Byte) (len : Nat) :
    expand H B hashLen prk info len =
      rind.spec.hkdfExpand (rind.spec.hmac H B) hashLen prk info len := by
  have hprf : ∀ k x, (rind.spec.hmac H B k x).length = hashLen := fun _ _ => hH _
  have hfold := foldl_step_length (rind.spec.hmac H B) hashLen hprf prk info
  have hrind : rind.spec.hkdfExpand (rind.spec.hmac H B) hashLen prk info len =
      ((List.range ((len + hashLen - 1) / hashLen)).foldl
        (step (rind.spec.hmac H B) prk info) ([], [])).2.take len := rfl
  rw [hrind]
  simp only [expand, generateBlocks_eq]
  rcases Nat.eq_zero_or_pos hashLen with h0 | hpos
  · subst h0
    have hz : ∀ x, rind.spec.hmac H B prk x = [] :=
      fun _ => List.eq_nil_of_length_eq_zero (hprf _ _)
    simp [sub, hmac_eq, hz]
  · have hdm := Nat.div_add_mod' len hashLen
    have hfn := hfold (len / hashLen)
    split
    · rename_i hlt
      have hne : len % hashLen ≠ 0 := by omega
      rw [ceil_div len hashLen hpos]
      simp only [hne, ↓reduceIte]
      rw [List.range_succ, List.foldl_append]
      generalize List.foldl (step (rind.spec.hmac H B) prk info) ([], [])
        (List.range (len / hashLen)) = F at hfn ⊢
      obtain ⟨tag, out⟩ := F
      simp only [List.foldl_cons, List.foldl_nil, step, sub, hmac_eq, List.drop_zero,
        Nat.zero_add, Nat.sub_zero, List.take_append, List.append_assoc] at hfn ⊢
      rw [List.take_of_length_le (by omega : out.length ≤ len), hfn]
      rfl
    · rename_i hge
      have he : len % hashLen = 0 := by omega
      rw [ceil_div len hashLen hpos]
      simp only [he, ↓reduceIte, Nat.add_zero]
      exact (List.take_of_length_le (by omega)).symm

end correspondence
end rind.hacl
