-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.Exec.Vale
public import Rind.ExecBytes
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
@[expose] public section

/-!
# Vale's AES-GCM spec

What HACL*'s Vale states its AES-GCM routines compute, and the key and GHASH
key layout their preconditions require, transliterated from `vale/specs` and
`vale/code/crypto/aes` at HACL* f557259007db9933442dde10aa995c1b00bd3446,
which `admin/import-hacl` imports the routines from:

- `Vale.AES.AES_s` and `Vale.AES.AES_common_s`: AES's key expansion and cipher;
- `Vale.Math.Poly2_s`, `Vale.AES.GF128_s`, `Vale.AES.GF128`, and
  `Vale.AES.OptPublic`: GF(2^128) and the GHASH key powers `hkeys_reqs_pub`;
- `Vale.Def.Types_s`: how bytes, words, and `quad32`s convert;
- `Vale.AES.GHash_s`, `Vale.AES.GCTR_s`, and `Vale.AES.GCM_s`: AES-GCM.

Vale leaves AES's round functions assumed (`assume val`): `sub_bytes`,
`sub_word`, `shift_rows_LE`, `mix_columns_LE`, and `rot_word_LE`. They are
FIPS 197's here, `sbox` and `mixColumns` irreducible, so they are the functions the
AES-NI instructions compute in `Rind.X86_64.Simd`.

Vale's GCM bounds the message and AAD below 2^32 bytes, the most its routines
take. rind's own kernels take more, so `gctrEncrypt`, `gcmEncrypt`, and
`gcmDecrypt` drop that bound, as the composition rule allows for a function a
proof must compute; Vale's theorems still state it.
-/

namespace rind.vale

open Polynomial

/-! ## GF(2^128), `Vale.Math.Poly2_s`, `Vale.AES.GF128_s`, `Vale.AES.GF128` -/

/-- `poly`: polynomials over GF(2). -/
abbrev Poly := Polynomial (ZMod 2)

/-- `of_quad32`: coefficient `i` is bit `i`. -/
noncomputable def ofQuad32 (q : Quad32) : Poly :=
  ∑ i ∈ Finset.range 128, if q.getLsbD i then X ^ i else 0

/-- `reverse a n`: coefficient `i` becomes coefficient `n - i`, and those past
`n` drop. -/
noncomputable def reverse (a : Poly) (n : Nat) : Poly :=
  ∑ i ∈ Finset.range (n + 1), C (a.coeff (n - i)) * X ^ i

/-- `mask a n`: the coefficients below `n`. -/
noncomputable def mask (a : Poly) (n : Nat) : Poly :=
  ∑ i ∈ Finset.range n, C (a.coeff i) * X ^ i

/-- `shift p n`: times `x^n`, dropping the coefficients that fall below zero. -/
noncomputable def shift (p : Poly) : Int → Poly
  | .ofNat n => X ^ n * p
  | .negSucc n => divX^[n + 1] p

/-- `gf128_modulus_low_terms`: `x^7 + x^2 + x + 1`. -/
@[irreducible] noncomputable def gf128ModulusLowTerms : Poly := 1 + X + X ^ 2 + X ^ 7

/-- `gf128_modulus`: `x^128 + x^7 + x^2 + x + 1`. -/
@[irreducible] noncomputable def gf128Modulus : Poly := X ^ 128 + gf128ModulusLowTerms

/-- `gf128_mul`. -/
noncomputable def gf128Mul (a b : Poly) : Poly := (a * b) %ₘ gf128Modulus

/-- `gf128_mul_rev`, Vale's `*~`: the product with the bits reversed. -/
noncomputable def gf128MulRev (a b : Poly) : Poly :=
  reverse (gf128Mul (reverse a 127) (reverse b 127)) 127

/-- `shift_key_1`. -/
noncomputable def shiftKey1 (n : Nat) (f h : Poly) : Poly :=
  let g := X ^ n + f
  let h1 := shift h 1
  let offset := reverse (shift g (-1)) (n - 1)
  mask h1 n + if h1.coeff n ≠ 0 then offset else 0

/-! ## The GHASH key powers, `Vale.AES.OptPublic` -/

/-- `g_power`. -/
noncomputable def gPower (a : Poly) : Nat → Poly
  | 0 => 0
  | 1 => a
  | n + 1 => gf128MulRev a (gPower a n)

/-- `gf128_power`. -/
noncomputable def gf128Power (h : Poly) (n : Nat) : Poly :=
  shiftKey1 128 gf128ModulusLowTerms (gPower h n)

/-- `hkeys_reqs_pub`: the layout of the GHASH key powers the routines read. -/
def hkeysReqsPub (hkeys : List Quad32) (hBE : Quad32) : Prop :=
  let h := ofQuad32 (reverseBytesQuad32 (reverseBytesQuad32 hBE))
  hkeys.length ≥ 8 ∧
  ofQuad32 hkeys[0]! = gf128Power h 1 ∧
  ofQuad32 hkeys[1]! = gf128Power h 2 ∧
  hkeys[2]! = hBE ∧
  ofQuad32 hkeys[3]! = gf128Power h 3 ∧
  ofQuad32 hkeys[4]! = gf128Power h 4 ∧
  hkeys[5]! = mkfour 0 0 0 0 ∧
  ofQuad32 hkeys[6]! = gf128Power h 5 ∧
  ofQuad32 hkeys[7]! = gf128Power h 6

/-! ## GHASH, `Vale.AES.GHash_s` -/

/-- `to_quad32`: bit `i` is coefficient `i`, below 128. -/
noncomputable def toQuad32 (a : Poly) : Quad32 :=
  BitVec.ofNat 128 (∑ i ∈ Finset.range 128, if a.coeff i ≠ 0 then 2 ^ i else 0)

/-- `gf128_mul_LE`: the product of two blocks laid out as their bytes, least
significant first, through `gf128_of_quad32` and `gf128_to_quad32`. -/
noncomputable def gf128MulLE (a b : Quad32) : Quad32 :=
  let aBE := reverseBytesQuad32 a
  let bBE := reverseBytesQuad32 b
  let abBE := toQuad32 (reverse (gf128Mul (reverse (ofQuad32 aBE) 127) (reverse (ofQuad32 bBE) 127)) 127)
  reverseBytesQuad32 abBE

/-- `ghash_LE_def`: each block XORed into the hash and multiplied by `h`, from
zero. Vale's recursion on `all_but_last` is this left fold; it requires a
block, and with none the fold is zero. -/
noncomputable def ghashLE (h : Quad32) (x : List Quad32) : Quad32 :=
  x.foldl (fun y xi => gf128MulLE (y ^^^ xi) h) 0

/-- `compute_iv_BE_def`, the counter block for an IV: a 96-bit one followed by
1, or else the GHASH of the IV and its bit length. -/
noncomputable def computeIvBE (hLE : Quad32) (iv : List (BitVec 8)) : Quad32 :=
  if 8 * iv.length = 96 then
    let ivLE := leBytesToQuad32 (padTo128Bits iv)
    let ivBE := reverseBytesQuad32 ivLE
    ivBE.extractLsb' 32 96 ++ (1 : BitVec 32)
  else
    let paddedIvQuads := leBytesToSeqQuad32 (padTo128Bits iv)
    let lengthBE := insertNat64 (mkfour 0 0 0 0) (8 * iv.length) 0
    let lengthLE := reverseBytesQuad32 lengthBE
    reverseBytesQuad32 (ghashLE hLE (paddedIvQuads ++ [lengthLE]))

/-- The tag's hash, as `gcm_encrypt_LE_def` and `gcm_decrypt_LE_def` compute
it from the AAD and ciphertext. -/
noncomputable def gcmHash (hLE : Quad32) (auth cipher : List (BitVec 8)) : Quad32 :=
  let lengthsBE := insertNat64 (insertNat64 (mkfour 0 0 0 0) (8 * auth.length) 1) (8 * cipher.length) 0
  let lengthsLE := reverseBytesQuad32 lengthsBE
  let zeroPaddedC := leBytesToSeqQuad32 (padTo128Bits cipher)
  let zeroPaddedA := leBytesToSeqQuad32 (padTo128Bits auth)
  ghashLE hLE (zeroPaddedA ++ (zeroPaddedC ++ [lengthsLE]))

/-- `gcm_encrypt_LE_def`: AES-GCM's ciphertext and tag, with Vale's AES and
GHASH, the round functions read as FIPS 197's, without its bound of 2^32
bytes on the message and AAD. -/
noncomputable def gcmEncrypt (alg : Algorithm) (key iv plain auth : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) :=
  let keyLE := seqNat8ToSeqNat32LE key
  let hLE := aesEncrypt alg keyLE (mkfour 0 0 0 0)
  let j0BE := computeIvBE hLE iv
  let c := gctrEncrypt (inc32 j0BE 1) plain alg keyLE
  let t := gctrEncrypt j0BE (leQuad32ToBytes (gcmHash hLE auth c)) alg keyLE
  (c, t)

/-- `gcm_decrypt_LE_def`: AES-GCM's plaintext, and whether the tag matches,
without its bound of 2^32 bytes on the ciphertext and AAD. -/
noncomputable def gcmDecrypt (alg : Algorithm) (key iv cipher auth tag : List (BitVec 8)) :
    List (BitVec 8) × Bool :=
  let keyLE := seqNat8ToSeqNat32LE key
  let hLE := aesEncrypt alg keyLE (mkfour 0 0 0 0)
  let j0BE := computeIvBE hLE iv
  let p := gctrEncrypt (inc32 j0BE 1) cipher alg keyLE
  let t := gctrEncrypt j0BE (leQuad32ToBytes (gcmHash hLE auth cipher)) alg keyLE
  (p, t == tag)

end rind.vale
