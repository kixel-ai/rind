-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.Ed25519Group
@[expose] public section
open Aeneas Aeneas.Std

/-!
# PureEd25519 over the affine group

[Spec.Ed25519.fst](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Ed25519.fst)
lines 20–30 and 94–end. Use the affine meaning of point operations from
`mk_ed25519_comm_monoid`, with s2n-bignum's canonical encoding. Represent
32-byte scalars by their little-endian values (the clamp and reductions fit
in 256 bits). Lists extend the seed and message domains. Length checks
extend verification to reject inputs outside HACL*'s fixed widths.
-/

namespace rind.spec.haclEd

/-- The low byte AND 0xf8 and high byte AND 127 OR 64, as one word. -/
def prune (a : Nat) : Nat := (a &&& (2 ^ 255 - 8)) ||| 2 ^ 254

/-- HACL*'s secret_expand returns the scalar and nonce prefix. -/
def secretExpand (seed : List U8) : Nat × List U8 :=
  let h := sha512 seed
  (prune (leNat (h.take 32)), h.drop 32)

/-- HACL*'s secret_to_public compresses the generator multiple. -/
def secretToPublic (seed : List U8) : List U8 :=
  leBytesOf 32 (edEncode (edPow edB (secretExpand seed).1))

/-- HACL*'s sha512_modq interprets the entire digest little-endian. -/
def hashModQ (bs : List U8) : Nat := leNat (sha512 bs) % n25519

/-- sign inlines expand_keys and sign_expanded, including both reductions. -/
def sign (seed msg : List U8) : List U8 :=
  let (s, pre) := secretExpand seed
  let pub := secretToPublic seed
  let r := hashModQ (pre ++ msg)
  let rs := leBytesOf 32 (edEncode (edPow edB r))
  let h := hashModQ (rs ++ pub ++ msg)
  rs ++ leBytesOf 32 ((r + (h * s) % n25519) % n25519)

/-- Successful point_decompress, expressed as the graph of compression. -/
def Decodes (bs : List U8) (P : EdPoint) : Prop :=
  edOnCurve P ∧ edEncode P = leNat bs

/-- verify decompresses both inputs and compares points without clearing the cofactor. -/
def Verify (key msg sig : List U8) : Prop :=
  key.length = 32 ∧ sig.length = 64 ∧
  ∃ A R, Decodes key A ∧ Decodes (sig.take 32) R ∧ leNat (sig.drop 32) < n25519 ∧
    edMul (edPow edB (leNat (sig.drop 32)))
      (edPow (edNeg A) (hashModQ (sig.take 32 ++ key ++ msg))) = R

theorem prune_eq (a : Nat) : prune a = edClamp a := by
  have h : 8 * (a % 2 ^ 254 / 8) < 2 ^ 254 := by omega
  have e : edClamp a = 2 ^ 254 ||| 8 * (a % 2 ^ 254 / 8) := by
    rw [edClamp, Nat.mul_comm]
    exact Nat.two_pow_add_eq_or_of_lt h 1
  rw [e, prune, Nat.or_comm, show 2 ^ 255 - 8 = 2 ^ 3 * (2 ^ 252 - 1) by decide]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_and,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, show (8 : Nat) = 2 ^ 3 by decide, Nat.testBit_two_pow_mul,
    Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i = 254
  · simp [hi]
  by_cases lo : 3 ≤ i
  · simp [lo, show i - 3 < 252 ↔ i < 254 by omega, show i - 3 + 3 = i by omega, Bool.and_comm]
  · simp [lo]

theorem scalar_eq (seed : List U8) : (secretExpand seed).1 = ed25519Scalar seed := by
  simp only [secretExpand, prune_eq, ed25519Scalar]

theorem public_eq (seed : List U8) : secretToPublic seed = ed25519PublicKey seed := by
  rw [secretToPublic, scalar_eq, ed25519PublicKey]

theorem sign_eq (seed msg : List U8) : sign seed msg = ed25519Sign seed msg := by
  simp only [sign, public_eq, secretExpand, prune_eq, hashModQ, ed25519Sign, ed25519Scalar]
  rw [Nat.add_mod_mod, Nat.add_comm, Nat.add_mod_mod]

/-- For any decoded key, even one of small order, comparing encodings
enforces exactly the decompression and point equality of verify. -/
theorem verify_iff {A : EdPoint} {key : List U8} (hl : key.length = 32)
    (ha : edOnCurve A) (he : edEncode A = leNat key) (msg sig : List U8) :
    Verify key msg sig ↔ ed25519Verifies A key msg sig := by
  let s := leNat (sig.drop 32)
  let k := hashModQ (sig.take 32 ++ key ++ msg)
  have hb := edOnCurve_pow edOnCurve_B s
  have hn := edOnCurve_pow (edOnCurve_neg A ha) k
  have hc := edMul_comm hb hn
  constructor
  · rintro ⟨_, hs, P, R, ⟨hp, ep⟩, ⟨_, er⟩, lt, eq⟩
    have := edEncode_inj hp ha (ep.trans he.symm)
    subst P
    exact ⟨hs, lt, er.symm.trans (congrArg edEncode (eq.symm.trans hc))⟩
  · rintro ⟨hs, lt, er⟩
    exact ⟨hl, hs, A, _, ⟨ha, he⟩, ⟨edOnCurve_mul hn hb, er.symm⟩, lt, hc⟩

end rind.spec.haclEd

namespace rind.spec

/-- Rind rejects the y coordinates of the eight multiples of its order-eight
generator at key import, including the alternate encodings of zero and one.
This is separate from HACL*'s cofactorless verify. -/
theorem smallOrderY_iff (y : Nat) :
    y ∈ edSmallOrderY ↔ y = p25519 ∨ y = p25519 + 1 ∨
      ∃ i : Fin 8, (edPow edT8 i.val).2.toNat = y := by
  have ys : (List.range 8).map (fun i => (edPow edT8 i).2.toNat) =
      [1, edT8.2.toNat, 0, p25519 - edT8.2.toNat, p25519 - 1,
       p25519 - edT8.2.toNat, 0, edT8.2.toNat] := by decide +kernel
  have h : (∃ i : Fin 8, (edPow edT8 i.val).2.toNat = y) ↔
      y ∈ (List.range 8).map (fun i => (edPow edT8 i).2.toNat) := by
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨i, e⟩ => ⟨i.val, i.isLt, e⟩, fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩⟩
  rw [h, ys]
  simp only [edSmallOrderY, List.mem_cons, List.not_mem_nil, or_false]
  change _ ↔ y = p25519 ∨ y = p25519 + 1 ∨ _
  unfold edT8 p25519
  norm_num
  tauto

end rind.spec
