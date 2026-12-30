-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.Bytes
public import Rind.N256Prime
public import Rind.RsaPssHacl
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section

/-!
# HACL*'s P-256 specification: ECDSA, ECDH and point encodings

This is a direct semantic transliteration of `specs/Spec.P256.fst` at
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.P256.fst,
and of the constants, `qinv`, and byte conversions of `specs/Spec.P256.PointOps.fst` beside it, at
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.P256.PointOps.fst.
The projective implementation details are erased at the specification boundary,
where HACL*'s point multiplication is the Mathlib group scalar multiplication.
HACL*'s spec hashes the message itself; this one takes the hash's integer `e`,
which HACL*'s `m_q` is mod `order`.
-/

namespace rind.spec.hacl

open rind.spec

/-- `prime`. -/
def prime : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- `order`. -/
def order : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- `b_coeff`; `a_coeff` is -3, as `nist.curve` fixes it. -/
def bCoeff : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- `g_x`. -/
def gX : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

/-- `g_y`. -/
def gY : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- HACL*'s constants are the ones `Rind.Spec.Nist` states its P-256 group over. -/
theorem constants_eq : prime = p256 ∧ order = n256 ∧ bCoeff = b256 ∧ p256G = some (gX, gY) := by
  simp only [prime, p256, order, n256, bCoeff, b256, p256G, gX, gY]; decide

/-- `qinv`, the inverse by Fermat's little theorem. -/
noncomputable def qinv (x : ZMod n256) : ZMod n256 := x ^ (n256 - 2)

theorem qinv_eq (x : ZMod n256) : qinv x = x⁻¹ := by
  have : Fact (Nat.Prime n256) := ⟨prime_n256⟩
  unfold qinv
  by_cases hx : x = 0
  · subst hx
    rw [inv_zero]
    exact zero_pow (by unfold n256; omega)
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show n256 - 2 + 1 = n256 - 1 by unfold n256; omega]
    exact ZMod.pow_card_sub_one_eq_one hx

abbrev Point := p256Curve.Point

noncomputable def basePoint : Point := Classical.choose (exists_fromM p256G p256OnCurve_G)

theorem basePoint_eq : nist.fromM basePoint = p256G := by
  exact Classical.choose_spec (exists_fromM p256G p256OnCurve_G)

noncomputable def pointMul (a : ZMod n256) (P : Point) : Point := a.val • P

noncomputable def pointMulG (a : ZMod n256) : Point := pointMul a basePoint

noncomputable def xCoord (P : Point) : Option Nat :=
  match P with
  | .zero => none
  | .some x _ _ => some x.val


theorem xCoord_fromM (P : Point) :
    xCoord P = match nist.fromM P with
      | none => none
      | some (x, _) => some x := by
  cases P <;> rfl

theorem fromM_pointMulG (k : Nat) (hk : k < n256) :
    nist.fromM (pointMulG (k : ZMod n256)) = nist.pow p256 p256G k := by
  simp only [pointMulG, pointMul, ZMod.val_natCast_of_lt hk]
  rw [← nist.pow_fromM basePoint k, basePoint_eq]

theorem xCoord_pointMulG (k : Nat) (hk : k < n256) :
    xCoord (pointMulG (k : ZMod n256)) =
      match nist.pow p256 p256G k with
      | none => none
      | some (x, _) => some x := by
  rw [xCoord_fromM, fromM_pointMulG k hk]


/-- HACL*'s `ecdsa_sign_msg_as_qelem`, with the already-hashed message integer. -/
noncomputable def ecdsaSign (d k e : Nat) : Option (Nat × Nat) :=
  if 0 < d ∧ d < n256 ∧ 0 < k ∧ k < n256 then
    match xCoord (pointMulG (k : ZMod n256)) with
    | none => none
    | some x =>
      let r := x % n256
      let s := qinv (k : ZMod n256) * ((e : ZMod n256) + (r : ZMod n256) * (d : ZMod n256))
      if r = 0 ∨ s.val = 0 then none else some (r, s.val)
  else none

/-- HACL*'s `ecdsa_verify_msg_as_qelem`, with the public key any group point:
HACL*'s `load_point` yields only finite ones, and rind refuses infinity when
parsing a key, so this is HACL*'s on every key either accepts. -/
noncomputable def ecdsaVerifies (Q : Point) (e r s : Nat) : Bool :=
  if 0 < r ∧ r < n256 ∧ 0 < s ∧ s < n256 then
    match xCoord (((qinv (s : ZMod n256) * (e : ZMod n256)).val) • basePoint +
      ((qinv (s : ZMod n256) * (r : ZMod n256)).val) • Q) with
    | none => false
    | some x => x % n256 == r
  else false

end rind.spec.hacl

namespace rind.spec.hacl

open rind.spec

/-- For a private key in [1, n), as `SigningKeyOf` holds of every loaded key,
HACL*'s signature is `Rind.Spec.Nist`'s for a nonce in [1, n) whose r and s are
nonzero: exactly what the P-256 signing proofs show of every signature rind
returns. -/
theorem ecdsaSign_some_iff (d k e r s : Nat) (hd : 0 < d) (hdn : d < n256) :
    ecdsaSign d k e = some (r, s) ↔
      0 < k ∧ k < n256 ∧ nist.ecdsaSign p256 n256 p256G d k e = some (r, s) ∧ r ≠ 0 ∧ s ≠ 0 := by
  unfold ecdsaSign
  by_cases hk : 0 < k ∧ k < n256
  · simp only [show 0 < d ∧ d < n256 ∧ 0 < k ∧ k < n256 from ⟨hd, hdn, hk.1, hk.2⟩]
    rw [xCoord_pointMulG k hk.2]
    simp only [nist.ecdsaSign, qinv_eq, true_and]
    cases hp : nist.pow p256 p256G k with
    | none => simp
    | some q =>
      obtain ⟨x, y⟩ := q
      dsimp only
      have hs : (k : ZMod n256)⁻¹ * ((e : ZMod n256) + ((x % n256 : Nat) : ZMod n256) * (d : ZMod n256)) =
          ((e + x % n256 * d : Nat) : ZMod n256) * (k : ZMod n256)⁻¹ := by
        push_cast; ring
      rw [hs]
      by_cases h0 : x % n256 = 0 ∨ (((e + x % n256 * d : Nat) : ZMod n256) * (k : ZMod n256)⁻¹).val = 0
      · simp only [h0, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨h1, hr, hs0⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact absurd h0 (not_or.mpr ⟨hr, hs0⟩)
      · simp only [h0, ↓reduceIte]
        rw [not_or] at h0
        constructor
        · intro h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, h0.1, h0.2⟩
        · rintro ⟨h1, -, -⟩; exact h1
  · simp only [show ¬ (0 < d ∧ d < n256 ∧ 0 < k ∧ k < n256) from
      fun h => hk ⟨h.2.2.1, h.2.2.2⟩, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2, -⟩; exact (hk ⟨h1, h2⟩).elim

theorem fromM_pointMul (P : Point) (a : Nat) :
    nist.fromM (a • P) = nist.pow p256 (nist.fromM P) a := by
  symm
  exact nist.pow_fromM P a

theorem fromM_verifyPoint (Q : Point) (e r s : Nat) :
    nist.fromM (((s : ZMod n256)⁻¹ * (e : ZMod n256)).val • basePoint +
      ((s : ZMod n256)⁻¹ * (r : ZMod n256)).val • Q) =
      nist.add p256
        (nist.pow p256 p256G ((s : ZMod n256)⁻¹ * (e : ZMod n256)).val)
        (nist.pow p256 (nist.fromM Q) ((s : ZMod n256)⁻¹ * (r : ZMod n256)).val) := by
  rw [← basePoint_eq, ← fromM_pointMul basePoint ((s : ZMod n256)⁻¹ * (e : ZMod n256)).val,
    ← fromM_pointMul Q ((s : ZMod n256)⁻¹ * (r : ZMod n256)).val,
    ← nist.fromM_add]

theorem ecdsaVerifies_eq (Q : Point) (e r s : Nat) :
    ecdsaVerifies Q e r s = true ↔
      nist.ecdsaVerifies p256 n256 p256G (nist.fromM Q) e r s := by
  simp only [ecdsaVerifies, nist.ecdsaVerifies, qinv_eq]
  by_cases h : 0 < r ∧ r < n256 ∧ 0 < s ∧ s < n256
  · simp only [h, true_and, and_self, ↓reduceIte]
    rw [xCoord_fromM, fromM_verifyPoint]
    rw [mul_comm (s : ZMod n256)⁻¹ (e : ZMod n256),
      mul_comm (s : ZMod n256)⁻¹ (r : ZMod n256)]
    cases hq : nist.add p256 (nist.pow p256 p256G ((e : ZMod n256) * (s : ZMod n256)⁻¹).val)
        (nist.pow p256 (nist.fromM Q) ((r : ZMod n256) * (s : ZMod n256)⁻¹).val) with
    | none => simp
    | some q => cases q with | mk x y => simp
  · simp only [h, ↓reduceIte]
    constructor
    · intro hf
      cases hf
    · rintro ⟨hr, hrn, hs, hsn, _⟩
      exact (h ⟨hr, hrn, hs, hsn⟩).elim

end rind.spec.hacl

/-! ## Points as bytes, `Spec.P256.PointOps`

Bytes are HACL*'s `uint8`, and `Rind.Hacl.RsaPss` holds the `Lib.Sequence`,
`Lib.ByteSequence` and `Lib.NatMod` definitions these use. Lengths that F*'s
types fix, as `lbytes 64`, are for the caller to keep. -/

namespace rind.spec.hacl

open rind.spec rind.hacl

/-- `aff_point`: coordinates, with (0, 0) for infinity. -/
abbrev AffPoint := Nat × Nat

/-- `fadd`, HACL*'s `+%`. -/
def fadd (x y : Nat) : Nat := (x + y) % prime

/-- `fmul`, HACL*'s `*%`. -/
def fmul (x y : Nat) : Nat := x * y % prime

local infixl:65 " +% " => fadd
local infixl:70 " *% " => fmul

/-- `a_coeff`, (-3) % prime. -/
def aCoeff : Nat := prime - 3

/-- `fsqrt`. -/
def fsqrt (a : Nat) : Nat := rind.hacl.powMod prime a ((prime + 1) / 4)

/-- `is_on_curve`. -/
def isOnCurve (p : AffPoint) : Bool :=
  let (x, y) := p
  y *% y == x *% x *% x +% aCoeff *% x +% bCoeff

/-- `aff_point_load`. -/
def affPointLoad (b : List (BitVec 8)) : Option AffPoint :=
  let pkX := natFromIntseqBe (sub b 0 32)
  let pkY := natFromIntseqBe (sub b 32 32)
  let isXValid := decide (pkX < prime)
  let isYValid := decide (pkY < prime)
  let isXyOnCurve := if isXValid && isYValid then isOnCurve (pkX, pkY) else false
  if isXyOnCurve then some (pkX, pkY) else none

open Classical in
/-- `to_proj_point`: the group's point with affine coordinates `p`, which
`load_point` only takes of a point on the curve. -/
noncomputable def toProjPoint (p : AffPoint) : Point :=
  if h : ∃ X : Point, nist.fromM X = some p then Classical.choose h else 0

/-- `load_point`. -/
noncomputable def loadPoint (b : List (BitVec 8)) : Option Point :=
  match affPointLoad b with
  | some p => some (toProjPoint p)
  | none => none

/-- `to_aff_point`: infinity's Z is 0, whose `finv` is 0, so it is (0, 0). -/
def toAffPoint : Point → AffPoint
  | .zero => (0, 0)
  | .some x y _ => (x.val, y.val)

/-- `aff_point_store`. -/
def affPointStore (p : AffPoint) : List (BitVec 8) :=
  let (px, py) := p
  natToIntseqBe 32 px ++ natToIntseqBe 32 py

/-- `point_store`. -/
def pointStore (p : Point) : List (BitVec 8) := affPointStore (toAffPoint p)

/-- `recover_y`. -/
def recoverY (x : Nat) (isOdd : Bool) : Option Nat :=
  let y2 := x *% x *% x +% aCoeff *% x +% bCoeff
  let y := fsqrt y2
  if y *% y ≠ y2 then none
  else
    let y := if (y % 2 == 1) ≠ isOdd then (prime - y) % prime else y
    some y

/-- `aff_point_decompress`. -/
def affPointDecompress (s : List (BitVec 8)) : Option AffPoint :=
  let s0 := index s 0
  if ¬ (s0 = 0x02 ∨ s0 = 0x03) then none
  else
    let x := natFromIntseqBe (sub s 1 32)
    let isXValid := decide (x < prime)
    let isYOdd := decide (s0 = 0x03)
    if ¬ isXValid then none
    else
      match recoverY x isYOdd with
      | some y => some (x, y)
      | none => none

/-! ## Keys and ECDH, `Spec.P256` -/

/-- `m_q` of `ecdsa_signature_agile` and `ecdsa_verification_agile`, the
integer ECDSA signs for the digest `hashM`. -/
def digestQ (hashM : List (BitVec 8)) : Nat := natFromIntseqBe (sub hashM 0 32) % order

/-- `secret_to_public`. -/
noncomputable def secretToPublic (privateKey : List (BitVec 8)) : Option (List (BitVec 8)) :=
  let sk := natFromIntseqBe privateKey
  let isSkValid := decide (0 < sk) && decide (sk < order)
  if isSkValid then
    let pk := pointMulG sk
    some (pointStore pk)
  else none

/-- `ecdh`: the whole shared point, whose first 32 bytes are the secret. -/
noncomputable def ecdh (theirPublicKey privateKey : List (BitVec 8)) : Option (List (BitVec 8)) :=
  let sk := natFromIntseqBe privateKey
  let isSkValid := decide (0 < sk) && decide (sk < order)
  match loadPoint theirPublicKey with
  | some pk => if isSkValid then some (pointStore (pointMul sk pk)) else none
  | none => none

/-- `validate_public_key`. -/
noncomputable def validatePublicKey (pk : List (BitVec 8)) : Bool := (loadPoint pk).isSome

/-- `pk_uncompressed_to_raw`. -/
def pkUncompressedToRaw (pk : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if index pk 0 ≠ 0x04 then none else some (sub pk 1 64)

/-- `pk_uncompressed_from_raw`. -/
def pkUncompressedFromRaw (pk : List (BitVec 8)) : List (BitVec 8) := create 1 (u8 0x04) ++ pk

/-- `pk_compressed_to_raw`. -/
def pkCompressedToRaw (pk : List (BitVec 8)) : Option (List (BitVec 8)) :=
  let pkX := sub pk 1 32
  match affPointDecompress pk with
  | some (_, y) => some (pkX ++ natToIntseqBe 32 y)
  | none => none

/-- `pk_compressed_from_raw`. -/
def pkCompressedFromRaw (pk : List (BitVec 8)) : List (BitVec 8) :=
  let pkX := sub pk 0 32
  let pkY := sub pk 32 32
  let isPkYOdd := natFromIntseqBe pkY % 2 == 1
  let pk0 := if isPkYOdd then u8 0x03 else u8 0x02
  create 1 pk0 ++ pkX

end rind.spec.hacl

namespace rind.spec.hacl

open Aeneas Aeneas.Std
open rind.spec rind.hacl

/-! ## HACL*'s bytes are `Rind.Spec.Nist`'s -/

/-- Rust's bytes as HACL*'s. -/
abbrev bytes (b : List U8) : List (BitVec 8) := b.map (·.bv)

theorem natFromIntseqBe_snoc (l : List (BitVec 8)) (x : BitVec 8) :
    natFromIntseqBe (l ++ [x]) = x.toNat + 256 * natFromIntseqBe l := by
  rw [natFromIntseqBe]
  simp [index, slice, List.getD_eq_getElem?_getD]

theorem natFromIntseqBe_bytes (b : List U8) : natFromIntseqBe (bytes b) = beNat b := by
  induction b using List.reverseRecOn with
  | nil => rw [natFromIntseqBe]; simp [beNat, leNat]
  | append_singleton l x ih =>
    rw [bytes, List.map_append, List.map_singleton, natFromIntseqBe_snoc, ih, beNat_append]
    have : beNat [x] = x.bv.toNat := by simp [beNat, leNat]
    rw [this, List.length_singleton]
    ring

theorem natFrom_natTo (k n : Nat) (h : n < 256 ^ k) : natFromIntseqBe (natToIntseqBe k n) = n := by
  induction k generalizing n with
  | zero => rw [natToIntseqBe, natFromIntseqBe]; simp_all
  | succ k ih =>
    rw [natToIntseqBe]
    simp only [create, List.replicate_one]
    rw [natFromIntseqBe_snoc, ih _ (by rw [pow_succ] at h; omega)]
    simp only [u8, BitVec.toNat_ofNat]
    omega

theorem natTo_natFrom (b : List (BitVec 8)) : natToIntseqBe b.length (natFromIntseqBe b) = b := by
  induction b using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, natToIntseqBe, natFromIntseqBe_snoc]
    have hx := x.isLt
    rw [show (x.toNat + 256 * natFromIntseqBe l) / 2 ^ 8 = natFromIntseqBe l by omega, ih]
    simp only [create, List.replicate_one, u8]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

/-- `sub` of Rust's bytes is a slice of them. -/
theorem sub_bytes (b : List U8) (i n : Nat) : sub (bytes b) i n = bytes (b.slice i (i + n)) := by
  simp [sub, slice, bytes, List.slice, List.map_take, List.map_drop]

/-- The bytes of `beNat b` are `b`. -/
theorem natToIntseqBe_beNat (b : List U8) (k : Nat) (h : b.length = k) :
    natToIntseqBe k (beNat b) = bytes b := by
  have := natTo_natFrom (bytes b)
  rwa [natFromIntseqBe_bytes, List.length_map, h] at this

/-! ## HACL*'s affine points are `Rind.Spec.Nist`'s -/

theorem curveRhs (x : Nat) :
    fadd (fadd (fmul (fmul x x) x) (fmul aCoeff x)) bCoeff = (x ^ 3 + (p256 - 3) * x + b256) % p256 := by
  obtain ⟨hp, -, hb, -⟩ := constants_eq
  simp only [fadd, fmul, aCoeff, hp, hb]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, pow_succ, pow_zero, one_mul]

theorem isOnCurve_iff {x y : Nat} (hx : x < p256) (hy : y < p256) :
    isOnCurve (x, y) = true ↔ p256OnCurve (some (x, y)) := by
  simp only [isOnCurve, curveRhs, beq_iff_eq, p256OnCurve, nist.OnCurve, hx, hy, true_and]
  rw [fmul, constants_eq.1, ← pow_two]

theorem affPointLoad_eq (b : List (BitVec 8)) :
    affPointLoad b =
      let P := (natFromIntseqBe (sub b 0 32), natFromIntseqBe (sub b 32 32))
      if p256OnCurve (some P) then some P else none := by
  simp only [affPointLoad, constants_eq.1]
  by_cases hx : natFromIntseqBe (sub b 0 32) < p256
  · by_cases hy : natFromIntseqBe (sub b 32 32) < p256
    · simp [hx, hy, isOnCurve_iff hx hy]
    · simp [hy, nist.OnCurve]
  · simp [hx, nist.OnCurve]

theorem fromM_toProjPoint {P : AffPoint} (h : p256OnCurve (some P)) :
    nist.fromM (toProjPoint P) = some P := by
  have he := exists_fromM (some P) h
  rw [toProjPoint, dite_eq_left he]
  exact Classical.choose_spec he

theorem fromM_injective {X Y : Point} (h : nist.fromM X = nist.fromM Y) : X = Y := by
  cases X <;> cases Y <;> simp [nist.fromM] at h ⊢
  exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩

theorem toAffPoint_eq (X : Point) : toAffPoint X = (nist.fromM X).getD (0, 0) := by
  cases X <;> rfl

/-- `load_point` is the group's point whose coordinates the bytes hold. -/
theorem loadPoint_eq_some {b : List (BitVec 8)} {X : Point} :
    loadPoint b = some X ↔ ∃ P, affPointLoad b = some P ∧ nist.fromM X = some P := by
  rw [loadPoint]
  cases h : affPointLoad b with
  | none => simp
  | some P =>
    have hP : p256OnCurve (some P) := by
      rw [affPointLoad_eq] at h
      dsimp only at h
      split at h
      · rename_i hc; cases h; exact hc
      · cases h
    simp only [Option.some.injEq, exists_eq_left']
    constructor
    · rintro rfl; exact fromM_toProjPoint hP
    · intro hX; exact fromM_injective ((fromM_toProjPoint hP).trans hX.symm)

theorem loadPoint_isSome (b : List (BitVec 8)) : (loadPoint b).isSome = (affPointLoad b).isSome := by
  rw [loadPoint]; cases affPointLoad b <;> rfl

/-! ## Decompression -/

theorem fsqrt_val (a : ZMod p256) : fsqrt a.val = (a ^ ((p256 + 1) / 4)).val := by
  rw [fsqrt, constants_eq.1, rsa.hacl_powMod _ _ _ (Fact.out : p256.Prime).one_lt]
  generalize (p256 + 1) / 4 = k
  rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_val, ZMod.cast_id', id]

theorem fmul_val (a b : ZMod p256) : fmul a.val b.val = (a * b).val := by
  rw [fmul, constants_eq.1, ZMod.val_mul]

theorem curveRhs_val {p : Nat} [Fact p.Prime] [Fact (3 < p)] (b : Nat) (x : ZMod p) :
    (x.val ^ 3 + (p - 3) * x.val + b) % p = (x ^ 3 - 3 * x + b).val := by
  rw [← ZMod.val_natCast]
  congr 1
  push_cast [Nat.cast_sub (nist.three_le (p := p))]
  rw [ZMod.natCast_self, ZMod.natCast_val, ZMod.cast_id', id]
  ring

theorem neg_val (y : ZMod p256) : (prime - y.val) % prime = (-y).val := by
  rw [constants_eq.1, ← ZMod.val_natCast, Nat.cast_sub y.val_lt.le, ZMod.natCast_self, ZMod.natCast_val,
    ZMod.cast_id', id, zero_sub]

/-- `recover_y` in the field: the root of the curve's right side with the
parity asked for, if it has a root. The root is a variable, since unifying
against its exponent runs Lean out of memory. -/
theorem recoverY_val {x rhs y : ZMod p256} (hr : rhs = x ^ 3 - 3 * x + b256)
    (hy : y = rhs ^ ((p256 + 1) / 4)) (odd : Bool) :
    recoverY x.val odd =
      if y ^ 2 = rhs then some (if (y.val % 2 == 1) = odd then y else -y).val else none := by
  have h : fadd (fadd (fmul (fmul x.val x.val) x.val) (fmul aCoeff x.val)) bCoeff = rhs.val :=
    (curveRhs _).trans ((curveRhs_val _ _).trans (by rw [hr]))
  simp only [recoverY, h]
  rw [fsqrt_val, ← hy, fmul_val, neg_val, ← pow_two]
  by_cases hs : y ^ 2 = rhs
  · by_cases ho : (y.val % 2 == 1) = odd <;> simp [hs, ho]
  · have : (y ^ 2).val ≠ rhs.val := fun h => hs (ZMod.val_injective _ h)
    simp [hs, this]

/-- `aff_point_decompress` in the field. -/
theorem affPointDecompress_eq (s : List (BitVec 8)) {x rhs y : ZMod p256}
    (hx : x = (natFromIntseqBe (sub s 1 32) : ZMod p256)) (hr : rhs = x ^ 3 - 3 * x + b256)
    (hy : y = rhs ^ ((p256 + 1) / 4)) :
    affPointDecompress s =
      if ((index s 0 = 2 ∨ index s 0 = 3) ∧ natFromIntseqBe (sub s 1 32) < p256) ∧ y ^ 2 = rhs then
        some (x.val, (if y.val % 2 = (index s 0).toNat % 2 then y else -y).val)
      else none := by
  rw [affPointDecompress]
  by_cases ht : index s 0 = 2 ∨ index s 0 = 3
  · by_cases hl : natFromIntseqBe (sub s 1 32) < p256
    · have hv : natFromIntseqBe (sub s 1 32) = x.val := by rw [hx, ZMod.val_cast_of_lt hl]
      have hp : ((y.val % 2 == 1) = decide (index s 0 = 3)) ↔ y.val % 2 = (index s 0).toNat % 2 := by
        rcases ht with h | h <;> rw [h] <;> simp
      simp only [ht, hl, constants_eq.1, not_true_eq_false, decide_true, true_and, ↓reduceIte]
      rw [hv, recoverY_val hr hy]
      by_cases hs : y ^ 2 = rhs
      · simp only [hs, ↓reduceIte, if_congr hp rfl rfl]
      · simp only [hs, ↓reduceIte]
    · simp only [ht, hl, constants_eq.1, not_true_eq_false, decide_false, Bool.false_eq_true,
        not_false_eq_true, and_false, false_and, ↓reduceIte]
  · simp only [ht, not_false_eq_true, false_and, ↓reduceIte]

/-- What `aff_point_decompress` gives is a point of the curve, with the x it
read. -/
theorem affPointDecompress_some {s : List (BitVec 8)} {P : AffPoint}
    (h : affPointDecompress s = some P) :
    p256OnCurve (some P) ∧ P.1 = natFromIntseqBe (sub s 1 32) := by
  obtain ⟨x, hx⟩ : ∃ x : ZMod p256, x = (natFromIntseqBe (sub s 1 32) : ZMod p256) := ⟨_, rfl⟩
  obtain ⟨rhs, hr⟩ : ∃ rhs, rhs = x ^ 3 - 3 * x + b256 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = rhs ^ ((p256 + 1) / 4) := ⟨_, rfl⟩
  rw [affPointDecompress_eq s hx hr hy] at h
  split at h
  swap
  · cases h
  rename_i hc
  cases h
  refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩, by rw [hx, ZMod.val_cast_of_lt hc.1.2]⟩
  rw [curveRhs_val, ← hr, ← hc.2, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_val, ZMod.cast_id', id]
  split <;> simp only [neg_sq]

/-- `pk_compressed_to_raw`, then `aff_point_load`: the point
`aff_point_decompress` gives. -/
theorem compressed_load (s : List U8) (hs : s.length = 33) :
    (pkCompressedToRaw (bytes s)).bind affPointLoad = affPointDecompress (bytes s) := by
  rw [pkCompressedToRaw]
  rcases h : affPointDecompress (bytes s) with _ | ⟨x, y⟩
  · rfl
  obtain ⟨hc, hx⟩ := affPointDecompress_some h
  have hl : (sub (bytes s) 1 32).length = 32 := by simp [sub, slice, hs]
  have h1 : sub (sub (bytes s) 1 32 ++ natToIntseqBe 32 y) 0 32 = sub (bytes s) 1 32 := by
    rw [sub, slice, List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have h2 : sub (sub (bytes s) 1 32 ++ natToIntseqBe 32 y) 32 32 = natToIntseqBe 32 y := by
    have := rsa.hacl_natToIntseqBe_length 32 y
    rw [sub, slice, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
    simp [this]
  have hy : natFromIntseqBe (natToIntseqBe 32 y) = y :=
    natFrom_natTo 32 y (lt_trans hc.2.1 (by simp [p256]))
  simp only [Option.bind_some]
  rw [affPointLoad_eq, h1, h2, hy, ← hx]
  simp only [hc, ↓reduceIte]

/-- `pk_uncompressed_to_raw`, then `aff_point_load`: the coordinates after the
tag, if the tag is 4 and they are a point of the curve. -/
theorem uncompressed_load (b : List U8) :
    (pkUncompressedToRaw (bytes b)).bind affPointLoad =
      let P := (beNat (b.slice 1 33), beNat (b.slice 33 65))
      if index (bytes b) 0 = 4 ∧ p256OnCurve (some P) then some P else none := by
  rw [pkUncompressedToRaw]
  by_cases h4 : index (bytes b) 0 = 4
  · have h1 : sub (sub (bytes b) 1 64) 0 32 = bytes (b.slice 1 33) := by
      simp [sub, slice, List.slice, List.map_take, List.take_take]
    have h2 : sub (sub (bytes b) 1 64) 32 32 = bytes (b.slice 33 65) := by
      simp [sub, slice, List.slice, List.map_take, List.map_drop, List.drop_take,
        List.take_take]
    simp only [h4, ne_eq, not_true_eq_false, ↓reduceIte, Option.bind_some, true_and]
    rw [affPointLoad_eq, h1, h2, natFromIntseqBe_bytes, natFromIntseqBe_bytes]
  · simp only [h4, ne_eq, not_false_eq_true, ↓reduceIte, Option.bind_none, false_and]

/-! ## Key pairs and ECDH -/

theorem pointStore_eq (X : Point) :
    pointStore X = affPointStore ((nist.fromM X).getD (0, 0)) := by
  rw [pointStore, toAffPoint_eq]

/-- `secret_to_public`: the point `sk`·G, for `sk` in [1, n). -/
theorem secretToPublic_eq (sk : List U8) :
    secretToPublic (bytes sk) =
      if 0 < beNat sk ∧ beNat sk < n256 then
        some (affPointStore ((p256Pow p256G (beNat sk)).getD (0, 0)))
      else none := by
  simp only [secretToPublic, natFromIntseqBe_bytes, constants_eq.2.1, ← Bool.decide_and, decide_eq_true_eq]
  split
  · rename_i h; rw [pointStore_eq, fromM_pointMulG _ h.2]
  · rfl

/-- `ecdh`: the point `sk` times the peer's, for `sk` in [1, n). -/
theorem ecdh_eq (raw : List (BitVec 8)) (sk : List U8) :
    ecdh raw (bytes sk) =
      if 0 < beNat sk ∧ beNat sk < n256 then
        (affPointLoad raw).map fun P => affPointStore ((p256Pow (some P) (beNat sk)).getD (0, 0))
      else none := by
  simp only [ecdh, natFromIntseqBe_bytes, constants_eq.2.1, ← Bool.decide_and, decide_eq_true_eq]
  cases h : loadPoint raw with
  | none =>
    have : affPointLoad raw = none := by
      have := loadPoint_isSome raw
      rw [h] at this
      simpa using this.symm
    simp [this]
  | some X =>
    obtain ⟨P, hP, hX⟩ := loadPoint_eq_some.mp h
    dsimp only
    split
    · rename_i hsk
      rw [hP, Option.map_some, pointStore_eq, pointMul, ZMod.val_natCast_of_lt hsk.2, fromM_pointMul, hX]
    · rfl

end rind.spec.hacl
