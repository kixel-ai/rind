-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.RsaPssHacl
public import Rind.X25519Ladder
import Proofs.Curve25519.Basic
@[expose] public section

/-!
# HACL*'s X25519 specification

HACL*'s `specs/Spec.Curve25519.fst` at f557259007db9933442dde10aa995c1b00bd3446,
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Curve25519.fst,
transliterated with `nat_from_bytes_le` and `nat_to_bytes_le` from the same
commit's `lib/Lib.ByteSequence.fst`. The other `Lib` definitions are
`Rind.Hacl.RsaPss`'s.

`elem` is `Nat`, whose bound F*'s refinement states. `uint64` is `BitVec 64`.
F*'s `%` of a negative `int` is Lean's `Int.emod`. The length 32 that F*'s types
fix is for the caller to keep. `decodeScalar` is left out: `scalarmult` does
not call it, since its ladder reads only the bits clamping leaves alone.

`scalarmult_eq` proves it HOL Light's `rfcx25519`, the X25519 that `Rind.Spec`
states, so the two audited specs agree on every scalar and coordinate.
-/

namespace rind.hacl.curve25519

open rind.hacl

/-! ## Byte strings, `Lib.ByteSequence` -/

/-- `nat_from_intseq_le_` over `U8`: the first byte plus `pow2 8` times the
number the others encode. -/
def natFromBytesLe : List (BitVec 8) → Nat
  | [] => 0
  | b :: tt => b.toNat + 2 ^ 8 * natFromBytesLe tt

/-- `nat_to_intseq_le_ len n` over `U8`, for `n < pow2 (8 * len)`. -/
def natToBytesLe : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | len + 1, n => u8 (n % 2 ^ 8) :: natToBytesLe len (n / 2 ^ 8)

/-! ## The field -/

/-- `prime`. -/
def prime : Nat := 2 ^ 255 - 19

/-- `fadd`. -/
def fadd (x y : Nat) : Nat := (x + y) % prime

/-- `fsub`. -/
def fsub (x y : Nat) : Nat := (((x : Int) - y) % prime).toNat

/-- `fmul`. -/
def fmul (x y : Nat) : Nat := x * y % prime

/-- `fpow`. -/
def fpow (x b : Nat) : Nat := powMod prime x b

/-- `finv`. -/
def finv (x : Nat) : Nat := fpow x (prime - 2)

local infixl:65 " +% " => fadd
local infixl:65 " -% " => fsub
local infixl:70 " *% " => fmul

/-- `proj_point`. -/
abbrev ProjPoint := Nat × Nat

/-! ## The ladder -/

/-- `ith_bit`. -/
def ithBit (k : List (BitVec 8)) (i : Nat) : BitVec 64 :=
  let q := i / 8
  let r := i % 8
  ((index k q >>> r) &&& u8 1).setWidth 64

/-- `decodePoint`. -/
def decodePoint (u : List (BitVec 8)) : Nat := natFromBytesLe u % 2 ^ 255 % prime

/-- `encodePoint`. -/
def encodePoint (p : ProjPoint) : List (BitVec 8) :=
  let (x, z) := p
  let p := x *% finv z
  natToBytesLe 32 p

/-- `add_and_double`. -/
def addAndDouble (q nq nqp1 : ProjPoint) : ProjPoint × ProjPoint :=
  let (x_1, _z_1) := q
  let (x_2, z_2) := nq
  let (x_3, z_3) := nqp1
  let a := x_2 +% z_2
  let b := x_2 -% z_2
  let c := x_3 +% z_3
  let d := x_3 -% z_3
  let da := d *% a
  let cb := c *% b
  let x_3 := da +% cb
  let z_3 := da -% cb
  let aa := a *% a
  let bb := b *% b
  let x_3 := x_3 *% x_3
  let z_3 := z_3 *% z_3
  let e := aa -% bb
  let e121665 := e *% 121665
  let aa_e121665 := e121665 +% aa
  let x_2 := aa *% bb
  let z_2 := e *% aa_e121665
  let z_3 := z_3 *% x_1
  ((x_2, z_2), (x_3, z_3))

/-- `double`. -/
def double (nq : ProjPoint) : ProjPoint :=
  let (x_2, z_2) := nq
  let a := x_2 +% z_2
  let b := x_2 -% z_2
  let aa := a *% a
  let bb := b *% b
  let e := aa -% bb
  let e121665 := e *% 121665
  let aa_e121665 := e121665 +% aa
  let x_2 := aa *% bb
  let z_2 := e *% aa_e121665
  (x_2, z_2)

/-- `cswap2`. -/
def cswap2 (sw : BitVec 64) (nq nqp1 : ProjPoint) : ProjPoint × ProjPoint :=
  if sw.toNat = 1 then (nqp1, nq) else (nq, nqp1)

/-- `ladder_step`. -/
def ladderStep (k : List (BitVec 8)) (q : ProjPoint) (i : Nat)
    (s : ProjPoint × ProjPoint × BitVec 64) : ProjPoint × ProjPoint × BitVec 64 :=
  let (nq, nqp1, swap) := s
  let bit := ithBit k (253 - i)
  let sw := swap ^^^ bit
  let (nq, nqp1) := cswap2 sw nq nqp1
  let (nq, nqp1) := addAndDouble q nq nqp1
  (nq, nqp1, bit)

/-- `montgomery_ladder`, whose `repeati` is `repeat_gen` at a constant type. -/
def montgomeryLadder (init : Nat) (k : List (BitVec 8)) : ProjPoint :=
  let q := (init, 1)
  let nq := (1, 0)
  let nqp1 := (init, 1)
  -- bit 255 is 0 and bit 254 is 1
  let (nq, nqp1) := cswap2 1 nq nqp1
  let (nq, nqp1) := addAndDouble q nq nqp1
  let swap : BitVec 64 := 1
  -- bits 253-3 depend on scalar
  let (nq, nqp1, swap) := repeatGen 251 (ladderStep k q) (nq, nqp1, swap)
  let (nq, _nqp1) := cswap2 swap nq nqp1
  -- bits 2-0 are 0
  let nq := double nq
  let nq := double nq
  let nq := double nq
  nq

/-- `scalarmult`. -/
def scalarmult (k u : List (BitVec 8)) : List (BitVec 8) :=
  let u := decodePoint u
  let res := montgomeryLadder u k
  encodePoint res

/-- `basepoint_list`. -/
def basepoint : List (BitVec 8) :=
  [9, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0]

/-- `secret_to_public`. -/
def secretToPublic (kpriv : List (BitVec 8)) : List (BitVec 8) := scalarmult kpriv basepoint

/-! ## It is RFC 7748's ladder -/

open MontgomeryModel

local notation "F" => ZMod curve25519.p

theorem prime_eq : prime = curve25519.p := by
  rw [← spec.hol.p_25519_eq]; norm_num [prime, spec.hol.p_25519]

theorem cast_mod (a : Nat) : ((a % prime : Nat) : F) = a := by
  rw [prime_eq, ZMod.natCast_mod]

theorem cast_fadd (x y : Nat) : ((x +% y : Nat) : F) = x + y := by
  rw [fadd, cast_mod, Nat.cast_add]

theorem cast_fmul (x y : Nat) : ((x *% y : Nat) : F) = x * y := by
  rw [fmul, cast_mod, Nat.cast_mul]

theorem cast_fsub (x y : Nat) : ((x -% y : Nat) : F) = x - y := by
  have h : (0 : Int) ≤ ((x : Int) - y) % prime := Int.emod_nonneg _ (by norm_num [prime])
  rw [fsub, ← Int.cast_natCast, Int.toNat_of_nonneg h, prime_eq, ZMod.intCast_mod, Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast]

theorem cast_finv (x : Nat) : ((finv x : Nat) : F) = (x : F)⁻¹ := by
  have hp : 1 < prime := by norm_num [prime]
  rw [finv, fpow, spec.rsa.hacl_powMod _ _ _ hp, cast_mod, Nat.cast_pow]
  by_cases hx : (x : F) = 0
  · rw [hx, inv_zero]; exact zero_pow (by norm_num [prime])
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show prime - 2 + 1 = curve25519.p - 1 by rw [← prime_eq]; norm_num [prime]]
    exact ZMod.pow_card_sub_one_eq_one hx

/-- A pair as the projective point BAIF's ladder computes with. -/
def toXZ (P : ProjPoint) : XZ F := ⟨P.1, P.2⟩

theorem toXZ_double (P : ProjPoint) : toXZ (double P) = XZ.dbl 121665 (toXZ P) := by
  obtain ⟨X, Z⟩ := P
  simp only [double, toXZ, XZ.dbl, cast_fadd, cast_fsub, cast_fmul]
  ext <;> push_cast <;> ring

theorem toXZ_addAndDouble (q nq nqp1 : ProjPoint) :
    toXZ (addAndDouble q nq nqp1).1 = XZ.dbl 121665 (toXZ nq) ∧
      toXZ (addAndDouble q nq nqp1).2 = XZ.add (toXZ nq) (toXZ nqp1) (q.1 : F) := by
  obtain ⟨x1, z1⟩ := q
  obtain ⟨x2, z2⟩ := nq
  obtain ⟨x3, z3⟩ := nqp1
  constructor <;> simp only [addAndDouble, toXZ, XZ.dbl, XZ.add, cast_fadd, cast_fsub, cast_fmul] <;>
    ext <;> push_cast <;> ring

/-- A swap word, 0 or 1. -/
def word (b : Bool) : BitVec 64 := if b then 1 else 0

theorem word_xor (a b : Bool) : word a ^^^ word b = word (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem toXZ_cswap2 (b : Bool) (P Q : ProjPoint) :
    (toXZ (cswap2 (word b) P Q).1, toXZ (cswap2 (word b) P Q).2) = XZ.cswap b (toXZ P) (toXZ Q) := by
  cases b <;> simp [cswap2, word, XZ.cswap]

/-- `ith_bit` is a bit of the number the bytes encode. -/
theorem ithBit_eq (k : List (BitVec 8)) (i : Nat) :
    ithBit k i = word ((natFromBytesLe k).testBit i) := by
  have hb : (natFromBytesLe k).testBit i = (index k (i / 8)).toNat.testBit (i % 8) := by
    induction k generalizing i with
    | nil => simp [natFromBytesLe, index]
    | cons b k ih =>
      rw [natFromBytesLe, Nat.add_comm, Nat.testBit_two_pow_mul_add _ b.isLt]
      split
      · rename_i h
        rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
      · rename_i h
        rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]; rfl
  rw [hb, ithBit]
  generalize index k (i / 8) = b
  have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize i % 8 = r at hr
  simp only [u8]
  revert b r
  decide

/-- A ladder state with the swap word as the bit it holds. -/
def Holds (s : ProjPoint × ProjPoint × BitVec 64) (t : XZ.LadderState F) : Prop :=
  toXZ s.1 = t.R₀ ∧ toXZ s.2.1 = t.R₁ ∧ s.2.2 = word t.swap

theorem holds_ladderStep (k : List (BitVec 8)) (q : ProjPoint) (i : Nat)
    {s : ProjPoint × ProjPoint × BitVec 64} {t : XZ.LadderState F} (h : Holds s t) :
    Holds (ladderStep k q i s)
      (XZ.ladderStep 121665 (q.1 : F) t ((natFromBytesLe k).testBit (253 - i))) := by
  obtain ⟨nq, nqp1, sw⟩ := s
  obtain ⟨R₀, R₁, swap⟩ := t
  obtain ⟨h0, h1, h2⟩ := h
  dsimp only at h0 h1 h2
  subst h0 h1 h2
  simp only [ladderStep, ithBit_eq, word_xor, XZ.ladderStep, Holds]
  have hs := toXZ_cswap2 (swap ^^ (natFromBytesLe k).testBit (253 - i)) nq nqp1
  have ha := toXZ_addAndDouble q
    (cswap2 (word (swap ^^ (natFromBytesLe k).testBit (253 - i))) nq nqp1).1
    (cswap2 (word (swap ^^ (natFromBytesLe k).testBit (253 - i))) nq nqp1).2
  rw [← hs]
  exact ⟨ha.1, ha.2, trivial⟩

/-- `n` steps from bit 253 are RFC 7748's loop over those bits of any scalar
that agrees with the bytes there. -/
theorem holds_loop (k : List (BitVec 8)) (q : ProjPoint) (K : Nat)
    (hK : ∀ i, 3 ≤ i → i < 254 → K.testBit i = (natFromBytesLe k).testBit i)
    (s : ProjPoint × ProjPoint × BitVec 64) (t : XZ.LadderState F) (h : Holds s t) :
    ∀ n ≤ 251, ∃ t', Holds (repeatGen n (ladderStep k q) s) t' ∧
      XZ.ladderLoop 121665 (q.1 : F) K 254 t = XZ.ladderLoop 121665 (q.1 : F) K (254 - n) t'
  | 0, _ => ⟨t, h, rfl⟩
  | n + 1, hn => by
    obtain ⟨t', ht, hl⟩ := holds_loop k q K hK s t h n (by omega)
    refine ⟨_, holds_ladderStep k q n ht, ?_⟩
    rw [hl, show 254 - n = (253 - n) + 1 by omega, XZ.ladderLoop, hK _ (by omega) (by omega),
      show 254 - (n + 1) = 253 - n by omega]

/-- The bits of a clamped scalar. -/
theorem clamp_bits (K : Nat) :
    (curve25519.clamp K).testBit 254 = true ∧
      (∀ i < 3, (curve25519.clamp K).testBit i = false) ∧
      ∀ i, 3 ≤ i → i < 254 → (curve25519.clamp K).testBit i = K.testBit i := by
  have h : curve25519.clamp K = 2 ^ 3 * (2 ^ 251 + K / 2 ^ 3 % 2 ^ 251) + 0 := by
    rw [spec.hol.clamp_eq]; omega
  have hlt : K / 2 ^ 3 % 2 ^ 251 < 2 ^ 251 := Nat.mod_lt _ (by positivity)
  rw [h]
  refine ⟨?_, fun i hi => ?_, fun i h3 hi => ?_⟩
  · rw [Nat.testBit_two_pow_mul_add _ (by norm_num), ite_eq_right (by norm_num), Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow hlt]; rfl
  · rw [Nat.testBit_two_pow_mul_add _ (by norm_num), ite_eq_left hi, Nat.zero_testBit]
  · rw [Nat.testBit_two_pow_mul_add _ (by norm_num), ite_eq_right (by omega),
      Nat.testBit_two_pow_add_gt (by omega), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [show i - 3 < 251 by omega, decide_true, Bool.true_and]
    congr 1; omega

/-- `montgomery_ladder` ends on the projective point of RFC 7748's ladder over
the clamped scalar. -/
theorem toXZ_montgomeryLadder (u : Nat) (k : List (BitVec 8)) :
    toXZ (montgomeryLadder u k) =
      XZ.ladderXZ 121665 255 (curve25519.clamp (natFromBytesLe k)) (u : F) := by
  obtain ⟨h254, hlow, hmid⟩ := clamp_bits (natFromBytesLe k)
  generalize curve25519.clamp (natFromBytesLe k) = K at *
  have h0 : Holds ((addAndDouble (u, 1) (u, 1) (1, 0)).1, (addAndDouble (u, 1) (u, 1) (1, 0)).2, 1)
      (XZ.ladderStep 121665 (u : F) ⟨⟨1, 0⟩, ⟨u, 1⟩, false⟩ true) := by
    obtain ⟨h1, h2⟩ := toXZ_addAndDouble (u, 1) (u, 1) (1, 0)
    refine ⟨h1.trans ?_, h2.trans ?_, rfl⟩ <;> simp [XZ.ladderStep, XZ.cswap, toXZ]
  obtain ⟨t, ⟨ht0, ht1, ht⟩, hl⟩ := holds_loop k (u, 1) K hmid _ _ h0 251 le_rfl
  have hc : cswap2 1 (1, 0) (u, 1) = ((u, 1), (1, 0)) := by simp [cswap2]
  -- Hide the 251 steps, which Lean would otherwise unfold.
  delta montgomeryLadder
  generalize repeatGen (β := ProjPoint × ProjPoint × BitVec 64) 251 = loop at ht0 ht1 ht ⊢
  simp only [hc]
  generalize loop _ _ = S at ht0 ht1 ht ⊢
  obtain ⟨nq, nqp1, sw⟩ := S
  dsimp only at ht0 ht1 ht ⊢
  subst ht
  have hs : toXZ (cswap2 (word t.swap) nq nqp1).1 = (XZ.cswap t.swap (toXZ nq) (toXZ nqp1)).1 :=
    congrArg Prod.fst (toXZ_cswap2 t.swap nq nqp1)
  rw [toXZ_double, toXZ_double, toXZ_double, hs, ht0, ht1]
  have h255 : XZ.ladderLoop 121665 (u : F) K 255 ⟨⟨1, 0⟩, ⟨u, 1⟩, false⟩ =
      XZ.ladderLoop 121665 (u : F) K 3 t := by
    rw [show (255 : Nat) = 254 + 1 from rfl, XZ.ladderLoop, h254]
    exact hl
  rw [XZ.ladderXZ, h255]
  simp only [XZ.ladderLoop, hlow 2 (by decide), hlow 1 (by decide), hlow 0 (by decide), XZ.ladderStep,
    Bool.xor_false, XZ.cswap, Bool.false_eq_true, ↓reduceIte]

/-- HACL*'s X25519 is HOL Light's `rfcx25519`, on the numbers the bytes encode. -/
theorem scalarmult_eq (k u : List (BitVec 8)) :
    scalarmult k u = natToBytesLe 32 (spec.rfcx25519 (natFromBytesLe k) (natFromBytesLe u)) := by
  have hx := toXZ_montgomeryLadder (decodePoint u) k
  have hu : ((decodePoint u : Nat) : F) = ((natFromBytesLe u % 2 ^ 255 : Nat) : F) := cast_mod _
  rw [hu] at hx
  rw [spec.rfcx25519_eq_ladder, MontgomeryModel.ladder, curve25519.montgomery_a24_eq, XZ.ladder, ← hx]
  rw [scalarmult]
  generalize montgomeryLadder (decodePoint u) k = P
  obtain ⟨X, Z⟩ := P
  simp only [encodePoint, toXZ, XZ.toU, curve25519.encodeU]
  congr 1
  have hlt : X *% finv Z < curve25519.p := by
    rw [← prime_eq]; exact Nat.mod_lt _ (by norm_num [prime])
  rw [← ZMod.val_cast_of_lt hlt, cast_fmul, cast_finv, div_eq_mul_inv]

theorem natFromBytesLe_basepoint : natFromBytesLe basepoint = 9 := by decide

theorem secretToPublic_eq (k : List (BitVec 8)) :
    secretToPublic k = natToBytesLe 32 (spec.rfcx25519 (natFromBytesLe k) 9) := by
  rw [secretToPublic, scalarmult_eq, natFromBytesLe_basepoint]

end rind.hacl.curve25519
