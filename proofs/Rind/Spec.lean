module
public import Rind.Exec.Nist
public import Rind.ExecBytes
public import Rind.Exec.ChaCha
public import Aeneas
public import Rind.HolX25519
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic
open Aeneas Aeneas.Std
@[expose] public section

/-!
# What rind computes

The functional spec the proofs state rind's results against: how bytes and
limbs encode numbers, RFC 7748's X25519, the NIST curves' group law as HOL
Light defines it for s2n-bignum's theorems, and ChaCha20, QUIC header protection,
Poly1305, ChaCha20-Poly1305, and XChaCha20-Poly1305, transliterated from their
RFCs and draft-irtf-cfrg-xchacha-03.
-/

namespace rind.spec

/-- The number that little-endian bytes encode. -/
def leNat (bytes : List U8) : Nat :=
  Nat.ofDigits 256 (bytes.map (·.val))

/-- The number that big-endian bytes encode. -/
def beNat (bytes : List U8) : Nat :=
  leNat bytes.reverse

/-- The number that little-endian 64-bit limbs encode: HOL Light's
`bignum_from_memory`. -/
def wordsNat (words : List U64) : Nat :=
  Nat.ofDigits (2 ^ 64) (words.map (·.val))

/-- The number that little-endian 32-bit words encode, as a 32-bit target
reads a run of them. -/
def words32Nat (words : List U32) : Nat :=
  Nat.ofDigits (2 ^ 32) (words.map (·.val))

/-- HOL Light's `bytes(p,4*num)` on a little-endian slice of 64-bit words:
its first `num` 32-bit limbs, as a 32-bit target reads them. -/
def readLimbs (v : List U64) (num : Nat) : Nat :=
  Nat.ofDigits (2 ^ 32) (v.flatMap fun w => [w.val % 2 ^ 32, w.val / 2 ^ 32]) % 2 ^ (32 * num)

/-- The two coordinates at `xy` as HOL Light's `bignum_pair_from_memory (xy,4)`
reads them. -/
def pairNat (xy : List U64) : Nat × Nat :=
  (wordsNat (xy.take 4), wordsNat ((xy.drop 4).take 4))

/-- RFC 7748 §5 X25519 on the little-endian values of the scalar and
u-coordinate: HOL Light's `rfcx25519`, which clamps the scalar, clears bit 255
of the coordinate, runs the x-only Montgomery ladder over the clamped scalar
from `(u, 1)`, and returns `X / Z` modulo `p_25519`, or zero when `Z` is.
`ZMod`'s inverse stands in for `inverse_mod`'s choice so that this computes;
`rind.spec.hol.rfcx25519_eq` proves the two equal, and
`rind.spec.rfcx25519_eq_ladder` proves this RFC 7748's ladder with
conditional swaps. -/
def rfcx25519 (k u : Nat) : Nat :=
  let P := (hol.x25519_ladder (2 ^ 254 + (k % 2 ^ 254 - k % 8)) (((u % 2 ^ 255 : Nat) : Int), 1)).1
  ((P.1 : ZMod hol.p_25519) * (P.2 : ZMod hol.p_25519)⁻¹).val

/-! ## The NIST curves' group law

HOL Light defines each NIST prime curve's group as `weierstrass_group
(integer_mod_ring p, ring_neg (integer_mod_ring p) (&3), &b)`: the points of
y² = x³ - 3x + b over the integers mod p. This transliterates that group law
once, over the prime `p` and constant `b`. -/

namespace nist

/-- `ring_inv (integer_mod_ring p)`: the number below `p` that `a` times is 1
mod `p`, if `a` is a field element with one, and otherwise 0,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/Library/ringtheory.ml#L1970 -/
noncomputable def inv (p a : Nat) : Nat :=
  haveI := Classical.propDecidable
  if h : a < p ∧ ∃ x, x < p ∧ a * x % p = 1 then Classical.choose h.2 else 0

/-- `weierstrass_add` on the curve, with `ring_div` as the product with
`inv`, `ring_of_num` 2 and 3 as themselves, and `a` as `p - 3`. It never reads
`b`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/weierstrass.ml#L33 -/
noncomputable def add (p : Nat) : Point → Point → Point
  | none, q => q
  | P, none => P
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      if y1 = y2 ∧ y1 ≠ 0 then
        let m := (3 * (x1 ^ 2 % p) % p + (p - 3)) % p * inv p (2 * y1 % p) % p
        let x3 := sub p (m ^ 2 % p) (2 * x1 % p)
        let y3 := sub p (m * sub p x1 x3 % p) y1
        some (x3, y3)
      else none
    else
      let m := sub p y2 y1 * inv p (sub p x2 x1) % p
      let x3 := sub p (m ^ 2 % p) ((x1 + x2) % p)
      let y3 := sub p (m * sub p x1 x3 % p) y1
      some (x3, y3)

/-- `group_pow` on the group, the point `P` multiplied by `n`: `group_pow`'s
definition, `P` times the multiple below,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/Library/grouptheory.ml#L376 -/
noncomputable def pow (p : Nat) (P : Point) : Nat → Point
  | 0 => none
  | n + 1 => add p P (pow p P n)

/-- `weierstrass_neg` on the curve, which `WEIERSTRASS_GROUP` shows is
`group_inv`: y negated mod p. -/
def neg (p : Nat) : Point → Point
  | none => none
  | some (x, y) => some (x, (p - y % p) % p)

/-- FIPS 186-5 section 6.4.1's ECDSA signature `(r, s)` on the curve over
`p` whose generator `G` has order `n`, under private key `d`, with
per-message secret `k`, of the hash's integer `e`: r is the x-coordinate of
kG mod n, and s is (e + rd)/k mod n. A rind signature is this for the first
`k` whose `r` and `s` are both nonzero. -/
noncomputable def ecdsaSign (p n : Nat) (G : Point) (d k e : Nat) : Option (Nat × Nat) :=
  match pow p G k with
  | some (x, _) => some (x % n, (((e + x % n * d : Nat) : ZMod n) * (k : ZMod n)⁻¹).val)
  | none => none

/-- FIPS 186-5 section 6.4.2's ECDSA verification of `(r, s)` over the hash's
integer `e` under the public key `Q`, on the curve over `p` whose generator
`G` has order `n`: r and s are in [1, n), and u₁G + u₂Q, for u₁ = e/s and
u₂ = r/s mod n, is a finite point whose x-coordinate mod n is r. -/
def ecdsaVerifies (p n : Nat) (G Q : Point) (e r s : Nat) : Prop :=
  0 < r ∧ r < n ∧ 0 < s ∧ s < n ∧
    match add p (pow p G (((e : ZMod n) * (s : ZMod n)⁻¹).val))
        (pow p Q (((r : ZMod n) * (s : ZMod n)⁻¹).val)) with
    | some (x, _) => x % n = r
    | none => False

end nist

/-- `ring_sub (integer_mod_ring p_256)`. -/
abbrev p256Sub : Nat → Nat → Nat := nist.sub p256

/-- `ring_inv (integer_mod_ring p_256)`. -/
noncomputable abbrev p256Inv : Nat → Nat := nist.inv p256

/-- `group_mul p256_group`, by `P256_GROUP`. -/
noncomputable abbrev p256Add : P256Point → P256Point → P256Point := nist.add p256

/-- `group_pow p256_group`. -/
noncomputable abbrev p256Pow : P256Point → Nat → P256Point := nist.pow p256

/-- `group_inv p256_group`, by `P256_GROUP`. -/
abbrev p256Neg : P256Point → P256Point := nist.neg p256

/-- FIPS 186-5 section 6.4.1's P-256 ECDSA signature. -/
noncomputable abbrev ecdsaP256Sign : Nat → Nat → Nat → Option (Nat × Nat) := nist.ecdsaSign p256 n256 p256G

/-- FIPS 186-5 section 6.4.2's P-256 ECDSA verification under the public key
`Q`. -/
abbrev ecdsaP256Verifies : P256Point → Nat → Nat → Nat → Prop := nist.ecdsaVerifies p256 n256 p256G

/-! ### s2n-bignum's representations of P-256's points -/

/-- HOL Light's `inverse_mod p_256 (2 EXP 256)`: the number below `p256`
that 2²⁵⁶ times is 1 mod `p256`, which `p256RInv_spec` checks, and which is
unique since `p256` is odd. -/
def p256RInv : Nat :=
  115792089183396302114378112356516095823261736990586219612555396166510339686400

theorem p256RInv_spec : p256RInv < p256 ∧ 2 ^ 256 * p256RInv % p256 = 1 := by
  simp only [p256RInv, p256]; decide

/-- `affinepoint_p256 xy P`: `P` is the point whose coordinates are `xy`'s,
reduced mod `p256` (`modular_decode`),
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p256_scalarmul_alt.ml#L6433 -/
def p256Affine (xy : Nat × Nat) (P : P256Point) : Prop :=
  P = some (xy.1 % p256, xy.2 % p256)

/-- `affinepointz_p256 xy P`: as `p256Affine`, except that (0, 0) is the point
at infinity,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p256_scalarmul_alt.ml#L6437 -/
def p256AffineZ (xy : Nat × Nat) (P : P256Point) : Prop :=
  if xy.1 = 0 ∧ xy.2 = 0 then P = none else P = some (xy.1 % p256, xy.2 % p256)

/-- `represents2_p256 P xy`: `xy` are `P`'s coordinates in Montgomery form
(`montgomery_decode`), each below `p256`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p256_montjmixadd_alt.ml#L1955 -/
def p256Represents2 (P : P256Point) (xy : Nat × Nat) : Prop :=
  xy.1 < p256 ∧ xy.2 < p256 ∧ some (p256RInv * xy.1 % p256, p256RInv * xy.2 % p256) = P

/-- The three coordinates at `xyz` as HOL Light's
`bignum_triple_from_memory (xyz,4)` reads them. -/
def tripleNat (xyz : List U64) : Nat × Nat × Nat :=
  (wordsNat (xyz.take 4), wordsNat ((xyz.drop 4).take 4), wordsNat ((xyz.drop 8).take 4))

/-- `weierstrass_of_jacobian (integer_mod_ring p_256) (x, y, z)`: infinity for
z of zero, and otherwise (x / z², y / z³) in the field of integers mod p, whose
inverses `ZMod`'s are,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/jacobian.ml#L21 -/
def p256OfJacobian (x y z : Nat) : P256Point :=
  if z = 0 then none
  else some (((x : ZMod p256) * ((z : ZMod p256) ^ 2)⁻¹).val, ((y : ZMod p256) * ((z : ZMod p256) ^ 3)⁻¹).val)

/-- `represents_p256 P (x, y, z)`: each coordinate is below p, and the
Jacobian point their Montgomery forms decode to (`montgomery_decode`) is `P`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p256_montjadd_alt.ml#L2505 -/
def p256Represents (P : P256Point) (xyz : Nat × Nat × Nat) : Prop :=
  xyz.1 < p256 ∧ xyz.2.1 < p256 ∧ xyz.2.2 < p256 ∧
    p256OfJacobian (p256RInv * xyz.1 % p256) (p256RInv * xyz.2.1 % p256)
      (p256RInv * xyz.2.2 % p256) = P

/-- `row` holds G, 2G, ..., 32G, the multiples the twin multiplication of
ECDSA verification looks up, in its first 256 words: entry `j`, counting
from 1, is jG in Montgomery form. Each target's generator table's first row
is one, whatever its other rows and its width. -/
def p256GRow (row : List U64) : Prop :=
  256 ≤ row.length ∧ ∀ j, 1 ≤ j → j ≤ 32 → p256Represents2 (p256Pow p256G j) (pairNat (row.drop (8 * (j - 1))))

/-! ## ChaCha20 and QUIC header protection -/

/-- ChaCha20 of five zero bytes is the first five of its keystream block. -/
theorem chacha20.headerProtectionMask_eq (key sample : List (BitVec 8)) :
    chacha20.headerProtectionMask key sample =
      (chacha20.block key (chacha20.le32 sample[0]! sample[1]! sample[2]! sample[3]!) (sample.drop 4)).take 5 := by
  simp only [chacha20.headerProtectionMask, chacha20.encrypt]
  generalize chacha20.le32 _ _ _ _ = c
  rw [show List.range ((([0, 0, 0, 0, 0] : List (BitVec 8)).length + 63) / 64) = [0] from rfl]
  simp only [List.flatMap_singleton, Nat.mul_zero, List.drop_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  generalize chacha20.block key c _ = b
  rcases b with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp

end rind.spec
