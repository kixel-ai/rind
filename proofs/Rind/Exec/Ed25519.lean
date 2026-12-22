module
public import Rind.Exec.Prelude
@[expose] public section

namespace rind.spec

open rind.exec

/-- `p_25519`, the field's prime. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- `n_25519`, the base point's order, which RFC 8032 calls L. -/
def n25519 : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- `e_25519`, the curve's `a`, which is -1. -/
def e25519 : Nat := 57896044618658097711785492504343953926634992332820282019728792003956564819948

/-- `d_25519`, the curve's `d`. -/
def d25519 : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- A point of `edwards25519_group` as HOL Light writes one: a pair of
integers, which the group's carrier keeps in `integer_mod_ring p_25519`. -/
abbrev EdPoint := Int × Int

/-- Whether a point is in `group_carrier edwards25519_group`, which
`EDWARDS25519_GROUP` shows is `edwards_curve (integer_mod_ring p_25519,
&e_25519, &d_25519)`: coordinates in [0, p) that satisfy
e·x² + y² = 1 + d·x²·y², with `integer_mod_ring`'s arithmetic mod p,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/edwards25519.ml#L92

The proofs must decide this membership, so the composition rule lets it be
this defining equation rather than an opaque set. -/
def edOnCurve (P : EdPoint) : Prop :=
  0 ≤ P.1 ∧ P.1 < p25519 ∧ 0 ≤ P.2 ∧ P.2 < p25519 ∧
    (e25519 * P.1 ^ 2 + P.2 ^ 2) % (p25519 : Int) = (1 + d25519 * P.1 ^ 2 * P.2 ^ 2) % (p25519 : Int)

/-- `E_25519`, the base point, which RFC 8032 calls B. -/
def edB : EdPoint :=
  (0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a,
    0x6666666666666666666666666666666666666666666666666666666666666658)

/-- `edwards_neg (integer_mod_ring p_25519, &e_25519, &d_25519) P`, which
`EDWARDS25519_GROUP` shows is `group_inv edwards25519_group P`: x negated mod
p. -/
def edNeg (P : EdPoint) : EdPoint := ((-P.1) % (p25519 : Int), P.2)

/-- `modular_encode (256, p_25519)`: the number below p an integer is
congruent to. -/
def edModEncode (x : Int) : Nat := (x % (p25519 : Int)).toNat

/-- s2n-bignum's `ed25519_encode`, RFC 8032 5.1.2's encoding of a point as a
number: its y-coordinate, with the low bit of its x-coordinate as bit 255,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/x86/proofs/edwards25519_decode.ml#L1350 -/
def edEncode (P : EdPoint) : Nat := 2 ^ 255 * (edModEncode P.1 % 2) + edModEncode P.2

/-- The `y` of each point of small order whose encoding fits in 255 bits, as
libsodium's `ge25519_has_small_order` lists them: those of the eight points of
order dividing 8, then p and p + 1, the non-canonical forms of 0 and 1. -/
def edSmallOrderY : List Nat :=
  [0, 1, 2707385501144840649318225287225658788936804267575313519463743609750303402022,
    55188659117513257062467267217118295137698188065244968500265048394206261417927,
    p25519 - 1, p25519, p25519 + 1]

/-- RFC 8032 5.1.5's pruning of a secret scalar `a`, read from 32 bytes: its
lowest three bits and bit 255 cleared, and bit 254 set. -/
def edClamp (a : Nat) : Nat := 2 ^ 254 + a % 2 ^ 254 / 8 * 8

end rind.spec
