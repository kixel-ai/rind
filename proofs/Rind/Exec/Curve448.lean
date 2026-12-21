module
public import Rind.Exec.Prelude
@[expose] public section

namespace rind.spec

open rind.exec

/-- `p_448 = 2^448 - 2^224 - 1`, the Goldilocks prime, as a literal so `ZMod p448`'s
instances reduce without evaluating a power. -/
def p448 : Nat :=
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff

/-- `n_448`, the base point's prime order (RFC 8032's `L`), as a literal. -/
def n448 : Nat :=
  0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffff7cca23e9c44edb49aed63690216cc2728dc58f552378c292ab5844f3

/-- `d_448 = -39081 mod p_448`, the untwisted Edwards448 curve constant. -/
def d448 : Nat := p448 - 39081

/-- `(A - 2) / 4 = (156326 - 2) / 4 = 39081`, RFC 7748 §5's `a24` for Curve448. -/
def a24_448 : Nat := 39081

/-- A point on Edwards448, as a pair of canonical coordinates in `[0, p448)`. -/
abbrev Ed448Point := Int × Int

/-- Untwisted Edwards448 curve membership: `x² + y² = 1 + d · x² · y² (mod p448)`
with `0 ≤ x, y < p448`. -/
def ed448OnCurve (P : Ed448Point) : Prop :=
  0 ≤ P.1 ∧ P.1 < p448 ∧ 0 ≤ P.2 ∧ P.2 < p448 ∧
    (P.1 ^ 2 + P.2 ^ 2) % (p448 : Int) = (1 + d448 * P.1 ^ 2 * P.2 ^ 2) % (p448 : Int)

/-- The identity point `(0, 1)`. -/
def ed448Id : Ed448Point := (0, 1)

/-- RFC 8032 §5.2 base point `B`. -/
def ed448B : Ed448Point :=
  (224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
   298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660)

/-- Canonical representative in `[0, p448)`. -/
def ed448ModEncode (x : Int) : Nat := (x % (p448 : Int)).toNat

/-- RFC 8032 §5.2.2 57-byte point encoding as a natural number `< 2^456`:
`y` in bits `0..447`, zero in bits `448..454`, and `x mod 2` in bit `455`. -/
def ed448Encode (P : Ed448Point) : Nat :=
  2 ^ 455 * (ed448ModEncode P.1 % 2) + ed448ModEncode P.2

/-- RFC 8032 §5.2.5 / RFC 7748 §5 clamping of a 56-byte scalar:
clear the lowest 2 bits and set bit 447 (and ignore bits ≥ 448). -/
def curve448Clamp (a : Nat) : Nat := 2 ^ 447 + a % 2 ^ 447 / 4 * 4

/-- RFC 8032 §5.2 pure Ed448 empty-context domain separator `dom4(0, "") = "SigEd448\0\0"`. -/
def ed448Dom4Pure : List Byte :=
  [0x53, 0x69, 0x67, 0x45, 0x64, 0x34, 0x34, 0x38, 0x00, 0x00]

end rind.spec
