module
public import Rind.Spec
public import Rind.Sha3
public import Rind.Pratt
@[expose] public section
open Aeneas Aeneas.Std
set_option exponentiation.threshold 512

/-!
# What rind's Curve448, X448, and Ed448 compute

RFC 7748's X448 Montgomery ladder over `F_p` (`p = 2^448 - 2^224 - 1`) and
RFC 8032's PureEd448 over the untwisted Edwards curve `x² + y² = 1 + d x² y²`
with `d = -39081`, together with the 4-isogenous twisted Edwards curve
`-x² + y² = 1 + d' x² y²` (`d' = d - 1 = -39082`) used internally for
constant-time base-point multiplication and variable-time verification.

`p448_prime` and `n448_prime` prove the primality of `p448` and the prime
subgroup order `n448` (RFC 8032's `L`) via kernel-checked Pratt certificates
using `Rind.Pratt.prime_of_lucas`. `Rind.Curve448Group` proves the untwisted
group law, the base point's order, the 4-isogeny pair `(ψ, φ)`, the birational
map to the Montgomery u-coordinate, and the half-GCD verification equivalence.
-/

namespace rind.spec

/-- `p_448 = 2^448 - 2^224 - 1`, the Goldilocks prime, as a literal so `ZMod p448`'s
instances reduce without evaluating a power. -/
def p448 : Nat :=
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem p448_eq : p448 = 2 ^ 448 - 2 ^ 224 - 1 := by unfold p448; decide

/-- `n_448`, the base point's prime order (RFC 8032's `L`), as a literal. -/
def n448 : Nat :=
  0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffff7cca23e9c44edb49aed63690216cc2728dc58f552378c292ab5844f3

theorem n448_eq : n448 = 2 ^ 446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d := by
  unfold n448; decide

/-- `d_448 = -39081 mod p_448`, the untwisted Edwards448 curve constant. -/
def d448 : Nat := p448 - 39081

/-- `d'_448 = -39082 mod p_448`, the 4-isogenous twisted Edwards448 curve constant (`d - 1`). -/
def dTw448 : Nat := p448 - 39082

/-- `(A - 2) / 4 = (156326 - 2) / 4 = 39081`, RFC 7748 §5's `a24` for Curve448. -/
def a24_448 : Nat := 39081

/-! ## Primality of `p448` and `n448` by Pratt certificates -/

namespace curve448

theorem prime_1466449 : Nat.Prime 1466449 :=
  prime_of_lucas 7 [(2, 4), (3, 1), (137, 1), (223, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_2916841 : Nat.Prime 2916841 :=
  prime_of_lucas 13 [(2, 3), (3, 1), (5, 1), (109, 1), (223, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_6700417 : Nat.Prime 6700417 :=
  prime_of_lucas 5 [(2, 7), (3, 1), (17449, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_1609403 : Nat.Prime 1609403 :=
  prime_of_lucas 2 [(2, 1), (23, 1), (59, 1), (593, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_3402277943 : Nat.Prime 3402277943 :=
  prime_of_lucas 5 [(2, 1), (7, 1), (151, 1), (1609403, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_1609403, trivial⟩

theorem prime_1469495262398780123809 : Nat.Prime 1469495262398780123809 :=
  prime_of_lucas 17 [(2, 5), (3, 1), (7, 2), (223, 1), (411743, 1), (3402277943, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3402277943, trivial⟩

theorem prime_97859369123353 : Nat.Prime 97859369123353 :=
  prime_of_lucas 5 [(2, 3), (3, 2), (67, 1), (197, 1), (271, 1), (379979, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_167773885276849215533569 : Nat.Prime 167773885276849215533569 :=
  prime_of_lucas 17 [(2, 9), (3, 3), (7, 2), (2531, 1), (97859369123353, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_97859369123353, trivial⟩

theorem prime_1764234391 : Nat.Prime 1764234391 :=
  prime_of_lucas 3 [(2, 1), (3, 1), (5, 1), (271, 1), (217003, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_34741861125639557 : Nat.Prime 34741861125639557 :=
  prime_of_lucas 13 [(2, 2), (7, 3), (31, 1), (463, 1), (1764234391, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1764234391, trivial⟩

theorem prime_36131535570665139281 : Nat.Prime 36131535570665139281 :=
  prime_of_lucas 3 [(2, 4), (5, 1), (13, 1), (34741861125639557, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_34741861125639557, trivial⟩

theorem prime_596242599987116128415063 : Nat.Prime 596242599987116128415063 :=
  prime_of_lucas 5 [(2, 1), (37, 1), (223, 1), (36131535570665139281, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_36131535570665139281, trivial⟩

theorem prime_36753053 : Nat.Prime 36753053 :=
  prime_of_lucas 2 [(2, 2), (7, 1), (443, 1), (2963, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_1255525949 : Nat.Prime 1255525949 :=
  prime_of_lucas 2 [(2, 2), (2683, 1), (116989, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_1335912079 : Nat.Prime 1335912079 :=
  prime_of_lucas 6 [(2, 1), (3, 1), (19, 1), (31, 1), (61, 1), (6197, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_32061889897 : Nat.Prime 32061889897 :=
  prime_of_lucas 10 [(2, 3), (3, 1), (1335912079, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_1335912079, trivial⟩

theorem prime_25136521679249 : Nat.Prime 25136521679249 :=
  prime_of_lucas 3 [(2, 4), (7, 2), (32061889897, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_32061889897, trivial⟩

theorem prime_37414057161322375957408148834323969 :
    Nat.Prime 37414057161322375957408148834323969 :=
  prime_of_lucas 23 [(2, 9), (3, 2), (7, 1), (36753053, 1), (1255525949, 1), (25136521679249, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_36753053, prime_1255525949, prime_25136521679249,
      trivial⟩

theorem prime_3009341 : Nat.Prime 3009341 :=
  prime_of_lucas 2 [(2, 2), (5, 1), (17, 1), (53, 1), (167, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_342682509629 : Nat.Prime 342682509629 :=
  prime_of_lucas 2 [(2, 2), (17, 1), (6577, 1), (766223, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_3578453 : Nat.Prime 3578453 :=
  prime_of_lucas 2 [(2, 2), (894613, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, trivial⟩

theorem prime_7156907 : Nat.Prime 7156907 :=
  prime_of_lucas 2 [(2, 1), (3578453, 1)] (by decide +kernel)
    ⟨by norm_num, prime_3578453, trivial⟩

theorem prime_671065561 : Nat.Prime 671065561 :=
  prime_of_lucas 7 [(2, 3), (3, 4), (5, 1), (11, 1), (19, 1), (991, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_8464734851 : Nat.Prime 8464734851 :=
  prime_of_lucas 2 [(2, 1), (5, 2), (11, 1), (13, 1), (23, 1), (51473, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_6730519843040614479184435237013 : Nat.Prime 6730519843040614479184435237013 :=
  prime_of_lucas 2 [(2, 2), (41389, 1), (7156907, 1), (671065561, 1), (8464734851, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_7156907, prime_671065561, prime_8464734851, trivial⟩

theorem prime_47840521 : Nat.Prime 47840521 :=
  prime_of_lucas 17 [(2, 3), (3, 1), (5, 1), (7, 1), (13, 2), (337, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_765448337 : Nat.Prime 765448337 :=
  prime_of_lucas 3 [(2, 4), (47840521, 1)] (by decide +kernel)
    ⟨by norm_num, prime_47840521, trivial⟩

theorem prime_15643211 : Nat.Prime 15643211 :=
  prime_of_lucas 6 [(2, 1), (5, 1), (11, 1), (142211, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_2746144996771313789 : Nat.Prime 2746144996771313789 :=
  prime_of_lucas 2 [(2, 2), (7, 1), (113, 1), (1609, 1), (34483, 1), (15643211, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_15643211, trivial⟩

theorem prime_929098197455246849020086750707 : Nat.Prime 929098197455246849020086750707 :=
  prime_of_lucas 2 [(2, 1), (13, 1), (17, 1), (765448337, 1), (2746144996771313789, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_765448337, prime_2746144996771313789, trivial⟩

theorem prime_3591893631361984318311655378233263 :
    Nat.Prime 3591893631361984318311655378233263 :=
  prime_of_lucas 5 [(2, 1), (1933, 1), (929098197455246849020086750707, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_929098197455246849020086750707, trivial⟩

theorem prime_35796097 : Nat.Prime 35796097 :=
  prime_of_lucas 5 [(2, 7), (3, 2), (7, 1), (23, 1), (193, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_4847597 : Nat.Prime 4847597 :=
  prime_of_lucas 2 [(2, 2), (13, 2), (71, 1), (101, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_9801157 : Nat.Prime 9801157 :=
  prime_of_lucas 2 [(2, 2), (3, 1), (816763, 1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_95024118539459 : Nat.Prime 95024118539459 :=
  prime_of_lucas 2 [(2, 1), (4847597, 1), (9801157, 1)] (by decide +kernel)
    ⟨by norm_num, prime_4847597, prime_9801157, trivial⟩

theorem prime_760192948315673 : Nat.Prime 760192948315673 :=
  prime_of_lucas 3 [(2, 3), (95024118539459, 1)] (by decide +kernel)
    ⟨by norm_num, prime_95024118539459, trivial⟩

theorem prime_163131120638915058577002756917 : Nat.Prime 163131120638915058577002756917 :=
  prime_of_lucas 2 [(2, 2), (61, 1), (79, 1), (311, 1), (35796097, 1), (760192948315673, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_35796097, prime_760192948315673,
      trivial⟩

theorem prime_392279121964710096549298451519713063 :
    Nat.Prime 392279121964710096549298451519713063 :=
  prime_of_lucas 3 [(2, 1), (3, 1), (179, 1), (2239, 1), (163131120638915058577002756917, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_163131120638915058577002756917,
      trivial⟩

theorem prime_547972593843380542316719287015009101629889568888367769396279985548530313239 :
    Nat.Prime 547972593843380542316719287015009101629889568888367769396279985548530313239 :=
  prime_of_lucas 3
    [(2, 1), (3, 1), (64817, 1), (3591893631361984318311655378233263, 1),
      (392279121964710096549298451519713063, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_3591893631361984318311655378233263,
      prime_392279121964710096549298451519713063, trivial⟩

end curve448

open curve448 in
/-- Primality of `p448 = 2^448 - 2^224 - 1`, by a Pratt certificate. -/
theorem p448_prime : Nat.Prime p448 :=
  prime_of_lucas 7
    [(2, 1), (641, 1), (18287, 1), (196687, 1), (1466449, 1), (2916841, 1), (6700417, 1),
      (1469495262398780123809, 1), (167773885276849215533569, 1),
      (596242599987116128415063, 1), (37414057161322375957408148834323969, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1466449, prime_2916841,
      prime_6700417, prime_1469495262398780123809, prime_167773885276849215533569,
      prime_596242599987116128415063, prime_37414057161322375957408148834323969, trivial⟩

instance : Fact (Nat.Prime p448) := ⟨p448_prime⟩

open curve448 in
/-- Primality of `n448` (RFC 8032's `L`), by a Pratt certificate. -/
theorem n448_prime : Nat.Prime n448 :=
  prime_of_lucas 2
    [(2, 1), (3, 1), (19, 2), (97, 1), (227393, 1), (3009341, 1), (342682509629, 1),
      (6730519843040614479184435237013, 1),
      (547972593843380542316719287015009101629889568888367769396279985548530313239, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3009341,
      prime_342682509629, prime_6730519843040614479184435237013,
      prime_547972593843380542316719287015009101629889568888367769396279985548530313239, trivial⟩

instance : Fact (Nat.Prime n448) := ⟨n448_prime⟩

/-! ## Untwisted Ed448 curve and RFC 8032 PureEd448 -/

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

/-- Complete untwisted Edwards448 addition law. -/
def ed448Add (P Q : Ed448Point) : Ed448Point :=
  let x1 : ZMod p448 := P.1
  let y1 : ZMod p448 := P.2
  let x2 : ZMod p448 := Q.1
  let y2 : ZMod p448 := Q.2
  let t := (d448 : ZMod p448) * (x1 * (y1 * (x2 * y2)))
  ((((x1 * y2 + y1 * x2) * (1 + t)⁻¹ : ZMod p448).val : Int),
   (((y1 * y2 - x1 * x2) * (1 - t)⁻¹ : ZMod p448).val : Int))

/-- Negation on untwisted Edwards448: `(-x mod p448, y)`. -/
def ed448Neg (P : Ed448Point) : Ed448Point := ((-P.1) % (p448 : Int), P.2)

/-- Scalar multiplication `[n]P` on untwisted Edwards448. -/
def ed448Pow (P : Ed448Point) : Nat → Ed448Point
  | 0 => ed448Id
  | n + 1 => ed448Add P (ed448Pow P n)

/-- Canonical representative in `[0, p448)`. -/
def ed448ModEncode (x : Int) : Nat := (x % (p448 : Int)).toNat

/-- RFC 8032 §5.2.2 57-byte point encoding as a natural number `< 2^456`:
`y` in bits `0..447`, zero in bits `448..454`, and `x mod 2` in bit `455`. -/
def ed448Encode (P : Ed448Point) : Nat :=
  2 ^ 455 * (ed448ModEncode P.1 % 2) + ed448ModEncode P.2

/-- Whether `n` is a valid canonical RFC 8032 §5.2.2 encoding of a point on Edwards448. -/
def ed448ValidEncode (n : Nat) : Prop := ∃ P, ed448OnCurve P ∧ ed448Encode P = n

noncomputable instance (n : Nat) : Decidable (ed448ValidEncode n) := Classical.dec _

/-- Hilbert-choice decoding of an Edwards448 point encoding. -/
noncomputable def ed448Decode (n : Nat) : Ed448Point :=
  Classical.epsilon fun P => ed448OnCurve P ∧ ed448Encode P = n

/-- Little-endian `k`-byte encoding of `n mod 256^k`. -/
def leBytesOf448 (k n : Nat) : List U8 :=
  (List.range k).map fun i => @UScalar.mk UScalarTy.U8 (BitVec.ofNat 8 (n / 256 ^ i))

/-- Convert `List U8` to `List Byte` (`BitVec 8`) for `shake256`. -/
def u8ToBytes (bs : List U8) : List Byte := bs.map (·.bv)

/-- Convert `List Byte` to `List U8`. -/
def bytesToU8 (bs : List Byte) : List U8 := bs.map fun b => @UScalar.mk UScalarTy.U8 b

/-- RFC 8032 §5.2.5 / RFC 7748 §5 clamping of a 56-byte scalar:
clear the lowest 2 bits and set bit 447 (and ignore bits ≥ 448). -/
def curve448Clamp (a : Nat) : Nat := 2 ^ 447 + a % 2 ^ 447 / 4 * 4

/-- RFC 8032 §5.2 pure Ed448 empty-context domain separator `dom4(0, "") = "SigEd448\0\0"`. -/
def ed448Dom4Pure : List Byte :=
  [0x53, 0x69, 0x67, 0x45, 0x64, 0x34, 0x34, 0x38, 0x00, 0x00]

/-- RFC 8032 §5.2.5 secret scalar derived from a 57-byte seed. -/
def ed448Scalar (seed : List U8) : Nat :=
  curve448Clamp (leNat (bytesToU8 ((shake256 (u8ToBytes seed) 114).take 56)))

/-- RFC 8032 §5.2.5 public key derived from a 57-byte seed. -/
def ed448PublicKey (seed : List U8) : List U8 :=
  leBytesOf448 57 (ed448Encode (ed448Pow ed448B (ed448Scalar seed)))

/-- RFC 8032 §5.2.6 PureEd448 signature of `msg` under a 57-byte `seed`. -/
def ed448Sign (seed msg : List U8) : List U8 :=
  let h := shake256 (u8ToBytes seed) 114
  let prefixBytes := h.drop 57
  let r := leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ prefixBytes ++ u8ToBytes msg) 114)) % n448
  let R := leBytesOf448 57 (ed448Encode (ed448Pow ed448B r))
  let pubKey := ed448PublicKey seed
  let k := leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ u8ToBytes R ++ u8ToBytes pubKey ++ u8ToBytes msg) 114)) % n448
  R ++ leBytesOf448 57 ((k * ed448Scalar seed + r) % n448)

/-- RFC 8032 §5.2.7 cofactored verification of `sig` over `msg` for public key `(A, key)`:
`sig` is 114 bytes, `S < n448`, `R` is a valid canonical point encoding, and
`[4]([S]B) = [4](R + [k]A)`. -/
def ed448Verifies (A : Ed448Point) (key msg sig : List U8) : Prop :=
  sig.length = 114 ∧
  leNat (sig.drop 57) < n448 ∧
  ∃ R, ed448OnCurve R ∧ ed448Encode R = leNat (sig.take 57) ∧
    let k := leNat (bytesToU8 (shake256 (ed448Dom4Pure ++ u8ToBytes (sig.take 57) ++ u8ToBytes key ++ u8ToBytes msg) 114)) % n448
    ed448Pow (ed448Pow ed448B (leNat (sig.drop 57))) 4 =
      ed448Pow (ed448Add R (ed448Pow A k)) 4

/-! ## RFC 7748 §5 X448 Montgomery ladder -/

/-- One step of the RFC 7748 §5 Montgomery ladder on Curve448 (`a24 = 39081`). -/
def x448Step (u : ZMod p448) (x2 z2 x3 z3 : ZMod p448) :
    ZMod p448 × ZMod p448 × ZMod p448 × ZMod p448 :=
  let a := x2 + z2
  let aa := a ^ 2
  let b := x2 - z2
  let bb := b ^ 2
  let e := aa - bb
  let c := x3 + z3
  let d := x3 - z3
  let da := d * a
  let cb := c * b
  let x3' := (da + cb) ^ 2
  let z3' := u * (da - cb) ^ 2
  let x2' := aa * bb
  let z2' := e * (aa + (a24_448 : ZMod p448) * e)
  (x2', z2', x3', z3')

/-- RFC 7748 §5 Montgomery ladder loop processing bits `t-1` down to `0` of `k`. -/
def x448LadderLoop (u : ZMod p448) (k : Nat) :
    Nat → ZMod p448 → ZMod p448 → ZMod p448 → ZMod p448 → Bool → ZMod p448
  | 0, x2, z2, x3, z3, swap =>
    let (x2, z2) := if swap then (x3, z3) else (x2, z2)
    x2 * z2⁻¹
  | t + 1, x2, z2, x3, z3, swap =>
    let kt := k.testBit t
    let c := xor swap kt
    let (x2, x3) := if c then (x3, x2) else (x2, x3)
    let (z2, z3) := if c then (z3, z2) else (z2, z3)
    let (x2', z2', x3', z3') := x448Step u x2 z2 x3 z3
    x448LadderLoop u k t x2' z2' x3' z3' kt

/-- RFC 7748 §5 X448 function on 448-bit little-endian scalar `k` and u-coordinate `u`. -/
def rfcx448 (k u : Nat) : Nat :=
  (x448LadderLoop (u : ZMod p448) (curve448Clamp k) 448 1 0 (u : ZMod p448) 1 false).val

end rind.spec
