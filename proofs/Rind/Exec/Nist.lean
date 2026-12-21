module
@[expose] public section

namespace rind.spec

namespace nist

/-- A point as HOL Light writes one: `none` at infinity, otherwise its affine
coordinates, the field elements of `integer_mod_ring p`, which are numbers
below `p`. -/
abbrev Point := Option (Nat × Nat)

/-- Whether a point is in `weierstrass_curve (integer_mod_ring p, ring_neg
(integer_mod_ring p) (&3), &b)`, the group's carrier: infinity, or
coordinates in the field that satisfy y² = x³ - 3x + b, with
`integer_mod_ring`'s arithmetic mod `p`.

The proofs must decide this membership, so the composition rule lets it be
this defining equation rather than an opaque set. -/
def OnCurve (p b : Nat) : Point → Prop
  | none => True
  | some (x, y) => x < p ∧ y < p ∧ y ^ 2 % p = (x ^ 3 + (p - 3) * x + b) % p

instance (p b : Nat) : DecidablePred (OnCurve p b) := fun P =>
  match P with
  | none => isTrue trivial
  | some (x, y) => inferInstanceAs (Decidable (x < p ∧ y < p ∧ _))

/-! The group law, transliterated from HOL Light's definitions. The field's
operations are `integer_mod_ring`'s on numbers below `p`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/Library/ringtheory.ml#L16887 -/

/-- `ring_sub (integer_mod_ring p)`: `(a - b) rem p`, which is never
negative. -/
def sub (p a b : Nat) : Nat := (a + (p - b % p)) % p


/-- The first Bézout coefficient, with the same recurrence as Mathlib's
`Nat.xgcdAux`. The proof in `Rind.SpecTest.Nist` drops the unused column. -/
def coeff (r : Nat) (s : Int) (r' : Nat) (s' : Int) : Int :=
  if r = 0 then s' else coeff (r' % r) (s' - (r' / r : Nat) * s) r s
termination_by r
decreasing_by exact Nat.mod_lt _ (by omega)

/-- Representative of the inverse in ZMod, including its convention at zero. -/
def invMod (n a : Nat) : Nat :=
  if n = 0 then (Int.sign a).natAbs else (coeff (a % n) 1 n 0 % (n : Int)).toNat

def mulInv (n x a : Nat) : Nat := x % n * invMod n a % n

def invC (p a : Nat) : Nat := if a < p then invMod p a else 0

/-- `add`, with `invC` for `inv`. -/
def addC (p : Nat) : Point → Point → Point
  | none, q => q
  | P, none => P
  | some (x1, y1), some (x2, y2) =>
    if x1 = x2 then
      if y1 = y2 ∧ y1 ≠ 0 then
        let m := (3 * (x1 ^ 2 % p) % p + (p - 3)) % p * invC p (2 * y1 % p) % p
        let x3 := sub p (m ^ 2 % p) (2 * x1 % p)
        let y3 := sub p (m * sub p x1 x3 % p) y1
        some (x3, y3)
      else none
    else
      let m := sub p y2 y1 * invC p (sub p x2 x1) % p
      let x3 := sub p (m ^ 2 % p) ((x1 + x2) % p)
      let y3 := sub p (m * sub p x1 x3 % p) y1
      some (x3, y3)

/-- `pow`, by doubling and adding from the scalar's top bit. -/
def powC (p : Nat) (P : Point) (n : Nat) : Point :=
  if n = 0 then none
  else
    let h := powC p P (n / 2)
    let d := addC p h h
    if n % 2 = 0 then d else addC p P d
termination_by n
decreasing_by omega

/-- `ecdsaSign`, over `powC`. -/
def ecdsaSignC (p n : Nat) (G : Point) (d k e : Nat) : Option (Nat × Nat) :=
  match powC p G k with
  | some (x, _) => some (x % n, mulInv n (e + x % n * d) k)
  | none => none

/-- `ecdsaVerifies`, decided, over `addC` and `powC`. -/
def ecdsaVerifiesC (p n : Nat) (G Q : Point) (e r s : Nat) : Bool :=
  decide (0 < r ∧ r < n ∧ 0 < s ∧ s < n) &&
    match addC p (powC p G (mulInv n e s))
        (powC p Q (mulInv n r s)) with
    | some (x, _) => x % n == r
    | none => false

end nist

/-! ## P-256, from HOL Light's `EC/nistp256.ml` at
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/nistp256.ml -/

/-- `p_256`, the field's prime. -/
def p256 : Nat := 115792089210356248762697446949407573530086143415290314195533631308867097853951

/-- `n_256`, the group's order. -/
def n256 : Nat := 115792089210356248762697446949407573529996955224135760342422259061068512044369

/-- `b_256`, the curve's constant term; its `a` is -3. -/
def b256 : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- A point of `p256_group`. -/
abbrev P256Point := nist.Point

/-- Whether a point is in `group_carrier p256_group`, by `P256_GROUP`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/nistp256.ml#L82 -/
abbrev p256OnCurve : P256Point → Prop := nist.OnCurve p256 b256

/-- `G_256`, the generator. -/
def p256G : P256Point :=
  some (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
    0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)

/-- `p_384`, the field's prime. -/
def p384 : Nat :=
  39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319

/-- `n_384`, the group's order. -/
def n384 : Nat :=
  39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643

/-- `b_384`, the curve's constant term; its `a` is -3. -/
def b384 : Nat :=
  0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef

/-- `G_384`, the generator. -/
def p384G : nist.Point :=
  some (0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
    0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f)

/-- The prime of the P-521 field, 2⁵²¹ - 1, as a literal, which `ZMod p521`'s
instances reduce without evaluating a power. -/
def p521 : Nat :=
  6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151

/-- P-521's subgroup order. -/
def n521 : Nat :=
  0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

/-- The constant coefficient of P-521. -/
def b521 : Nat :=
  0x51953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00

/-- `G_521`, the generator. -/
def p521G : nist.Point :=
  some (0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66,
    0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650)

end rind.spec
