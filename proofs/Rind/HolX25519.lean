module
public import Rind.HolInverseMod
@[expose] public section

/-! # HOL Light's X25519

`rind.spec.hol.rfcx25519` transliterates HOL Light's `rfcx25519` and the
definition of the `purex25519` it applies, `purex25519_def`, from `EC/x25519.ml`
at the revision `proofs/README.md` pins: a recursive x-only Montgomery ladder
in the integers modulo `p_25519`, then `X * inverse_mod p_25519 Z`. These are
the constants s2n-bignum's X25519 theorems state their results in. HOL Light
proves its theorem `purex25519` from that definition: the x-coordinate of the
scalar multiple of any point with that x-coordinate over the field's
extension by the square root of 2, whose points cover curve25519 and its
twist (Bernstein's Theorem 2.1).

`Rind.Spec.X25519`'s `rfcx25519` runs this ladder, and `Rind.X25519Ladder` proves it
equal to `rfcx25519` here and to RFC 7748's ladder with conditional swaps.
-/

namespace rind.spec.hol

/-- `p_25519`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/curve25519.ml#L20 -/
def p_25519 : Nat := 57896044618658097711785492504343953926634992332820282019728792003956564819949

/-- `A_25519`, https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/curve25519.ml#L22 -/
def A_25519 : Nat := 486662

/-! `curve25519` is `(integer_mod_ring p_25519, &A_25519, &1)`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/curve25519.ml#L27.
Its ring's operations on any integers are as HOL Light's
`INTEGER_MOD_RING_CLAUSES` states them,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/Library/ringtheory.ml#L16974:
the integer operation, then `rem &p_25519`. HOL Light's `rem` by a nonzero
divisor is the remainder in `[0, |n|)`, which is Lean's `Int.emod`. -/

/-- `ring_add (integer_mod_ring p_25519)`. -/
def ring_add (a b : Int) : Int := (a + b) % (p_25519 : Int)

/-- `ring_sub (integer_mod_ring p_25519)`. -/
def ring_sub (a b : Int) : Int := (a - b) % (p_25519 : Int)

/-- `ring_mul (integer_mod_ring p_25519)`. -/
def ring_mul (a b : Int) : Int := (a * b) % (p_25519 : Int)

/-- `ring_pow (integer_mod_ring p_25519)`. -/
def ring_pow (a : Int) (k : Nat) : Int := a ^ k % (p_25519 : Int)

/-- `ring_of_num (integer_mod_ring p_25519)`. -/
def ring_of_num (k : Nat) : Int := (k : Int) % (p_25519 : Int)

/-- `montgomery_xzdouble curve25519`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/xzprojective.ml#L29 -/
def montgomery_xzdouble : Int × Int → Int × Int
  | (X, Z) =>
    (ring_pow (ring_sub (ring_pow X 2) (ring_pow Z 2)) 2,
     ring_mul (ring_mul (ring_of_num 4) (ring_mul X Z))
       (ring_add (ring_pow X 2) (ring_add (ring_mul A_25519 (ring_mul X Z)) (ring_pow Z 2))))

/-- `montgomery_xzdiffadd curve25519`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/xzprojective.ml#L37 -/
def montgomery_xzdiffadd : Int × Int → Int × Int → Int × Int → Int × Int
  | (X, Z), (Xm, Zm), (Xn, Zn) =>
    (ring_mul (ring_mul (ring_of_num 4) Z) (ring_pow (ring_sub (ring_mul Xm Xn) (ring_mul Zm Zn)) 2),
     ring_mul (ring_mul (ring_of_num 4) X) (ring_pow (ring_sub (ring_mul Xm Zn) (ring_mul Xn Zm)) 2))

/-- `x25519_ladderstep`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L337 -/
def x25519_ladderstep (b : Bool) (P : Int × Int) :
    (Int × Int) × (Int × Int) → (Int × Int) × (Int × Int)
  | (P0, P1) =>
    if b then (montgomery_xzdiffadd P P1 P0, montgomery_xzdouble P1)
    else (montgomery_xzdouble P0, montgomery_xzdiffadd P P1 P0)

/-- `x25519_ladder`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L344 -/
def x25519_ladder (n : Nat) (P : Int × Int) : (Int × Int) × (Int × Int) :=
  if n = 0 then ((1, 0), P)
  else x25519_ladderstep (decide (n % 2 = 1)) P (x25519_ladder (n / 2) P)
termination_by n
decreasing_by omega

/-- `purex25519`'s definition, `purex25519_def`, with `num_of_int` of a
nonnegative integer as `Int.toNat` and `inverse_mod` as `holInverseMod`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L349 -/
noncomputable def purex25519 (n q : Nat) : Nat :=
  if q % p_25519 = 0 then 0 else
  let (X, Z) := (x25519_ladder n ((q : Int), 1)).1
  let x := (X % (p_25519 : Int)).toNat
  let z := (Z % (p_25519 : Int)).toNat
  if z = 0 then 0 else x * holInverseMod p_25519 z % p_25519

/-- `rfcx25519`,
https://github.com/jrh13/hol-light/blob/217dd32e798d98926d3ab81ed3dfcdf435831e1f/EC/x25519.ml#L608 -/
noncomputable def rfcx25519 (n q : Nat) : Nat :=
  purex25519 (2 ^ 254 + (n % 2 ^ 254 - n % 8)) (q % 2 ^ 255)

end rind.spec.hol
