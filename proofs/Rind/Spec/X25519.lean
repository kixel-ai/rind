module
public import Rind.HolX25519
public import Mathlib.Data.ZMod.Basic
@[expose] public section

namespace rind.spec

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

end rind.spec
