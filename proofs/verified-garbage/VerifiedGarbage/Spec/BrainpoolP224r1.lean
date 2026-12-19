module

public import VerifiedGarbage.Spec.Weierstrass

/-!
# The curve brainpoolP224r1 (RFC 5639)

**Trusted** (as every file in `Spec/`). The domain parameters of brainpoolP224r1,
transcribed from RFC 5639, *Elliptic Curve Cryptography (ECC) Brainpool
Standard Curves and Curve Generation* (March 2010), §3.3, where they are
given in hexadecimal: `p`, `A`, `B`, the base point's `x` and `y`, and its
order `q` (here `n`). The cofactor is 1. Field elements and scalars have
224 bits, so their octet strings have 28 octets (SEC 1 §2.3.5, §2.3.7).
-/

@[expose] public section

namespace VG.Spec.BrainpoolP224r1

/-- The prime `p`. -/
def p : Nat :=
  0xd7c134aa264366862a18302575d1d787b09f075797da89f57ec8c0ff

/-- The order of the base point (RFC 5639's `q`). -/
def n : Nat :=
  0xd7c134aa264366862a18302575d0fb98d116bc4b6ddebca3a5a7939f

instance : NeZero p := ⟨by decide +kernel⟩
instance : NeZero n := ⟨by decide +kernel⟩

/-- brainpoolP224r1: `y² = x³ + Ax + B` over `GF(p)`, with 28-octet field elements
and scalars. -/
def curve : Weierstrass.Curve where
  p := p
  a := 0x68a5e62ca9ce6c1c299803a6c1530b514e182ad8b0042a59cad29f43
  b := 0x2580f63ccfe44138870713b1a92369e33e2135d266dbb372386c400b
  gx := 0x0d9029ad2c7e5cf4340823b2a87dc68c9e4ce3174c1e6efdee12c07d
  gy := 0x58aa56f772c0726f24c6b89e4ecdac24354b9e99caa3f6d3761402cd
  n := n
  len := 28

end VG.Spec.BrainpoolP224r1
