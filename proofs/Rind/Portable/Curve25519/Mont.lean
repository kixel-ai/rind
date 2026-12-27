module
public import Rind.Portable.Curve25519.FiatScalar
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! # `low::portable::curve25519`'s scalars as fiat-crypto's limbs, 64-bit ones -/

namespace rind.portable.edwards
open rind.portable.edwards.low.portable.curve25519

/-- A scalar's words are its limbs. -/
@[step]
theorem mont_spec (x : Std.Array U64 4#usize) : mont x ⦃ r => montNat r = wordsNat x.val ⦄ := by
  simp only [mont, WP.spec_ok]
  rfl

@[step]
theorem unmont_spec (x : Mont) : unmont x ⦃ r => wordsNat r.val = montNat x ⦄ := by
  simp only [unmont, WP.spec_ok]
  rfl

end rind.portable.edwards
