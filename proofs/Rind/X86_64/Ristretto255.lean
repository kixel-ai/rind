import Rind.X86_64.Funs
import Rind.Ed25519
open rind.spec

namespace rind.x86_64

/-- RFC 9496 §4.1's constants in the translated limb arrays, including the signs
of the two roots used in MAP and ENCODE. Squaring alone cannot distinguish them. -/
theorem ristretto255_constants :
    let val := fun (a : mid.edwards25519.Fe) => wordsNat a.val
    let i := val mid.edwards25519.Fe.SQRT_M1
    let s := val mid.ristretto255.SQRT_AD_MINUS_ONE
    let t := val mid.ristretto255.INVSQRT_A_MINUS_D
    val mid.edwards25519.Fe.D = d25519 ∧
      i < p25519 ∧ i % 2 = 0 ∧ i ^ 2 % p25519 = p25519 - 1 ∧
      s < p25519 ∧ s % 2 = 1 ∧ s ^ 2 % p25519 = p25519 - 1 - d25519 ∧
      t < p25519 ∧ t % 2 = 0 ∧ t ^ 2 * (p25519 - 1 - d25519) % p25519 = 1 ∧
      val mid.ristretto255.ONE_MINUS_D_SQ = (p25519 + 1 - d25519 ^ 2 % p25519) % p25519 ∧
      val mid.ristretto255.D_MINUS_ONE_SQ = (d25519 - 1) ^ 2 % p25519 := by
  decide +kernel

end rind.x86_64
