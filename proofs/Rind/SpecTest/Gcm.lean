module
public import Rind.Exec.Gcm
public import Rind.GhashSpec
@[expose] public section

/-!
# Vale's GCM, computed

Vale's GF(2^128) is Mathlib's polynomials over `ZMod 2`, which do not run.
`gf128MulLEC` multiplies two blocks with the carry-less product and folds
`Rind.Gf128` proves of rind's PCLMULQDQ code (`mul_data`), and
`gf128MulLE_eq` proves it Vale's `gf128_mul_LE`. `gcmEncryptC` and
`gcmDecryptC` are Vale's GCM over it, proven equal to `gcmEncrypt` and
`gcmDecrypt`. The spec tests (`Rind.SpecTest.Server`) run these.
-/

open Polynomial rind.simd

namespace rind.vale

theorem gf128MulLE_eq : gf128MulLE = gf128MulLEC := by
  funext a b
  have hinj : ∀ x y : Quad32, polyLE x = polyLE y → x = y := fun x y h => by
    have := congrArg reverseBytesQuad32 (toPoly_inj h)
    rwa [reverseBytesQuad32_involutive, reverseBytesQuad32_involutive] at this
  apply hinj
  rw [polyLE_mulLE, gf128MulLEC]
  simp only [polyLE, reverseBytesQuad32_involutive]
  rw [mul_data _ _ _ (small_toPoly _) (toPoly_skBV _)]

theorem gcmEncrypt_eq : gcmEncrypt = gcmEncryptC := by
  funext alg key iv plain auth
  simp only [gcmEncrypt, gcmEncryptC, computeIvBE, computeIvBEC, gcmHash, gcmHashC, ghashLE, ghashLEC,
    gf128MulLE_eq]

theorem gcmDecrypt_eq : gcmDecrypt = gcmDecryptC := by
  funext alg key iv cipher auth tag
  simp only [gcmDecrypt, gcmDecryptC, computeIvBE, computeIvBEC, gcmHash, gcmHashC, ghashLE, ghashLEC,
    gf128MulLE_eq]

end rind.vale
