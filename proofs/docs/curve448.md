# X448 and Ed448

On x86_64 and aarch64, `Rind/X86_64/X448.lean` and its generated copy
prove X448 against `rind.spec.rfcx448`. The Armv7 and portable dispatch
models leave X448 opaque.

- `x448_generate` and `x448_from_scalar` retain the original 56 bytes
  little-endian. They reject a failed draw and a wrong length respectively.
  `x448_public_key` gives the 56-byte encoding for base point 5.
- `Curve448Base.lean` tracks the homogeneous pair (y² : x²) for adjacent
  multiples of the Edwards base point through the RFC ladder. Only the
  projective scale must be nonzero. This includes 4L, where x = 0.
  On both targets Aeneas translates the clamping, reduction, division by
  four, portable comb and encoding. `x448_base_mul_spec` gives the
  untwisted point and `public_key_spec` cancels its scale in (Y/X)².
  Only the x86_64 extraction includes the IFMA conversion helpers.
- `x448_parse` checks the peer length and caches all 448 bits as a field
  element. `x448_agree` uses that coordinate and rejects
  an all-zero output through the target's `ct_equal_spec`. Otherwise
  `x448_shared_secret` exposes the 56 little-endian result bytes.
- The translated ladder clamps a copy of the scalar. Its invariant relates
  the remaining bits and swap flag to the RFC ladder, including inversion
  at zero. `Curve448Field.lean` proves the shared 8×56-bit Karatsuba products
  and the loose bound for `AA + 39081 E`. The last carry folds into limbs
  0 and 4 because 2^448 is congruent to 1 + 2^224 modulo p448.
  `Curve448Fiat.lean` supplies the quote-checked fiat-crypto contracts.
  Ed448 field equality uses the generated fixed-block and byte comparison
  contracts. Equal encoding lengths make the compared prefix the whole
  encoding, and only a zero result means equality.

On x86_64 and aarch64, `Curve448Points.lean` proves Ed448 seed expansion
and public key derivation, signing, public key decoding and verification.
The aarch64 translation calls the portable point routines directly.
Only x86_64 needs `IfmaDispatchValid` for base multiplication and
verification. Both targets pin the mid-level proofs separately from the
[public entry points](panic-freedom.md#panic-freedom).
