# [S] Discharge Pkcs1Encodes on 32-bit MCU RSA and remove requireWitness overrides

## Goal

Discharge `Pkcs1Encodes` on the 32-bit portable (`Mcu`) RSA translation by sharing the public PKCS#1 DER encoder proof, pinning compiled witnesses for all eight 32-bit RSA loading and DER-verification theorems and removing every `rind.requireWitness false` override from the repository.

## Plan

[kixel-ai/rind#1861](https://github.com/kixel-ai/rind/pull/1861) proved 32-bit-limb RSA verification on the `armv7a-none-eabi` (`Mcu`) translation (explicitly kept by [kixel-ai/rind#2115](https://github.com/kixel-ai/rind/pull/2115)), where bare-metal `no_std` builds leave `rind_lazy_der` off so `PublicKey::from_key` encodes PKCS#1 DER eagerly. Because the eager encoder is currently assumed via `Pkcs1Encodes`, `proofs/Rind/Mcu/Axioms.lean` pins eight loading and DER-verification theorems using `set_option rind.requireWitness false in` (the sole use of that override in the repository).

- Split the public-key `to_pkcs1_der_spec` proof out of `proofs/Rind/X86_64/RsaDer.lean` so it does not import `Rind.X86_64.RsaLoad` or pull private-key loading proofs into the `Mcu` family.
- Instantiate/generate the split public-key PKCS#1 DER encoder proof for `Rind/Mcu/` against the already-translated `VerifyingKey::to_pkcs1_der` and `high::asn1`, verifying that the modulus/exponent bounds (`E < 2^33`), destination capacity, and returned bytes match the eager `from_key` branch on 32-bit pointers.
- Compose `to_pkcs1_der_spec` with `Buffer::write`'s spec in `proofs/Rind/Mcu/SignatureBuffer.lean` to discharge `Pkcs1Encodes`.
- Drop the `Pkcs1Encodes` premise from `proofs/Rind/X86_64/RsaDispatch.lean` (`-- mcu:` lines), `proofs/Rind/Mcu/RsaPanicFree.lean`, `proofs/Rind/X86_64/RsaWitnesses.lean`, and `proofs/Rind/Mcu/Axioms.lean`.
- Add compiled `#check_witness` witnesses for all eight 32-bit RSA loading and DER-verification theorems in `proofs/Rind/Mcu/Axioms.lean`, remove all eight `set_option rind.requireWitness false in` overrides (eliminating every `rind.requireWitness false` override in the repository), and update `proofs/Rind/Mcu/Axioms.lean`'s docstring and `proofs/README.md`.
- Update the portable RSA entry in `benchmarks/verified.toml` to drop the `Pkcs1Encodes` caveat while keeping `status = "assumed"` if other premises (such as generated-module auditing or Xtensa IRAM SHA-256 scope) still apply.
- Verify with `admin/prove lean` (including kernel replay and the compiled axiom audit).

## Closes

- [#2191](https://github.com/kixel-ai/rind/issues/2191)
