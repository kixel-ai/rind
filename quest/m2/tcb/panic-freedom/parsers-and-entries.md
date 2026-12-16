# [L] Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean

## Goal

Every public hostile-input parser and verification, decapsulation, agreement, AEAD open, and key-unwrap entry point that `rind` keeps has a Lean theorem over Aeneas's translation proving `PanicFree` (`Rind/PanicFree.lean`: `∀ e, f args ≠ .fail e`, ruling out every Aeneas failure constructor and allowing `Ok`, `Err`, and divergence) for every input of its translated parameter types, pinned in `Rind/<Arch>/Axioms.lean`, on every target that proves the entry point. Non-goal: the RSA and ECDSA verification statics [verification-statics](/quest/m2/tcb/panic-freedom/verification-statics.md) owns, adapter crates outside `rind` and allocator OOM freedom.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ prove total hostile-input panic-freedom in Lean over Aeneas's translation across `rind`'s public parsers and verification/decapsulation entry points as the first step of the panic-freedom epic, followed by the automated clippy-expect guard and site burn-down (rejected: continuing to rely solely on fuzzing and manual review of clippy `reason = "..."` strings; dropping).

Landed in [kixel-ai/rind#1824](https://github.com/kixel-ai/rind/pull/1824): `PanicFree`, `PanicFree.of_spec`, and `PanicFree.of_dspec` in `Rind/PanicFree.lean`, and corollaries of every already-proven entry point (DER readers, EC/RSA/Ed25519/ML-KEM/X-Wing/ML-DSA/SLH-DSA key loading and verification or decapsulation, ECDH and X25519 agreement, AEAD open including GCM's custom-IV separate-tag open, AES-KW unwrap) on x86_64, aarch64 (a copy `admin/prove` writes, X-Wing included through `XWingApi.lean` on both targets since [kixel-ai/rind#1806](https://github.com/kixel-ai/rind/pull/1806)), the portable backend (RSA), and armv7 (X25519, Ed25519, AES-GCM, GCM, ChaCha20-Poly1305, and XChaCha20-Poly1305 open), listed in `proofs/README.md`'s Panic freedom section. [kixel-ai/rind#2019](https://github.com/kixel-ai/rind/pull/2019) adds corollaries for ML-DSA's `KeyPair::from_pkcs8` and streaming verification on x86_64 and aarch64, ML-KEM's keys, ciphertexts, and decapsulation on the portable backend, and ChaCha20-Poly1305 and XChaCha20-Poly1305 open on ESP32-S3 (`Rind/Mcu/PanicFree.lean`).

Decided 2026-12-13 (maintainer, [kixel-ai/rind#1851](https://github.com/kixel-ai/rind/pull/1851#issuecomment-7680121875)):

1. `rind::KeyPair::from_pkcs8`: ✅ add a small quote-checked hand model of its dispatcher and the `sign::*_ASN1` statics it needs, admitted under Statement shape and listed in [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md)'s retirement list (rejected: moving the entry point to `aeneas-fn-pointers`).
2. RSA-OAEP loading and decryption: ✅ add their corollaries once [rsa-sign](/quest/m1/rsa-sign.md) proves them (rejected: proving `PanicFree` directly here).
3. The RSA and ECDSA verification statics `RsaDispatch.lean` and `EcdsaDispatch.lean` do not model: ✅ split into [verification-statics](/quest/m2/tcb/panic-freedom/verification-statics.md), with RSA's SHA-384 and SHA-512 ones folded into `rsa-sign`'s SHA-384 and SHA-512 item (rejected: keeping all of them here).

- **Statement shape:** each theorem takes the hypotheses of the total-correctness theorem it follows from: outside facts (`Runs`, `Held`, CPU checks pinned by `#check_witness`), the quote-checked hand models of untranslated dispatch (`AeadDispatch`, `EcdsaDispatch`, `RsaDispatch`, `Dispatch`, `KemModel`, `XWingModel`, and the `KeyPair::from_pkcs8` dispatcher model below) until [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md) retires them, the key invariant the receiver's constructors establish (`KeyLoaded`, `KeyHolds`, `KeyReady`, `KekIs`, `Owned`), and for a message hashed in one call `maxInput`, past which `mid::sha2` panics by design. A verifier reachable only through its key's constructor is stated within that constructor's post. Derive each `PanicFree` from a full total-correctness theorem where one exists; prove it directly only where none does.

[This implementation](https://github.com/kixel-ai/rind/pull/2144) covers the independent entries listed in [Panic freedom](/proofs/README.md#panic-freedom). It adds the x86_64 `rind::KeyPair::from_pkcs8` dispatcher, including Ed448 and the three ECDSA signing statics, raw SLH-DSA public keys, the Ed25519 and SLH-DSA SPKI and PKCS#8 wrappers, ECDSA and agreement SPKI, X25519 PKCS#8, portable X25519 agreement and X-Wing ciphertext parsing, Ed25519 parsing and verification on both portable limb widths and ESP32-S3, and the HPKE parser, decapsulation, recipient setup and open corollaries.

Decided 2026-12-16 (afk, `/quest-afk`): use the existing quote-checked dispatch models for the ECDSA and agreement SPKI descriptor projections. Aeneas rejects their function pointers. The DER readers and point constructors retain their proofs. [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md) tracks retiring these projections with the dispatcher (alternative: defer the wrappers until Aeneas translates the descriptors).

Decided 2026-12-16 (afk, `/quest-afk`): track the additional entries found in review here alongside the pending RSA work. The HPKE corollaries carry the key schedule's existing 2^56-byte hash bound on `info` and prove the DH wire bound from successful parsing (alternative: assume the bound on received ciphertext too).

### Remaining

- Derive the direct X448 agreement corollary on x86_64 and aarch64, and the armv7 NIST key loading and agreement and RSA key loading and SHA-256 verification corollaries. The existing entry-point pins are in `X448.lean`'s target axiom lists and `Armv7/{Nist,Rsa}/`'s axiom lists.
- Translate and prove X448 PKCS#8 and the Ed448 public key, SPKI and verification entry points where their underlying constructors are proven.
- Once aarch64 has RSA and the other constituent loaders, copy the signing-key dispatcher and pin `rind::KeyPair::from_pkcs8` there too.
- **From other quests:** RSA-OAEP loading and decryption (`high/oaep.rs`, `high/pkcs1.rs`; [rsa-sign](/quest/m1/rsa-sign.md)), RSA verification with SHA-384 and SHA-512 (`rsa-sign`, in `RsaDispatch.lean`), and aarch64 RSA ([rsa-aarch64-end-to-end](/quest/m1/rsa-aarch64-end-to-end.md)) prove their entry points; add each one's `PanicFree` corollary to its target's `PanicFree.lean` once it lands.
- **Pin and replay:** pin every new theorem in `Rind/<Arch>/Axioms.lean`, check it under `admin/prove lean` (with kernel replay and the compiled axiom audit), and update `proofs/README.md`'s Panic freedom section.

## Related

- [The RSA and ECDSA verification statics without a dispatch model are proven panic-free](/quest/m2/tcb/panic-freedom/verification-statics.md) - the verification statics split from this quest
- [RSA is proven end to end on aarch64](/quest/m1/rsa-aarch64-end-to-end.md) - aarch64's RSA corollaries follow from its theorems
