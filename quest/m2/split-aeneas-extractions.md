# [L] Split charon/aeneas Funs.lean per algorithm family, parallelize, and cache

## Goal

Break `rind`'s monolithic per-architecture `proofs/Rind/<Arch>/Funs.lean` rebuild cascade by splitting `charon`/`aeneas` extractions into per-algorithm-family namespaces, running extractions in parallel, and caching extracted `{Types,Funs}.lean` artifacts by input hash, so editing one Rust algorithm only invalidates that algorithm's Lean proofs rather than every proof on the architecture.

Non-goals: changing any proven Rust semantics, weakening Aeneas translation checks or axioms, or altering proof coverage.

## Plan

Decided 2026-11-27 (maintainer, `/quest-plan`):
- ✅ Place in `m2`: per `quest/README.md`, `m2` holds proof groundwork that keeps `rind` correct and fast; this is a larger structural refactor (`[L]`) that complements `m0`'s cache work without blocking MoQ's `m1` switch.
- ✅ Split `charon`/`aeneas` extractions into per-algorithm-family namespaces (following `extract_kdf`'s existing pattern) AND parallelize and cache extractions, migrating incrementally family by family without breaking existing proofs (rejected: parallelizing and caching the monolithic `Funs.lean` files without splitting them per family, which still invalidates all proofs on an architecture on any 1-line Rust edit).

Landed:
- [kixel-ai/rind#1182](https://github.com/kixel-ai/rind/pull/1182): translations run in parallel, each cached by its inputs, and ML-KEM is a family.
- [kixel-ai/rind#1825](https://github.com/kixel-ai/rind/pull/1825) adds the ML-DSA, SLH-DSA, Symmetric (ciphers and AEADs), RSA, Curve25519, NIST, and Curves families on x86_64 and aarch64 (RSA on x86_64 and portable). Curves sits above the two curve families and opens them. It also splits the s2n-bignum contracts and their generated axioms (`Generated/S2n<Family>.lean`) by family.
  - Per-module build times on a 24-core host: `X86_64.Funs` went from 431 s to about 10 s, and `Aarch64.Funs` from 189 s to about 8 s.
  - A one-line comment in `rind/src/mid/p256.rs` now re-elaborates only the NIST and Curves translations on x86_64 and aarch64. armv7, still one translation, rebuilds whole ([split-armv7-translation](/quest/m0/proof-speed/split-armv7-translation.md)).
- SHA-3's sponge, the hashes, HMAC, and the error types stay in the target's translation: ML-KEM, ML-DSA, SLH-DSA, and X-Wing all reach the sponge, and an item two families share must stay in the target's.
- **Curve25519 and NIST agreement proofs.** Done in [kixel-ai/rind#1892](https://github.com/kixel-ai/rind/pull/1892). The `*Agreement` modules sit above `Curves.Funs` on x86_64 and aarch64. Armv7 copies `X25519Agreement` with its own NEON dispatch, and `P256Agreement` and `P256AgreementKeyLoad` with its generic P-256 backend, and still uses one translation outside Nist. The shared byte and slice lemmas live below both curve families, and ECDSA uses SEC 1 decompression without importing OPRF.

Remaining:
2. **Split AES and ChaCha20 below the Symmetric family.** Use three layers as with Curves. Keep `Symmetric` above `Aes` and `ChaCha20` with `family_lean <Arch> Symmetric Aes ChaCha20`. Keep `crate::aead`, `crate::cipher`, QUIC header protection, and AEAD dispatch in `Symmetric`. Put AES, CBC, CTR, KW, GCM, and GHASH in `Aes`, and ChaCha20, Poly1305, ChaCha20-Poly1305, and XChaCha20 in `ChaCha20`.
   - Move the helpers behind `ChaCha20Avx2 → AesGcmBy8` and `ChaCha20Poly1305Api → AesKey` below both families. Keep `QuicDispatch` above both since it models both masks.
   - Split `Symmetric/{Types,Funs}External.lean`, `Generated/S2nSymmetric.lean`, and the corresponding entries in `admin/hol-axioms-x86_64.toml` by family.
   - Extend the portable, MCU, and armv7 copy rewrites for the new namespaces that their translations lack. Update `admin/lean-translations` and its test, including Kdf's Symmetric imports.
   - Coordinate with [split-armv7-translation](/quest/m0/proof-speed/split-armv7-translation.md). If that lands first, use the family imports armv7 has gained. Otherwise extend the armv7 rewrites here and have the armv7 split remove them as it adds the families.
3. **Measure impact.** For one line changed in each family's Rust, report `admin/prove lean`'s wall time, CPU seconds, and how many Lean modules re-elaborate. Repeat the NIST and Curve25519 edits with comparable cache state, and repeat the AES and ChaCha20 edits after item 2.

   The runs used a warmed Lake build, `nice -n 19`, and `CARGO_BUILD_JOBS=6` in the Nix proof shell. CPU time is user plus system time. The module count is the number of distinct `Rind` modules in Lake's `Built` or `Building` lines. The temporary edits changed the translated Lean and each stopped at an affected proof, so the counts cover the observed elaborations, including failed attempts.

   | Baseline Rust edit | Wall | CPU seconds | Modules |
   | --- | ---: | ---: | ---: |
   | P-256 output tag XORed with a masked zero | 7:48.02 | 3843.10 | 71 |
   | X25519 public-key byte 0 XORed with 1 | 5:02.33 | 2494.89 | 113 |
   | AES QUIC mask byte 0 XORed with 0 | 6:04.94 | 2677.53 | 129 |
   | ChaCha20 QUIC mask byte 0 XORed with 0 | 9:22.67 | 3965.65 | 227 |

   The after trials reused Lake artifacts for the edited family from the baseline trials. They skipped work such as `Nist.Funs` and the NIST tables in the P-256 trial and `Curve25519.Funs` in the X25519 trial. The after wall times, CPU times, and module counts cannot be compared with the baseline.

   The import graph shows which previously observed rebuilds the split avoids:

   - A P-256 edit no longer invalidates `X25519`, `Ed25519`, `Ed25519Msm`, `Ed25519Sum`, `Ed25519Verify`, `Edwards25519Point`, `Field25519`, `Ristretto255`, `RistrettoMul`, `RistrettoRadix`, `XWing`, or `XWingApi` on x86_64 or aarch64. It also leaves x86_64's `Ed25519Avx2Loop`, `Ed25519Avx2Msm`, `Ed25519Avx2Table`, `Ed25519Avx2Words`, `Ed25519AvxIfma`, `Ed25519Ifma`, and `Ed25519MsmDispatch` and aarch64's `XWingDispatch` outside the rebuild.
   - An X25519 edit no longer invalidates `NistBytes`, `NistHash`, `NistScalars`, `P256`, `P256Agree`, `P256Base`, `P256Ecdsa`, `P256KeyCheck`, `P256Sum`, `P384`, `P384Ecdsa`, `P384KeyCheck`, `P384Keygen`, or `P384Sum` on either 64-bit target.
   - Both edits still invalidate `Curves.Funs` and its consumers by design. These include `X25519Agreement`, `P256Agreement`, `P384Agreement`, `P521Agreement` and the three NIST `*AgreementKeyLoad` modules, plus `OprfGroup`, `FrostGroup`, and `RistrettoHash`. Armv7 still uses one translation, so its X25519 edit can also rebuild proofs such as `HaclPoly1305Block`.

What the next family will meet, as the earlier ones did:
- Move items only one family reaches into that family. Start shared dependencies that call neither sibling in the target's translation (`admin/prove`'s `assembly` array). Put callers of both siblings in a family above them.
- Two siblings' `@[discriminant]` instances take the same global name, so an enum two families build starts from the target.
- A constant the target translates as a value, the family, which leaves it opaque, reads as a computation: its `FunsExternal` gives it with a `@[step]` spec, or the family includes the inherent impl's `_::NAME`.
- A family translated above siblings passes them to `family_lean`, which drops their duplicates and opens their namespaces. The proofs `open rind.<arch>.<family>`; names in the namespace chain win over opened ones, so the root `curve25519` namespace is `_root_.curve25519` inside `rind.x86_64`.
- Under the module system, a public theorem cannot `rfl`-unfold an unexposed family definition: prove it with a private `rfl` theorem and apply that.

## Related

- [split-armv7-translation](/quest/m0/proof-speed/split-armv7-translation.md) - the same split for armv7
- [Aeneas translation cache and SSH-shared Lake outputs](https://github.com/kixel-ai/rind/pull/1138) - shared cross-host cache work
- [rind's HOL Light proofs are ported to Lean](/quest/m3/verified/hol-light-to-lean/README.md) - porting ~54k lines of x86_64/aarch64 HOL Light proofs to Lean will also benefit from split extractions
