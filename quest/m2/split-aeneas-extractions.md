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

Implementation and measurements:
1. **Curve25519 and NIST agreement proofs.** Done in [kixel-ai/rind#1892](https://github.com/kixel-ai/rind/pull/1892). The `*Agreement` modules sit above `Curves.Funs` on x86_64 and aarch64. Armv7 copies `X25519Agreement` with its own NEON dispatch and still uses one translation. The shared byte and slice lemmas live below both curve families, and ECDSA uses SEC 1 decompression without importing OPRF.
2. **Split AES and ChaCha20 below the Symmetric family.** Use three layers as with Curves. Keep `Symmetric` above `Aes` and `ChaCha20` with `family_lean <Arch> Symmetric Aes ChaCha20`. Keep `crate::aead`, `crate::cipher`, QUIC header protection, and AEAD dispatch in `Symmetric`. Put AES, CBC, CTR, KW, GCM, and GHASH in `Aes`, and ChaCha20, Poly1305, ChaCha20-Poly1305, and XChaCha20 in `ChaCha20`.
   - Move the helpers behind `ChaCha20Avx2 → AesGcmBy8` and `ChaCha20Poly1305Api → AesKey` below both families. Keep `QuicDispatch` above both since it models both masks.
   - Split `Symmetric/{Types,Funs}External.lean`, `Generated/S2nSymmetric.lean`, and the corresponding entries in `admin/hol-axioms-x86_64.toml` by family.
   - Extend the portable, MCU, and armv7 copy rewrites for the new namespaces that their translations lack. Update `admin/lean-translations` and its test, including Kdf's Symmetric imports.
   - Coordinate with [split-armv7-translation](/quest/m0/proof-speed/split-armv7-translation.md). If that lands first, use the family imports armv7 has gained. Otherwise extend the armv7 rewrites here and have the armv7 split remove them as it adds the families.
3. **Measure impact.** For one line changed in each family's Rust, report `admin/prove lean`'s wall time, CPU seconds, and how many Lean modules re-elaborate. Repeat the NIST and Curve25519 edits after item 1 and the AES and ChaCha20 edits after item 2.

   The runs used a warmed Lake build, `nice -n 19`, and `CARGO_BUILD_JOBS=6` in the Nix proof shell. CPU time is user plus system time. The module count is the number of distinct `Rind` modules in Lake's `Built` or `Building` lines. The temporary edits changed the translated Lean and each stopped at an affected proof, so the counts cover the observed elaborations, including failed attempts.

   | Phase | Rust edit | Wall | CPU seconds | Modules |
   | --- | --- | ---: | ---: | ---: |
   | Before | P-256 output tag XORed with a masked zero | 7:48.02 | 3843.10 | 71 |
   | Before | X25519 public-key byte 0 XORed with 1 | 5:02.33 | 2494.89 | 113 |
   | Before | AES QUIC mask byte 0 XORed with 0 | 6:04.94 | 2677.53 | 129 |
   | Before | ChaCha20 QUIC mask byte 0 XORed with 0 | 9:22.67 | 3965.65 | 227 |
   | After item 1 | P-256 output tag XORed with a masked zero | 1:53.60 | 386.69 | 18 |
   | After item 1 | X25519 public-key byte 0 XORed with 1 | 3:03.81 | 700.16 | 62 |

   Before the split, the P-256 edit rebuilt `X25519`, `Ed25519`, and `XWing` on both 64-bit targets. The X25519 edit rebuilt `P256Agree` and `P384` on both. Those cross-family rebuilds disappeared after the split. Armv7 still has one translation, so its X25519 edit also rebuilt proofs such as `HaclPoly1305Block`. The after runs could reuse translation and Lake artifacts from the earlier trials.

What the next family will meet, as the earlier ones did:
- Move items only one family reaches into that family. Start shared dependencies that call neither sibling in the target's translation (`admin/prove`'s `assembly` array). Put callers of both siblings in a family above them.
- Two siblings' `@[discriminant]` instances take the same global name, so an enum two families build starts from the target.
- A constant the target translates as a value, the family, which leaves it opaque, reads as a computation: its `FunsExternal` gives it with a `@[step]` spec, or the family includes the inherent impl's `_::NAME`.
- A family translated above siblings passes them to `family_lean`, which drops their duplicates and opens their namespaces. The proofs `open rind.<arch>.<family>`; names in the namespace chain win over opened ones, so the root `curve25519` namespace is `_root_.curve25519` inside `rind.x86_64`.
- Under the module system, a public theorem cannot `rfl`-unfold an unexposed family definition: prove it with a private `rfl` theorem and apply that.

## Related

- [split-armv7-translation](/quest/m0/proof-speed/split-armv7-translation.md) - the same split for armv7
- [Aeneas translation cache and SSH-shared Lake outputs](https://github.com/kixel-ai/rind/pull/1138) - shared cross-host cache work
- [rind's HOL Light proofs are ported to Lean](/quest/m3/verified/hol-light-to-lean.md) - porting ~54k lines of x86_64/aarch64 HOL Light proofs to Lean will also benefit from split extractions
