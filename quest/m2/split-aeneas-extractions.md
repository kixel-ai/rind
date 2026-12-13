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

Remaining, so an edit to one algorithm's Rust rebuilds only its own proofs:
1. **Curve25519 proofs that import NIST, through the agreement API.** Each curve's base proof imports `Curves.Funs` for its `high::agreement` wrapper: on x86_64, `X25519.lean` (and `Dispatch.lean`, which it imports), `P256Agree.lean`, `P256.lean`, `P384.lean`, `P384Keygen.lean`, `P521.lean`, and `P521Keygen.lean`; on aarch64, their copies. So a NIST edit still rebuilds `X25519`, `Ed25519`, the Ristretto and X-Wing proofs, and the reverse. Move each curve's agreement theorems into a layer above `Curves.Funs`, such as `<Curve>Agreement.lean`, and update `admin/prove`'s aarch64 copy list. Also cut the edges from NIST proofs into Curve25519 ones:
   - `P256Signature`, `NistPoints`, and `P256KeyKeep` import `Ed25519`. Move the helpers they take below both families, as #1825 moved `leNat_inj` into `Rind.Ed25519`.
   - `EcdsaPublicKey` imports `OprfP256` and `OprfP384` for SEC 1 decompression.
2. **AES and ChaCha20 share the Symmetric family.** A ChaCha20 edit rebuilds the AES proofs and the reverse. Split Symmetric into AES with AES-GCM, and ChaCha20 with ChaCha20-Poly1305, keeping what both reach (the AEAD dispatch, `Blockwise`, GHASH's callers) in the target or in a family both sit above, as Curves does.
3. **Measure impact:** for a one-line semantic edit in each family's Rust, report `admin/prove lean`'s wall time and CPU seconds, and how many Lean modules re-elaborate, before and after.

What the next family will meet, as the earlier ones did:
- Items only the family reaches leave the target's translation and come with the family. Items two families share must stay in the target's: start them there (`admin/prove`'s `assembly` array).
- Two siblings' `@[discriminant]` instances take the same global name, so an enum two families build starts from the target.
- A constant the target translates as a value, the family, which leaves it opaque, reads as a computation: its `FunsExternal` gives it with a `@[step]` spec, or the family includes the inherent impl's `_::NAME`.
- A family translated above siblings passes them to `family_lean`, which drops their duplicates and opens their namespaces. The proofs `open rind.<arch>.<family>`; names in the namespace chain win over opened ones, so the root `curve25519` namespace is `_root_.curve25519` inside `rind.x86_64`.
- Under the module system, a public theorem cannot `rfl`-unfold an unexposed family definition: prove it with a private `rfl` theorem and apply that.

## Related

- [split-armv7-translation](/quest/m0/proof-speed/split-armv7-translation.md) - the same split for armv7
- [Aeneas translation cache and SSH-shared Lake outputs](https://github.com/kixel-ai/rind/pull/1138) - shared cross-host cache work
- [rind's HOL Light proofs are ported to Lean](/quest/m3/verified/hol-light-to-lean/README.md) - porting ~54k lines of x86_64/aarch64 HOL Light proofs to Lean will also benefit from split extractions
