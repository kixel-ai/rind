# [XL] Split rind mid and high layers into family crates behind the rind facade

## Goal

Split `rind`'s `mid/` and `high/` layers into cohesive internal family crates (`rind-sym`, `rind-ec`, `rind-rsa`, `rind-pq`, `rind-protocols`) re-exported verbatim through the unchanged `rind` public facade crate, and point narrow `rind-<consumer>` adapters only at the family crates they use so an edit to one primitive family recompiles ~5-15k LOC (~0.5-1.5s, ~250-400 MiB RSS) and tests only its actual downstream consumers instead of all 20 adapters.

Non-goals: changing any public item, path, feature (`ml-dsa`, `slh-dsa`, `zeroize`), or semver contract of `rind` or any published `rind-<consumer>` adapter; breaking `no_std` or `rind-fips`.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ split `rind` into published internal family crates re-exported by the `rind` facade (rejected: keeping a single published crate; two-stage deferred split).

Measured baseline (2026-12-10):
- Editing one private file in `rind/src/mid/mlkem.rs` triggers `sh/select.sh` in the merge queue ([run 48585878838](https://github.com/kixel-ai/rind/actions/runs/48585878838)) to rebuild and test **all 20 dependent crates** (`check rs` = 142s), even though `rind-digest`, `rind-aead`, `rind-signature`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-str0m`, `rind-dimpl`, `rind-object-store`, and `rind-rand-core` do not use ML-KEM.

Implementation guidance:
1. **Family crate DAG (strictly acyclic, all `#![deny(unsafe_code)]`, `no_std` + `alloc`):**
   - `rind-sym`: digests (`sha1`, `sha2`, `sha3`, `md5`, `blake2b`), `hmac`, `hkdf`, `pbkdf2`, `argon2`, `cipher`, `aead` (AES-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305, QUIC HP), `key_wrap`, `hmac_drbg`, `asn1`/`der` base helpers.
   - `rind-ec`: `p256`, `p384`, `p521`, `x25519`, `ed25519`, `edwards25519`, `ristretto255`, `ecdsa`, `agreement`, `sec1`/`spki`/`pkcs8` EC codecs.
   - `rind-rsa`: `rsa_pub`, `rsa_priv`, `oaep`, `blind_rsa`, RSA signing/verification, `pkcs1`.
   - `rind-pq`: `mlkem`, `xwing` (depends on `rind-sym` + `rind-ec` X25519), `mldsa` (feature-gated `ml-dsa`), `slhdsa` (feature-gated `slh-dsa`).
   - `rind-protocols`: `hpke`, `oprf`/`voprf`, `opaque`, `frost`, `spake2plus`, `vrf`.
   - `rind` (facade): thin re-export crate providing `rind::KeyPair`, `rind::fips`, `zeroize` impls (or trait impls in family crates), and all existing public modules verbatim; verify with `cargo semver-checks` that zero public API changes occur.
   - Where `rind-asm-*` is still large, consider also splitting asm crates along the same family lines (`sym`/`ec`/`rsa`/`pq`) if `rind-asm-*` rebuilds on asm edits remain above target.
2. **Narrow adapter dependencies:** update single-purpose adapters (`rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, `rind-rand-core`, `rind-object-store`, `rind-dimpl`, `rind-str0m`, `rind-rcgen`, `rind-jsonwebtoken`) to depend only on the family crate(s) they actually call (while keeping `rind` for broad adapters like `rind-rustls`, `rind-aws-lc-rs`, `rind-ring`, `rind-openssl`, `rind-fips`). This makes `sh/select.sh` and `quest.toml` automatically skip unrelated adapters in both local `just ci` and the merge queue.
3. **Update tooling, proofs, and release config:**
   - Update `admin/prove` (Charon/Aeneas extractions per family crate, aligning with [split-aeneas-extractions](/quest/m2/split-aeneas-extractions.md)), `admin/structure`, `admin/test-scope.toml` (much simpler once Cargo's own crate graph isolates families), `admin/testing`, `admin/audit`, and `.release-plz.toml`.
   - Ensure `cargo semver-checks --package rind` passes with zero breaking changes against `main`.
4. **Validation:** run `just check`, `just ci`, `just powerset`, `cargo semver-checks`, `admin/prove lean`, and measure before/after wall time, CPU time, peak RSS, and selected downstream adapters for edits in `rind-pq`, `rind-sym`, and `rind-ec`, recording the numbers in the PR body.

## Required

- [Split rind assembly backends into target-gated internal crates](/quest/m0/dev-speed/split-rind-asm-crates.md) - establishes `rind-core` and `rind-asm-*` foundation first

## Related

- [Publish new internal rind workspace crates on crates.io](/quest/m0/dev-speed/publish-internal-crates.md) - required before the next release PR publishes `rind` with these internal crate dependencies
- [Split monolithic Aeneas Funs.lean extractions per algorithm family](/quest/m2/split-aeneas-extractions.md) - natural follow-on once family crates exist
- [kixel-ai/quest#1787](https://github.com/kixel-ai/quest/issues/1787) - finer-grained test-impact selection within each crate
