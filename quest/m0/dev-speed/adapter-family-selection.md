# [S] Scope adapter test runs by primitive family in admin/test-scope.toml and sh/select.sh

## Goal

Add a checked family-to-adapter table in `admin/test-scope.toml` consumed by `sh/select.sh` so a private edit inside one `rind` primitive family (for example, `mlkem`) builds and tests only the downstream adapters that actually use that family instead of all 20 workspace adapters, eliminating most of the merge-queue and local `just ci` adapter blast radius without splitting `mid`/`high` into five new crates.io packages.

Non-goals: skipping adapters when a public signature, manifest, `Cargo.lock`, or shared file (outside any single family) changes; skipping any adapter in nightly `just ci --all` or release checks.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan` review): ✅ adopt a family-to-adapter selection map in `admin/test-scope.toml` / `sh/select.sh` instead of splitting `mid`/`high` into five published family crates up front (rejected: splitting `rind-sym`/`ec`/`rsa`/`pq`/`protocols` before measuring the cheaper wins).

Measured baseline (2026-12-10):
- Editing one private file in `rind/src/mid/mlkem.rs` caused merge-queue [run 48585878838](https://github.com/kixel-ai/rind/actions/runs/48585878838) to compile and test **all 20 workspace crates** (`check rs` = 142s), even though `rind-digest`, `rind-aead`, `rind-signature`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-str0m`, `rind-dimpl`, `rind-object-store`, and `rind-rand-core` do not call ML-KEM.

Implementation guidance:
1. **Add `[adapters]` table to `admin/test-scope.toml`:** map each `rind-<consumer>` workspace crate to the list of `rind` families it uses (or `["*"]` for broad adapters like `rind-aws-lc-rs`, `rind-ring`, `rind-openssl`, `rind-rustls`, `rind-fips`, `rind-python`, `rind-dart` that touch many families, and exact subsets for narrow ones such as `rind-digest -> ["hash", "sha3"]`, `rind-aead -> ["aes", "chacha"]`, `rind-kem -> ["mlkem", "curve25519", "sha3"]`, `rind-signature -> ["p256", "p384", "p521", "curve25519", "rsa", "mldsa", "slhdsa"]`, `rind-rand-core -> ["shared"]`, etc.).
2. **Validate completeness in `admin/test-scope check`:** fail unless every workspace crate depending on `rind` appears in `[adapters]`, and verify each narrow adapter's actual `rind::*` imports in its `src/` match its declared families (preventing silent under-selection when an adapter adds a new primitive).
3. **Consume the map in `sh/select.sh`:** when a diff touches `rind/src/{low,mid,high}/`, belongs strictly to known families, and changes no public signature (or `rind/Cargo.toml` / `Cargo.lock`), select `rind` plus only the adapters whose `[adapters]` entry intersects the touched families (plus any crate directly changed outside `rind`). Keep full `--workspace` / all-dependents selection when public signatures, shared files, manifests, or lockfiles change, and always under `--all`.
4. **Validation:** add unit/dispatch tests in `sh/test-dispatch.sh` and `admin/test-scope check` verifying that a private edit to `rind/src/mid/mlkem.rs` selects `rind`, `rind-kem`, and the broad adapters while skipping `rind-digest`, `rind-aead`, `rind-signature`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-str0m`, `rind-dimpl`, `rind-object-store`, and `rind-rand-core`, while a public signature edit still selects all dependents; record before/after crate count and compile time in the PR body.

## Related

- [Extract rind/src/low into a single internal rind-low crate](/quest/m0/dev-speed/extract-rind-low.md) - complements adapter scoping with compile-time isolation of `low`
- [kixel-ai/quest#1787](https://github.com/kixel-ai/quest/issues/1787) - general fine-grained test-impact selection in `quest test`
