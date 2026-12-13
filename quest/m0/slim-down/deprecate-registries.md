# [M] Retire registry access and notify users of discontinued packages

## Goal

Warn users of discontinued packages on pub.dev, PyPI and GitHub Releases and through RustSec for crates.io. Point users to [rind issues](https://github.com/kixel-ai/rind/issues) to request renewed support, using the existing repository link where a registry has no custom notice. Remove automated publishing access for the retired packages.

Keep existing downloads and release history. Never yank versions or ship fixes or metadata releases for retired packages.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ drive Chrome (using the `browser` skill) to mark sunsetted packages discontinued/archived with a link to `https://github.com/kixel-ai/rind/issues` if someone wants them revived (rejected: skipping registry cleanup).

Decided 2026-12-12 (maintainer, /quest-run): adopt quest advise's revisions (archive directly on PyPI, use RustSec unmaintained advisories for crates.io and remove trusted publishers on both). Rejected final metadata releases and a separate release-dependent quest for crates.io banners. The workspace-wide release-plz batch can include unrelated crates, and `sh/release-proved.sh` blocks release commits until `prove.yml` restores Lean. The Python fixes on main still carry version 0.1.1 and must stay unpublished.

Decided 2026-12-13 (maintainer, `/quest-run`): ✅ Limit the Dart and Python notices to pub.dev discontinuation and PyPI archival. This supersedes the earlier plan to publish separate GitHub notices for both bindings.

- **PyPI** — On 2026-12-13 the orchestrator removed the `release.yml` trusted publisher from both `pyrind` and `pyrind-cryptography` and archived both projects. Neither has a publisher left. PyPI’s simple API reports both as archived.
- **crates.io** — All six crates now require trusted publishing with no publishers configured. Chrome confirmed that crates.io blocks new versions. The maintainer will submit RustSec `unmaintained` advisories for `rind-openmls`, `rind-digest`, `rind-aead`, `rind-kem`, `rind-signature` and `rind-rand-core` with the issues link. Verify the RustSec entries.
- **pub.dev** — [rind](https://pub.dev/packages/rind) and [rind_cryptography](https://pub.dev/packages/rind_cryptography) show Discontinued and link to the issue tracker. GitHub Actions and Google Cloud publishing are off for both. The GitHub `pub.dev` environment still admits the two old tag patterns, but neither package trusts it and no workflow uses it.
- **GitHub Releases** — [rind-openssl-v3.0.0](https://github.com/kixel-ai/rind/releases/tag/rind-openssl-v3.0.0) now has a discontinuation banner and issues link. The original notes and four assets remain.

## Waiting

- Maintainer (action): Submit the six `unmaintained` notices to [RustSec/advisory-db](https://github.com/RustSec/advisory-db) manually and share the PR link so we can verify all six entries and their links to [rind issues](https://github.com/kixel-ai/rind/issues).

## Related

- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - removes Python binding from the repo
- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - removes unused Rust adapters from the repo
