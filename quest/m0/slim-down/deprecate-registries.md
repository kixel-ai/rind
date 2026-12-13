# [M] Mark sunsetted packages deprecated on pub.dev, PyPI, crates.io, and GitHub Releases, and publish no-fix advisories

## Goal

Warn users of discontinued packages on pub.dev, PyPI and GitHub Releases and through RustSec for crates.io. Point users to [rind issues](https://github.com/kixel-ai/rind/issues) to request renewed support, using the existing repository link where a registry has no custom notice. Remove automated publishing access for the retired packages. Publish GitHub Security Advisories for the two unresolved findings in published Dart and Python packages from [the audit](https://github.com/kixel-ai/rind/pull/1787).

Keep existing downloads and release history. Never yank versions or ship fixes or metadata releases for retired packages.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ drive Chrome (using the `browser` skill) to mark sunsetted packages discontinued/archived with a link to `https://github.com/kixel-ai/rind/issues` if someone wants them revived (rejected: skipping registry cleanup).

Decided 2026-12-12 (maintainer, /quest-run): adopt quest advise's revisions (archive directly on PyPI, use RustSec unmaintained advisories for crates.io and remove trusted publishers on both). Rejected final metadata releases and a separate release-dependent quest for crates.io banners. The workspace-wide release-plz batch can include unrelated crates, and `sh/release-proved.sh` blocks release commits until `prove.yml` restores Lean. The Python fixes on main still carry version 0.1.1 and must stay unpublished.

Use the browser skill for registry settings. Verify the public notices and links, and check publishing access separately.

- **PyPI** — Remove the `release.yml` trusted publishers for `pyrind` and `pyrind-cryptography`, archive each in Settings and verify the archived banner and Repository link.
- **crates.io** — All six crates now require trusted publishing with no publishers configured. Chrome confirmed that crates.io blocks new versions. Submit RustSec `unmaintained` advisories for `rind-openmls`, `rind-digest`, `rind-aead`, `rind-kem`, `rind-signature` and `rind-rand-core` with the issues link. Verify the RustSec entries.
- **pub.dev** — [rind](https://pub.dev/packages/rind) and [rind_cryptography](https://pub.dev/packages/rind_cryptography) show Discontinued and link to the issue tracker. GitHub Actions and Google Cloud publishing are off for both. The GitHub `pub.dev` environment still admits the two old tag patterns, but neither package trusts it and no workflow uses it.
- **GitHub Releases** — [rind-openssl-v3.0.0](https://github.com/kixel-ai/rind/releases/tag/rind-openssl-v3.0.0) now has a discontinuation banner and issues link. The original notes and four assets remain.
- **GitHub Security Advisories** — Both existing reports were reopened and updated with no patched release. Set severity, publish and verify both public pages.
  - Dart `rind` through 0.2.0 frees native staging buffers without wiping secrets. Advise migration or treating Dart FFI secret buffers as unwiped.
  - PyPI `pyrind-cryptography` through 0.1.1 accepts duplicate GCM tags and coerces non-buffer inputs in CBC, GCM and KDF calls. Recommend migrating to pyca/cryptography.

## Waiting

- Maintainer (action): Chrome reached the PyPI login screen. Sign in with 2FA and open [pyrind](https://pypi.org/manage/project/pyrind/settings/) and [pyrind-cryptography](https://pypi.org/manage/project/pyrind-cryptography/settings/). For each, remove the kixel-ai/rind `release.yml` publisher in Publishing, then choose Archive project in Settings. Verify no publisher remains and each public project shows Archived and links to the repository.
- Maintainer: Authorize posting the six unmaintained notices to [RustSec](https://github.com/RustSec/advisory-db) outside the approved GitHub organizations?
  - Authorize one PR (Recommended) - include one advisory per crate, cite this retirement and link to rind issues for revival requests.
  - Submit manually - provide the RustSec PR link for verification.
- Maintainer: GitHub requires a severity to publish the [Dart advisory](https://github.com/kixel-ai/rind/security/advisories/GHSA-wxhc-697f-m5h5). Which rating should it use?
  - Low (Recommended) - recovering residual bytes requires separate access to process memory. No disclosure was observed.
  - Medium - give greater weight to the sensitivity of residual key material.
- Maintainer: GitHub requires a severity to publish the [Python advisory](https://github.com/kixel-ai/rind/security/advisories/GHSA-m2cq-rfwr-3644). Which rating should it use?
  - Low (Recommended) - impact depends on conflicting or invalid caller inputs and authentication still runs.
  - Medium - give greater weight to silent processing of unintended data.

## Related

- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - removes Python binding from the repo
- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - removes unused Rust adapters from the repo
