# [S] Mark sunsetted packages deprecated on pub.dev, PyPI, and crates.io

## Goal

Every package removed by this epic that was already published to a public registry (`rind` and `rind_cryptography` on pub.dev; `pyrind` and `pyrind-cryptography` on PyPI; `rind-openmls`, `rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, and `rind-rand-core` on crates.io) displays a deprecation or discontinued notice pointing users to open an issue at `https://github.com/kixel-ai/rind/issues` if they want support revived, while leaving already-published versions downloadable so existing builds do not break.

Non-goals: yanking working published versions or deleting GitHub release history.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ drive Chrome (using the `browser` skill) to mark the removed registry packages deprecated/discontinued with a link to `https://github.com/kixel-ai/rind/issues` if someone wants them back (rejected: skipping registry cleanup).

Registry steps (drive the maintainer's logged-in Chrome via `agent-browser` / the `browser` skill, stopping to ask if a sign-in or 2FA prompt appears):

- **pub.dev** (`rind`, `rind_cryptography`): open each package's Admin tab (`https://pub.dev/packages/rind/admin` and `https://pub.dev/packages/rind_cryptography/admin`), mark the package discontinued, and confirm the package page shows the discontinued badge.
- **PyPI** (`pyrind`, `pyrind-cryptography`): open each project's Manage -> Settings page (`https://pypi.org/manage/project/pyrind/settings/` and `https://pypi.org/manage/project/pyrind-cryptography/settings/`) and archive the project so PyPI displays the archived/unmaintained banner. If an explanation or replacement note is needed beyond archival, verify the repository URL points to `https://github.com/kixel-ai/rind/issues`.
- **crates.io** (`rind-openmls`, `rind-digest`, `rind-aead`, `rind-kem`, `rind-signature`, `rind-rand-core`): check crates.io's crate settings in Chrome; because crates.io has no web UI deprecation toggle (only yank/owner controls), add a prominent deprecation notice pointing to `https://github.com/kixel-ai/rind/issues` in each crate's latest GitHub release notes (never yanking working versions).
- Verify each package's public page on pub.dev, PyPI, and crates.io shows the discontinued/archived/deprecation status.

## Required

- [Remove rind-dart and rind_cryptography](/quest/m0/slim-down/remove-dart.md) - Dart packages removed from the repo
- [Remove rind-python (pyrind and pyrind-cryptography)](/quest/m0/slim-down/remove-python.md) - Python packages removed from the repo
- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - unused Rust adapters removed from the repo
