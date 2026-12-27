# [S] Drop native Windows Charon and Aeneas forks and proof shell

## Goal

Retire the `kixel-ai/charon` and `kixel-ai/aeneas` Windows forks, `admin/windows-shell`, and all Windows proof-runner machinery from `flake.nix`, `admin/`, and documentation, limiting `admin/prove` to Linux (and macOS where supported).

Non-goals: dropping Windows Rust library builds, Windows unit/integration tests in `.github/workflows/build.yml`, or fixing the Windows x64 SHA-2 red-zone bug ([windows-x64-sha2-redzone](/quest/m0/windows-x64-sha2-redzone.md)).

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` first-principles audit): ✅ drop native Windows Charon/Aeneas forks and `admin/windows-shell` — proofs already run on Linux CI and Windows PE/COFF objects are not byte-checked for `✓` anyway (rejected: continuing to maintain two forked proof tools and custom Windows wrapper scripts).

Implementation steps:

1. **Remove Windows proof tooling & pins:**
   - Delete `admin/windows-shell` and `admin/windows/` (`flock`, `python3`, `sitecustomize.py`, etc.).
   - Remove the `kixel-ai/aeneas` Windows tarball URL/hash and `windows-shell` support from `flake.nix`, `admin/prove`, and `admin/lean-modules-test`.
2. **Update docs and upstream tracking:**
   - Delete the "Charon and Aeneas" fork section from `UPSTREAM.md`.
   - Update `CONTRIBUTING.md`, `proofs/README.md`, and `proofs/docs/trust-base.md` to state that `admin/prove` runs on Linux (and macOS for Lean) only.
   - Update [spec-grounding](/quest/m2/tcb/spec-grounding/README.md) `## Hosts` note if it still mentions Windows proof replay.
3. **Verify:**
   - Run `just ci` and `admin/ledger check`.

## Related

- [Fix Windows x64 OpenSSL AVX2 SHA-2 red-zone writes and scope unverified Windows PE/COFF](/quest/m0/windows-x64-sha2-redzone.md) - runtime Windows safety fix remains in `m0`
