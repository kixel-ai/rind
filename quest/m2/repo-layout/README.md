# Reorganize repository layout, tooling, docs, and metadata

## Goal

After every child quest merges, verify the reorganized repository layout end-to-end: root holds only standard files (`README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `SECURITY.md`, `LICENSE`, `REVIEW.md`, build/config manifests) and domain directories (`rind/`, `rind-low/` if extracted, `adapters/`, `bindings/`, `fips/`, `tools/`, `docs/`, `proofs/`, `thirdparty/`, `benchmarks/`, `site/`, `quest/`, `supply-chain/`, plus `admin/logo.png` retained solely for already-published crates.io/docs.rs URLs), no orphaned references to old paths (`sh/`, former `admin/` scripts, `patch/`, moved root docs, or flat root crate paths) remain, and `just ci --all`, `quest check`, `site/` link checks, and tool test suites pass cleanly.

Non-goals: changing any published crate name or public API, splitting `flake.nix` or the Bash/Python script monoliths (deferred unless concrete pain remains after `m0/quest-task-cache` and the moves land), duplicating [m0/dev-speed](/quest/m0/dev-speed/README.md) or [quest-task-cache](/quest/m0/quest-task-cache.md), or normalizing `rind/src/`'s internal `high/` facade layering (avoiding Aeneas/Charon path churn).

## Plan

Closing verification steps once all children land:

- Grep the repository (code, scripts, workflows, `flake.nix`, docs, `site/inputs.txt`, `.claude/`, `quest/`) for stale references to `sh/`, moved `admin/` paths (everything except the preserved `admin/logo.png`), `patch/fixture`, `benchmarks/verified.toml`, and moved root `.md` or crate paths, fixing any leftovers.
- Update `CONTRIBUTING.md`, `AGENTS.md`, and `docs/architecture.md` so their directory maps accurately match the final tree (and resolve `CONTRIBUTING.md:8`'s stale pointer to nested instructions by either removing it or documenting actual `.claude/rules/` files).
- Run `just ci --all`, `quest check`, and tool test suites, recording the final root-directory layout summary in the closing PR.
