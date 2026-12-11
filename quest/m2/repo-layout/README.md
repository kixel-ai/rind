# Reorganize repository layout, tooling, docs, and metadata

## Goal

After every child quest merges, verify the reorganized repository layout end-to-end: root holds only standard files (`README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `SECURITY.md`, `LICENSE`, `REVIEW.md`, build/config manifests) and domain directories (`rind/`, `rind-low/` if extracted, `adapters/`, `bindings/`, `fips/`, `tools/`, `docs/`, `nix/`, `proofs/`, `thirdparty/`, `benchmarks/`, `site/`, `quest/`, `supply-chain/`), no orphaned references to old paths (`sh/`, `admin/`, `patch/`, root docs, or flat root crate paths) remain, and `just ci --all`, `quest check`, `site/` link checks, and tool test suites pass cleanly.

Non-goals: changing any published crate name or public API, duplicating [m0/dev-speed](/quest/m0/dev-speed/README.md) or [quest-task-cache](/quest/m0/quest-task-cache.md), or normalizing `rind/src/`'s internal `high/` facade layering (avoiding Aeneas/Charon path churn).

## Plan

Closing verification steps once all children land:

- Grep the repository (code, scripts, workflows, Nix files, docs, `site/inputs.txt`, `.claude/`, `quest/`) for stale references to `sh/`, `admin/`, `patch/fixture`, `benchmarks/verified.toml`, and moved root `.md` or crate paths, fixing any leftovers.
- Update `CONTRIBUTING.md`, `AGENTS.md`, and `docs/architecture.md` so their directory maps accurately match the final tree (and resolve `CONTRIBUTING.md:8`'s stale pointer to nested instructions by either removing it or documenting actual `.claude/rules/` files).
- Run `just ci --all`, `quest check`, `pytest`, and shell tool tests (`tools/ci/test-*.sh`), recording the final root-directory layout summary in the closing PR.
