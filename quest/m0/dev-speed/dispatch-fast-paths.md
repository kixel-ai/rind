# [M] Fast-path sh/dispatch.sh checks, ARM64 linker, and lazy flake.nix evaluation

## Goal

Eliminate avoidable startup, formatting, doc, semver-baseline, lint, and linker overhead in `sh/dispatch.sh`, `sh/semver.sh`, `flake.nix`, and workspace config so non-compile overhead drops from ~20-40s to ~2-4s, `aarch64-linux` links with `lld`/`wild` instead of GNU `ld`, and concurrent heavy lanes stop spiking host RAM.

Non-goals: skipping `cargo semver-checks` on changed library sources, weakening nightly `just ci --all` checks, replacing `sh/dispatch.sh` with `quest.toml` (handled by [quest-task-cache](/quest/m0/quest-task-cache.md)), or changing which Rust tests run.

## Plan

Measured baseline (2026-12-10):
- `cargo fmt --check` + `rustfmt-unstable cargo fmt --check`: 1.89s + 1.96s = **3.85s** (214 MiB RSS), parsing all 672k LOC twice including 430k LOC of `@generated` files.
- `cargo semver-checks -p rind`: **15.42s wall, 14.23s CPU, 723 MiB RSS** (rebuilds the baseline rustdoc JSON from scratch on every local `just ci`, ~5.3s per crate).
- `cargo doc -p rind --no-deps`: **7.91s wall, 708 MiB RSS**, unsetting `RUSTC_WORKSPACE_WRAPPER` and triggering 475 MiB of `mbx` remote downloads due to cache-partition mismatch.
- `cargo test -p rind --doc`: **12.02s wall, 513 MiB RSS** (0.60s running doctests; 11.4s rustdoc parsing).
- `check:ledger`: **17s** in merge queue ([run 48585878838](https://github.com/kixel-ai/rind/actions/runs/48585878838)) because edits to `rind/src/low/(x86_64|aarch64)/` run all 4 Python self-test scripts in addition to `admin/lean-modules` and `admin/ledger check`.
- `nix develop --command true`: **3.94s wall, 361 MiB RSS** (eagerly evaluates `msrv-shells` via `builtins.fromTOML` over all 27 manifests).
- `sh/dispatch.sh` `CHECK_JOBS=3` stacks heavy lanes (`rs` 2.5 GiB + `semver` 0.72 GiB) concurrently inside one worktree.
- `aarch64-unknown-linux-gnu` (`mini-public-linux-arm64`) links with GNU `ld` instead of `lld`/`wild`.

Implementation guidance:
1. **Diff-scoped formatting (`sh/dispatch.sh`):** in `just check` and `CHECK_QUEUE=1` (when not `--all` and when `.rustfmt*.toml`, `Cargo.toml`, and `flake.lock` did not change), run `rustfmt --edition 2024 --check` and `rustfmt-unstable --edition 2024 --check --config-path=.rustfmt.unstable.toml` only on changed `.rs` files inside workspace members' crate trees (matching what `cargo fmt` covers, excluding `thirdparty/` and non-member `admin/build-cost-fixtures/*`, and skipping `@generated` files or respecting `#[rustfmt::skip]`). Fall back to full `cargo fmt --check` whenever formatter inputs (`.rustfmt*.toml`, `Cargo.toml`, `flake.lock`) change or under `--all`.
2. **Cache `cargo semver-checks` baseline rustdoc JSON (never skip changed library sources):** keep `cargo semver-checks` enabled whenever any published crate's `src/` or `Cargo.toml` changes (heuristic signature checks miss macro-generated public items like `key_pair!`, private fields removing `Send`/`Sync`, and private fields added to all-public structs). Speed up `sh/semver.sh` by caching the baseline rustdoc JSON per `(package, merge_base_sha, rustc_version)` under `$XDG_CACHE_HOME/rind/semver/` and passing `--baseline-rustdoc <cached.json>` on hits, eliminating repeated 5.3s baseline rebuilds across local `just ci` iterations.
3. **Keep `cargo doc` cache-aligned:** avoid unsetting `RUSTC_WORKSPACE_WRAPPER` in ways that split `mbx` cache keys if `cargo doc` can share metadata, or gate `cargo doc` / `cargo test --doc` cleanly so unchanged doc-only reruns avoid redundant 475 MiB downloads (keeping full `cargo doc` and `cargo test --doc` under `--all`).
4. **Narrow `check:ledger` self-test triggers safely:** split the 2 pure-script self-tests (`lean-modules-test`, `lean-translations-test`) so they run only when `admin/` scripts change, while keeping `prove-fork-dependents-test` (which reads `thirdparty/s2n-bignum`) triggered on `thirdparty/s2n-bignum/` and `admin/`, and keeping `proof-quotes-test` (which reads `rind/src/low/x86_64/aes_gcm_avx.rs` and `proofs/Rind/X86_64/ValeAesGcm.lean`) triggered on `rind/src/low/x86_64/`, `proofs/`, and `admin/` (or make its fixtures self-contained first).
5. **Memory-aware lane concurrency:** keep `rs` in a dedicated heavy slot so lightweight Python/shell lints run alongside `rs` without overlapping a second Cargo/rustdoc lane (`semver` or `site`) concurrently on the same worktree.
6. **Fast linker on `aarch64-linux` & lazy `flake.nix`:** add `lld` (or `wild` once packaged in pinned nixpkgs) for `aarch64-unknown-linux-gnu` in the dev shell / `.cargo/config.toml` (verifying `mbx` cache keys stay clean and cross builds like big-endian PowerPC keep their `fuse-ld=bfd` override). Refactor `flake.nix` so `msrv-shells` does not parse 27 `Cargo.toml` files during `devShells.default` evaluation, and add a `.vscode/settings.json` or documented `rust-analyzer` config excluding `rind-bench`, `fuzz`, and `admin/*` from default IDE indexing.
7. **Validation:** run `sh/test-dispatch.sh`, `just check`, `just ci`, verify edition 2024 files like `rind/src/high/ecdsa.rs` pass diff-scoped `rustfmt` while `thirdparty/` edits remain excluded, verify `sh/semver.sh` catches a simulated macro/trait break and hits the baseline cache on rerun, and record before/after wall/CPU/RSS in the PR body.

## Related

- [Adopt quest.toml task caching for local and merge-queue checks](/quest/m0/quest-task-cache.md) - mirror narrowed triggers and diff-scoped checks in `quest.toml`
- [Inherit runner remote mbx cache and add mbx to aarch64 in queue-build.yml](/quest/m1/queue-mbx-remote-cache.md) - complements ARM64 fast linker on `mini-public-linux-arm64`
- [kixel-ai/dotfiles#861](https://github.com/kixel-ai/dotfiles/issues/861) - eliminates remaining `nix develop` eval overhead across repos
