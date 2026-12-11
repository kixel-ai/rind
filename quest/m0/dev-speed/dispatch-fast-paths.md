# [M] Fast-path sh/dispatch.sh checks, ARM64 linker, and lazy flake.nix evaluation

## Goal

Eliminate avoidable startup, formatting, doc, semver, lint, and linker overhead in `sh/dispatch.sh`, `flake.nix`, and workspace config so non-compile overhead drops from ~20-40s to ~2-3s, `aarch64-linux` links with `lld`/`wild` instead of GNU `ld`, and concurrent heavy lanes stop spiking host RAM.

Non-goals: weakening nightly `just ci --all` checks, replacing `sh/dispatch.sh` with `quest.toml` (handled by [quest-task-cache](/quest/m0/quest-task-cache.md)), or changing which Rust tests run.

## Plan

Measured baseline (2026-12-10):
- `cargo fmt --check` + `rustfmt-unstable cargo fmt --check`: 1.89s + 1.96s = **3.85s** (214 MiB RSS), parsing all 672k LOC twice including 430k LOC of `@generated` files.
- `cargo semver-checks -p rind`: **15.42s wall, 14.23s CPU, 723 MiB RSS** (builds rustdoc JSON twice even on private-only edits).
- `cargo doc -p rind --no-deps`: **7.91s wall, 708 MiB RSS**, unsetting `RUSTC_WORKSPACE_WRAPPER` and triggering 475 MiB of `mbx` remote downloads due to cache-partition mismatch.
- `cargo test -p rind --doc`: **12.02s wall, 513 MiB RSS** (0.60s running doctests; 11.4s rustdoc parsing).
- `check:ledger`: **17s** in merge queue ([run 48585878838](https://github.com/kixel-ai/rind/actions/runs/48585878838)) because edits to `rind/src/low/(x86_64|aarch64)/` run all 5 Python self-test scripts in addition to `admin/ledger check`.
- `nix develop --command true`: **3.94s wall, 361 MiB RSS** (eagerly evaluates `msrv-shells` via `builtins.fromTOML` over all 27 manifests).
- `sh/dispatch.sh` `CHECK_JOBS=3` stacks heavy lanes (`rs` 2.5 GiB + `semver` 0.72 GiB) concurrently inside one worktree.
- `aarch64-unknown-linux-gnu` (`mini-public-linux-arm64`) links with GNU `ld` instead of `lld`/`wild`.

Implementation guidance:
1. **Diff-scoped formatting (`sh/dispatch.sh`):** in `just check` and `CHECK_QUEUE=1` (when not `--all`), run `rustfmt --check` and `rustfmt-unstable --check` directly on changed `.rs` files (filtering out `@generated` files or respecting `#[rustfmt::skip]`) instead of scanning the entire 672k-LOC workspace twice. Keep full `cargo fmt --check` under `--all`.
2. **Signature-gated `semver` and `doc` checks:** reuse `admin/test-scope`'s `changes_signature` check (extended cleanly to any published crate's `src/`) to skip `cargo semver-checks` when a PR alters no `pub` item, trait, enum, or `impl` header (and manifest version/features are unchanged). For `cargo doc` in `just ci`, keep `RUSTC_WORKSPACE_WRAPPER` consistent or run `cargo doc` / `cargo test --doc` only when doc comments (`///`, `//!`, `#[doc`), `README.md`, or public items changed (keeping full runs under `--all`).
3. **Avoid duplicate `nextest` Cargo invocation for `admin/test-scope units`:** verify unit test names from `cargo nextest run`'s JUnit XML / `--message-format` output or only run `cargo nextest list` when `rind/src/` adds, removes, or renames `fn ` lines inside `#[cfg(test)]`.
4. **Narrow `check:ledger` triggers:** split the 5 Python self-test scripts (`lean-modules-test`, `lean-translations-test`, `proof-quotes-test`, `prove-fork-dependents-test`) so they run only when `admin/` scripts change, while `rind/src/low/(x86_64|aarch64)/` edits run only the fast checks that actually inspect Rust/Lean consistency.
5. **Memory-aware lane concurrency:** keep `rs` in a dedicated heavy slot (or default `CHECK_JOBS` to run lightweight Python/shell lints alongside `rs` without overlapping a second Cargo/rustdoc lane such as `semver` or `site` concurrently on the same worktree).
6. **Fast linker on `aarch64-linux` & lazy `flake.nix`:** add `lld` (or `wild` once packaged in pinned nixpkgs) for `aarch64-unknown-linux-gnu` in the dev shell / `.cargo/config.toml` (verifying `mbx` cache keys stay clean and cross builds like big-endian PowerPC keep their `fuse-ld=bfd` override). Refactor `flake.nix` so `msrv-shells` does not parse 27 `Cargo.toml` files during `devShells.default` evaluation, and add a `.vscode/settings.json` or documented `rust-analyzer` config excluding `rind-bench`, `fuzz`, and `admin/*` from default IDE indexing.
7. **Validation:** run `sh/test-dispatch.sh`, `just check`, `just ci`, and measure before/after wall/CPU/RSS on a single-file private `rind` edit, recording numbers in the PR body.

## Related

- [Adopt quest.toml task caching for local and merge-queue checks](/quest/m0/quest-task-cache.md) - mirror narrowed triggers and diff-scoped checks in `quest.toml`
- [Inherit runner remote mbx cache and add mbx to aarch64 in queue-build.yml](/quest/m1/queue-mbx-remote-cache.md) - complements ARM64 fast linker on `mini-public-linux-arm64`
- [kixel-ai/dotfiles#861](https://github.com/kixel-ai/dotfiles/issues/861) - eliminates remaining `nix develop` eval overhead across repos
