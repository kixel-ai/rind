# [S] Raise rind-object-store MSRV to 1.95 and bump object_store to 0.14.3

## Goal

`rind-object-store` declares `rust-version = "1.95"` (matching `object_store 0.14.3`'s MSRV per `docs/stability.md`), `Cargo.lock` updates `object_store` to `0.14.3`, and `flake.nix` provides the `msrv-1_95` dev shell that `sh/tasks/msrv.sh` checks, so crates.io consumers on Rust 1.90 are no longer advertised a broken MSRV.

Non-goals: raising the workspace MSRV (`1.90`) for `rind` or any other adapter, or changing `sh/adapter-versions.sh` to accept upper-bounded version ranges.

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` PR audit): ✅ raise `rind-object-store`'s `rust-version` to `1.95` and bump `Cargo.lock` to `object_store 0.14.3`, following `docs/stability.md`'s rule that an adapter whose upstream needs a newer Rust declares that version instead (rejected: relaxing `sh/adapter-versions.sh` to cap `object_store = ">=0.14.0, <0.14.3"` on Rust 1.90).

Root cause: `object_store 0.14.3` requires Rust `1.95`. [#2967](https://github.com/kixel-ai/rind/pull/2967) held `object_store` at `0.14.2` in workspace `Cargo.lock` while leaving `object_store = "0.14"` uncapped in `rind-object-store/Cargo.toml:22` alongside `rust-version.workspace = true` (`1.90`). Because Cargo ignores library `Cargo.lock` files on publish, downstream Rust 1.90 users installing `rind-object-store` from crates.io would resolve `0.14.3` and fail to compile.

Implementation steps:
1. Set `rust-version = "1.95"` in `rind-object-store/Cargo.toml` (replacing `rust-version.workspace = true`) and remove the stale `Cargo.lock` hold comment above `object_store`.
2. Run `cargo update -p object_store --precise 0.14.3` (confirming `sh/cooldown.sh` and `cargo vet --locked` pass).
3. Add the `msrv-1_95` dev shell to `flake.nix` so `sh/tasks/msrv.sh:34` checks `rind-object-store` on Rust `1.95` while the rest of the workspace stays checked on `1.90`.
4. Verify with `CHECK_MODULES=msrv just ci`, `admin/adapter-api`, `sh/adapter-versions.sh`, and `just ci`.
