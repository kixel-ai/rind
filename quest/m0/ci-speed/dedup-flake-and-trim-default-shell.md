# [S] Deduplicate flake.lock inputs and trim devShells.default

## Goal

Collapse duplicate Nix flake inputs in `flake.lock` (from 19 nodes down to ~9, eliminating 4 copies of `rust-overlay`) and remove `valgrind` from `devShells.default` (already provided by `devShells.ctgrind`), shrinking the default shell closure cached and downloaded by CI and local `nix develop` without breaking `lints.yml`, `just ci`, or `rustfmt-unstable`.

Non-goals: editing `kixel-ai/swole` (upstream tracking is [kixel-ai/swole#446](https://github.com/kixel-ai/swole/issues/446)), dropping `.rustfmt.unstable.toml` or `rustfmt-unstable`, removing `rustPlatform.bindgenHook`, `openssl`, or `pkg-config` from `devShells.default` (`lints.yml:42`'s `cargo clippy --workspace --all-targets` and `sh/dispatch.sh`'s `rs-extended` build `rind-bench` and `rind-bench-boring` in the default shell), or duplicating drop-unused-msrv-shells-and-trim-nix-cache.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` dependency audit; refined in review): ✅ deduplicate `flake.lock` via `.follows` on `rust-overlay` and `swole` immediately without waiting on [kixel-ai/swole#446](https://github.com/kixel-ai/swole/issues/446), remove `valgrind` from `devShells.default` (already in `.#ctgrind`), and keep `rustfmt-unstable`, `.rustfmt.unstable.toml`, `rustPlatform.bindgenHook`, `openssl`, and `pkg-config` in `devShells.default` so workspace clippy and `rs-extended` over `rind-bench`/`rind-bench-boring` keep compiling (rejected: dropping `rustfmt-unstable`; removing `bindgenHook`/`openssl` without moving bench crates out of the workspace default shell).

Implementation:

1. **Deduplicate `flake.nix` inputs and refresh `flake.lock`**:
   - Point `rust-overlay.follows = "quest/rust-overlay"` (replacing its standalone `url` + `nixpkgs.follows`).
   - Add `swole.inputs.quest.follows = "quest"`, `swole.inputs.nixpkgs.follows = "nixpkgs"`, `swole.inputs.flake-utils.follows = "flake-utils"`, and `swole.inputs.rust-overlay.follows = "rust-overlay"` so `flake.lock` holds one copy each of `quest`, `nixpkgs`, `flake-utils`, `systems`, and `rust-overlay`.
   - Run `nix flake update` (or `nix flake lock`) and verify `nix flake check` and `nix build .#swole` still evaluate and build cleanly.
2. **Trim `valgrind` from `devShells.default` (`flake.nix`)**:
   - Remove the Linux-only `valgrind` package from `devShells.default` (`flake.nix:914-917`); `devShells.ctgrind` already carries it.
   - Keep `rustfmt-unstable`, `rustPlatform.bindgenHook`, `cmake`, `pkg-config`, `openssl`, and `perl` in `devShells.default` (required by `lints.yml` and `rs-extended`).
   - Update comments in `flake.nix` and any `CONTRIBUTING.md` / `sh/` instructions that assumed `valgrind` lives in `devShells.default` so they point to `.#ctgrind`.
3. **Verify**:
   - Confirm `flake.lock` node count drops to ~9 with a single `rust-overlay` node.
   - Run `nix develop --command just ci` and `nix develop --command cargo clippy --workspace --all-targets --locked -- --deny warnings`, and verify `.#bench` and `.#ctgrind` still evaluate cleanly.

## Related

- [Delete crabgrind and use internal Valgrind client requests](/quest/m2/delete-crabgrind.md) - removes `LIBCLANG_PATH` and `pkg-config` from `devShells.ctgrind`
- [kixel-ai/swole#446](https://github.com/kixel-ai/swole/issues/446) - upstream `swole` tracking for `rust-overlay.follows`
