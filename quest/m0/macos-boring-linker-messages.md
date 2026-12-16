# [XS] Allow linker_messages on rind-bench-boring for macOS rs-extended

## Goal

Keep `rs-extended` (`just ci`) green on macOS (`mini`) when building unpublished `rind-bench-boring` without relaxing `CARGO_BUILD_WARNINGS=deny` on any published crate, by allowing `linker_messages` narrowly on `rind-bench-boring` and documenting the upstream `boring-sys` bug in `UPSTREAM.md`.

Non-goals: forking `boring-sys` via `[patch.crates-io]`; filing an upstream issue on `cloudflare/boring` (outside authorized orgs).

## Plan

Decided 2026-12-16 (maintainer, `/quest-import`): ✅ allow `linker_messages` narrowly on unpublished `rind-bench-boring` (`[lints.rust] linker_messages = "allow"`) and document the upstream `cloudflare/boring` bug in `UPSTREAM.md` (rejected: forking `boring-sys` via `[patch.crates-io]`; closing without fix).

- Root cause: `boring-sys` 5.6.1 emits `-L .../out/build/lib` and `-L .../out/build/crypto` search paths that do not exist in its CMake output directory. Apple `ld` warns on missing `-L` directories, and Rust 1.98's default-on `linker_messages` lint turns that into an error under `rs-extended`'s `CARGO_BUILD_WARNINGS=deny` (Linux GNU `ld` ignores missing `-L` directories).
- Add `[lints.rust]` with `linker_messages = "allow"` to `rind-bench-boring/Cargo.toml` alone, with a comment naming its `UPSTREAM.md` entry. Leave `CARGO_BUILD_WARNINGS=deny` and `linker_messages` untouched on every published crate and every other workspace member.
- Add an entry under `## Dependencies` in `UPSTREAM.md` documenting what breaks, how to reproduce on macOS, the narrow `[lints.rust]` workaround in `rind-bench-boring/Cargo.toml`, `Reported: no` (`cloudflare/boring` is outside authorized orgs), and when it goes (`boring-sys` stops emitting nonexistent `-L` directories).
- Verify on macOS (`mini`): reproduce the `linker_messages` error on a clean `rind-bench-boring` build before the edit, then confirm `just ci` (`rs-extended`, including `CARGO_BUILD_WARNINGS=deny cargo build -p rind-bench-boring --all-targets --locked --profile test-fast`) passes on a clean build and that a built benchmark binary executes a smoke case.

## Hosts

- macos - reproduces Apple `ld`'s `linker_messages` warning and verifies `rs-extended` on `mini`

## Closes

- [#2092](https://github.com/kixel-ai/rind/issues/2092)
