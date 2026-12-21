# [M] Fix AArch64 ctgrind adapter builds failing to load time_macros

## Goal

Isolate why default AArch64 Linux `ctgrind` adapter builds (`sh/subshell.sh ctgrind -- admin/ctgrind adapters ...`) fail with `E0463` loading `time_macros` for `time` under shared compilation caching, fix the cache-key, shell, or invalidation boundary so default builds succeed on both clean and warm target directories without any Cargo profile override, and add an AArch64 adapter compile regression fixture that fails if a cached proc-macro cannot load its matching dependency metadata.

Non-goals: working around the failure by adding a Cargo profile override (such as `profile.test.package.time-macros.debug=1`) to `Cargo.toml` or `admin/ctgrind`, disabling `mbx` globally, or changing `admin/ctgrind`'s Valgrind test coverage.

## Plan

Settled 2026-12-21 (maintainer, `/quest-import` for [#2437](https://github.com/kixel-ai/rind/issues/2437)): ✅ isolate proc-macro (`time_macros`) cache metadata and invalidation behavior across clean/warm target directories and tool versions (`sh/subshell.sh ctgrind`, `admin/ctgrind`), fix the root cause at the cache-key or invalidation boundary, and add an AArch64 adapter compile regression fixture so default builds succeed without profile overrides (rejected: masking the failure with a `profile.test.package.time-macros.debug=1` override or leaving the issue uninvestigated).

Observed failure (while checking [kixel-ai/rind#2406](https://github.com/kixel-ai/rind/pull/2406) on AArch64 Linux with `sh/subshell.sh ctgrind`, Rust 1.98.1, and `mbx 2.4.0`):
- `sh/subshell.sh ctgrind -- admin/ctgrind adapters -p rind aes_cbc` (which selects no adapter tests and runs `cargo nextest run --workspace --exclude rind --exclude rind-tests --lib --test it --features rind/__ctgrind "$@"` at `admin/ctgrind:139-141`) failed with `E0463` for `time` (`0.3.55`) in `asn1-rs` (`0.7.2`) and intermittently `rcgen` (`0.14.11`) in `rind-rcgen`, even in a fresh target directory with shared compilation caching (`mbx`).
- Compiling a standalone `extern crate time;` against the produced `libtime-*.rlib` and matching `deps/` directory reported that `rustc` could not find `time_macros` (`0.2.32`) required by `time`, even though `libtime_macros-*.so` was present in `deps/`.
- Passing `--config 'profile.test.package.time-macros.debug=1'` forced a rebuild of `time-macros` and let the adapter build succeed.

Investigation and implementation guidance:
1. **Reproduce and isolate cache metadata vs nondeterminism:** on AArch64 Linux, reproduce `sh/subshell.sh ctgrind -- admin/ctgrind adapters -p rind aes_cbc` across clean and warm target directories (`mbx` enabled vs bypassed with an isolated `CARGO_TARGET_DIR` and uncached `rustc`). Record `rustc -vV`, `mbx --version`, `mbx stats`, the exact `rustc` flags (`-C metadata`, `-C extra-filename`, `-C debuginfo`, `--extern`), and the crate SVH / metadata hashes embedded in `libtime-*.rlib` and `libtime_macros-*.so`.
2. **Compare rebuild boundaries and shell/profile inputs:** compare a forced rebuild of `time-macros` alone against a full clean dependency rebuild. Check how `[profile.dev]` (`debug = "line-tables-only"`, `Cargo.toml:36-39`) and `[profile.dev.build-override]` (`debug = false`, `Cargo.toml:53-57`) interact with `flake.nix`'s `devShells.ctgrind` (`rust-stable.minimal`, `flake.nix:1104-1114`), `mkDevShell`'s `mbx-shim` (`flake.nix:688-713`), and `sh/subshell.sh` (`dev-shell-exec` vs `nix develop .#ctgrind`, `sh/subshell.sh:25-36`).
3. **Fix at the root boundary:** repair the cache-key, shell environment, or invalidation mismatch rather than adding a profile override. If the root cause is an `mbx` bug outside this repository, search open issues in `kixel-ai/dotfiles` and `mbx`'s upstream, file an issue with the minimal reproducer, and track the upstream fix cleanly instead of shipping a `Cargo.toml` or `admin/ctgrind` profile override.
4. **Add an AArch64 adapter compile regression fixture:** add a compile regression check covering `sh/subshell.sh ctgrind` adapter compilation (exercising `time` / `time_macros` consumers such as `rind-rcgen` / workspace adapters, which `sh/dispatch.sh:425-429`'s `rs-extended` check currently omits) that fails if a cached proc-macro cannot load its matching dependency metadata.
5. **Validation:** verify on AArch64 Linux that `sh/subshell.sh ctgrind -- admin/ctgrind adapters -p rind aes_cbc` and the new regression fixture pass on both clean and warm target directories with default settings (no profile override), confirm the fixture fails against the broken metadata pairing, and run `just check` and `just ci`.

## Hosts

- linux - `admin/ctgrind` uses Linux Valgrind
- aarch64 - reproduces the AArch64 `ctgrind` adapter build failure
- nix - enters `flake.nix`'s `ctgrind` dev shell via `sh/subshell.sh ctgrind`

## Closes

- [#2437](https://github.com/kixel-ai/rind/issues/2437)

## Related

- [Stop the merge queue's mbx builds starting from a cold target](/quest/m0/dev-speed/queue-cold-targets.md) - shared `mbx` target and cache-invalidation behavior
