# [L] Extract rind tests and heavy differential oracles into unpublished crates

## Goal

Move `rind`'s 60+ dev-dependencies and differential/integration test suites out of `rind` into unpublished workspace crates (`rind-tests` for fast core/vector/property tests and `rind-oracles` for heavy transitive differential oracles like `rs-matter-sc`, `akd_core`, `hpke-rs`, and duplicated `libcrux-*`), and gate `asm_call!` ABI trampoline expansion behind `--cfg rind_abi_check`, eliminating the 2.51 GiB / 61 CPU-s `rind --lib --test` second compile on everyday edits.

Non-goals: dropping any test vector, differential oracle, or ABI check; changing `rind`'s public API; publishing `rind-tests` or `rind-oracles` to crates.io.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ move tests and 60+ dev-dependencies out of `rind` into unpublished `rind-tests` and `rind-oracles` crates (isolating heavy oracles `rs-matter-sc`, `akd_core`, `hpke-rs`, and duplicated `libcrux-*` in `rind-oracles`, compiled only when those protocol families change or in nightly/full CI), and gate `asm_call!` ABI trampolines behind `--cfg rind_abi_check` (rejected: replacing live `rs-matter-sc`/`akd_core` oracles with golden vectors; keeping all 60+ dev-deps in one `rind-tests` crate).

Measured baseline (2026-12-10):
- `rind --lib` (`clippy-driver`, `opt=1`): 5.62s wall, 13.02s CPU, 1.10 GiB peak RSS.
- `rind --lib --test` (`clippy-driver`, `opt=1`): **18.29s wall, 61.08s CPU, 2.51 GiB peak RSS** (4.7x CPU, 2.3x RAM of `--lib`).
- `rind/Cargo.toml` `[dev-dependencies]` drag in `rs-matter-sc` -> `rs-matter-transport` -> `domain` (DNS, 15.4 MiB) -> `jiff` (11.5 MiB), `akd_core` -> `protobuf`/`protobuf-parse`/`protobuf-codegen` (32.3 MiB), `hpke-rs` -> `k256`, and 2-3 duplicate copies of every `libcrux-*` and `p256`/`p384`/`p521` crate (684 workspace packages total, 918 MiB `target/test-fast` for `-p rind`).
- Under `#[cfg(test)]`, `asm_call!` expands 170 assembly calls through `low::abi::call!` (1,565 LOC), driving a 3x jump in `macro_expand_crate`, `type_check_crate`, and `MIR_borrow_checking`.

Implementation guidance:
1. **Create unpublished `rind-tests/` and `rind-oracles/` workspace members (`publish = false`):**
   - `rind-tests`: holds `rind`'s integration tests (`wycheproof`, `aws_lc`, `cctv`, `cpu`, `debug`, `heap_scratch`, `zeroing`, `spake2plus_entry`, core differential checks against `aws-lc-rs` and lightweight RustCrypto crates).
   - `rind-oracles`: holds the heavy protocol differential tests (`spake2plus` vs `rs-matter-sc`/`matter-crypto`/`pakery`, `vrf` vs `akd_core`/`vrf-rfc9381`, `hpke` vs `hpke-rs`, `xwing` vs `libcrux-kem`/`x-wing`, `oprf`/`opaque` vs `voprf`/`opaque-ke` 0.13 curves, `frost` vs `frost-*`, `blind_rsa` vs `blind-rsa-signatures`, `slh-dsa` vs `fips205`/`slh-dsa`, `libcrux-*` curves).
   - Leave `rind`'s own `[dev-dependencies]` minimal (only what true private-item unit tests need, ideally zero heavy crates; migrate public-API `#[cfg(test)]` tests out of `rind/src/` into `rind-tests`/`rind-oracles`).
2. **Gate `asm_call!` ABI trampolines behind `--cfg rind_abi_check`:**
   - Change `rind/src/low/mod.rs` so `asm_call!` expands to `low::abi::call!` only under `#[cfg(all(test, rind_abi_check))]`, avoiding 170 trampoline macro expansions on every non-assembly edit.
   - Run `RUSTFLAGS='--cfg rind_abi_check' cargo nextest run -p rind --lib` automatically in `sh/dispatch.sh` whenever `rind/src/low/(x86_64|aarch64|arm)/` or `rind/src/low/abi*` changes, and in nightly `check.yml` / `build.yml`.
3. **Wire `sh/select.sh`, `admin/test-scope`, `admin/testing`, `sh/miri.sh`, `sh/wasm.sh`, and `admin/ctgrind`:**
   - Update `sh/select.sh` / `admin/test-scope` so `rind-oracles` is selected only when its covered protocol/primitive families (`spake2plus`, `vrf`, `hpke`, `oprf`, `opaque`, `frost`, `blind_rsa`, `slhdsa`, `curve25519`, `p256`, `mlkem`) or `rind-oracles/` change, or under `--all`, keeping `just check` and unrelated PRs free of building `rs-matter`/`protobuf`/`libcrux` x3.
   - Verify `admin/testing` accounts for the moved tests and `admin/ctgrind` / `sh/miri.sh` / `sh/wasm.sh` / `sanitizers.yml` still execute every required test.
4. **Validation:** verify identical test coverage across `rind` + `rind-tests` + `rind-oracles`, run `just check` and `just ci`, and record before/after `rind --lib --test` CPU, wall time, peak RSS, and `target/test-fast` size in the PR body.

## Required

- [Collapse 101 integration test binaries to ~18 and feature-gate ctgrind binaries](/quest/m0/dev-speed/collapse-test-binaries.md) - consolidates integration test files before relocating them across crates

## Related

- [Split rind assembly backends into target-gated internal crates](/quest/m0/dev-speed/split-rind-asm-crates.md) - next step reducing `rind --lib` itself
