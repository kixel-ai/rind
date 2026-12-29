# [S] Keep queue Nix dev-shell caches, batch subshells, and collapse serial Cargo passes

## Goal

Trim merge-queue latency, `just ci` wall time, and redundant CI CPU usage without weakening any check or queue freshness guarantee:

- Stop deleting Quest's `dev-shell-env` and `dev-shell-drv` caches on every merge-queue candidate in `sh/ci.sh` (keep deleting `$cache/tasks` so queue tasks still re-run fresh, while reusing cached Nix dev-shell environments whenever `flake.nix`/`flake.lock` did not change).
- Batch repeated `sh/subshell.sh` / `nix develop` invocations in `sh/tasks/msrv.sh` (4× `.#msrv`), `sh/tasks/rs-extended.sh` (2× `.#ctgrind`), `sh/tasks/win64-stack.sh` (2× `.#ct-vartime`), and `sh/tasks/vartime.sh` (2× `.#ct-vartime`), and export the dev-shell environment once per job in `.github/workflows/build.yml` and `.github/workflows/sanitizers.yml` instead of invoking `nix develop` on every step.
- Switch `sh/tasks/cross.sh`'s 5 `no_std` targets (which currently run separate `cargo clippy` and `cargo build` commands for each target) to `clippy_wrapper` (`RUSTC_WORKSPACE_WRAPPER=clippy-driver`) so each `no_std` target lints and builds in a single Cargo pass.
- Parallelize `admin/ct-vartime`'s 6 already-isolated `--target-dir target/ct-vartime/<dirname>` Cargo build groups.
- Split `admin/audit-test` out of `[tests.audit]` in `quest.toml` so routine `**/*.rs` and `quest/` PRs run only `admin/audit check` rather than script self-tests, and cache/avoid repeated `cargo install` builds in hosted CI matrices (`build.yml` `android` `cross`, `fuzz.yml` `cargo-fuzz`, `bench.yml` `cargo-swole`).

Non-goals: weakening merge-queue task freshness (`$cache/tasks` remains cleared per candidate), dropping any feature-subset lint row in `sh/tasks/nostd.sh` (whose 5 clippy rows test distinct subsets rather than duplicating a 1:1 build), duplicating `/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md` (PR `#3092`), changing runner trust boundaries, or touching `kixel-ai/quest`.

## Plan

Evidence from the 2026-12-28 resource-waste and concurrency audit:

- `sh/ci.sh` (the `fresh` cleanup block before `exec quest test`) runs `rm -rf "$cache/tasks" "$cache/dev-shell-env" "$cache/dev-shell-drv"` on every `CHECK_QUEUE=1` GitHub Actions run (`queue-build.yml`), discarding cached Nix dev-shell envs even when the flake is untouched.
- `sh/tasks/msrv.sh` spawns `nix develop .#msrv` 4 separate times; `rs-extended.sh`, `win64-stack.sh`, and `vartime.sh` each enter the same named subshell twice; `build.yml` (`linux` job) and `sanitizers.yml` (`asan` and `tsan` jobs) invoke `nix develop` on every workflow step.
- `sh/tasks/cross.sh` runs separate `cargo clippy` and `cargo build` commands for each of 5 `no_std` targets (10 serial invocations), whereas `sh/tasks/rs.sh` already uses `clippy_wrapper` to lint during compilation.
- `admin/ct-vartime` (`build()`) builds 19 targets across 6 isolated `target/ct-vartime/<dirname>` directories sequentially before parallelizing disassembly.
- `[tests.audit]` in `quest.toml` matches `**/*.rs` and `quest/` and executes `admin/audit-test` (22 tests, ~7 s) on every Rust/quest PR (`sh/tasks/audit.sh`).
- `build.yml` (`android` `Install cross`, 5 matrix jobs), `fuzz.yml` (`Install cargo fuzz`, 4 matrix jobs), and `bench.yml` (`Install swole`, hosted benchmark jobs) compile `cross`, `cargo-fuzz`, and `cargo-swole` from source via `cargo install` on every job without caching.

Implementation guidance:

1. **Preserve Nix dev-shell caches in `sh/ci.sh`:**
   - Change `sh/ci.sh`'s `fresh` cleanup from `rm -rf "$cache/tasks" "$cache/dev-shell-env" "$cache/dev-shell-drv"` to `rm -rf "$cache/tasks"`, and update `sh/test-dispatch.sh` to assert `dev-shell-env` and `dev-shell-drv` survive while `tasks` is cleared.
2. **Batch repeated `sh/subshell.sh` / `nix develop` calls:**
   - Combine sequential commands sharing one subshell in `sh/tasks/msrv.sh`, `sh/tasks/rs-extended.sh`, `sh/tasks/win64-stack.sh`, and `sh/tasks/vartime.sh` into one `sh/subshell.sh <shell> -- bash -euo pipefail -c ...` (or small helper script) call per shell.
   - In `.github/workflows/build.yml` (`linux`) and `.github/workflows/sanitizers.yml` (`asan`, `tsan`), load the Nix dev shell environment once into `$GITHUB_ENV`/`$GITHUB_PATH` (verifying `nix print-dev-env` export works cleanly with `slot-mbx`) instead of per-step `defaults.run.shell: nix develop ...`.
3. **Collapse `cross.sh`'s `no_std` clippy + build passes and parallelize `ct-vartime` builds:**
   - Use `clippy_wrapper` in `sh/tasks/cross.sh` for the 5 `no_std` targets (`aarch64-unknown-none`, `armv7a-none-eabi`, `x86_64-unknown-none`, `thumbv6m-none-eabi`, `riscv32imc-unknown-none-elf`) so warnings are checked during `cargo build` without a second Cargo invocation; verify `CARGO_BUILD_WARNINGS=deny` still rejects clippy warnings on `no_std`. Leave `sh/tasks/nostd.sh` intact unless every individual feature row keeps its own linted pass.
   - Build the 6 isolated `groups` in `admin/ct-vartime` (`build()`) concurrently (bounded by CPU count, e.g. `ThreadPoolExecutor`), keeping deterministic output ordering and clean error reporting.
4. **Split `audit-test` and cache hosted `cargo install` tools:**
   - Move `admin/audit-test` into a dedicated fixture-scoped `[tests.audit-test]` task (matching `prove-test`), keeping `[tests.audit]` running `admin/audit check` on `**/*.rs` and `quest/`, and update `sh/test_affected.py`.
   - Cache the compiled `cross`, `cargo-fuzz`, and `cargo-swole` binaries with `actions/cache` keyed on runner OS/arch + pinned rev/version (or use Nix where the job already enters Nix).
5. **Validate:**
   - Record before/after wall times for `cross`, `msrv`, `vartime`, and `admin/ct-vartime`.
   - Verify with `sh/test-dispatch.sh`, `sh/test_affected.py`, `sh/test_nightly.py`, `just check`, and `just ci`.

## Related

- [Run the ledger and bench self-tests on fixtures alone](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md) - complementary PR task scoping for `ledger-test` and `bench-test`
