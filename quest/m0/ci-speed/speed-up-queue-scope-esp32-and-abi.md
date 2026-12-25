# [S] Parallelize test-scope and esp32s3-poly1305 and isolate abi-check's target directory

## Goal

Eliminate the top remaining merge-queue and `check.yml` tail-latency bottlenecks by (1) replacing `admin/test-scope check`'s 25+ serial `cargo nextest list` invocations with one build + parallel `--cargo-metadata --binaries-metadata` queries (`16s -> ~2.5s` warm local, `92s–328s -> ~3–8s` under CI lock contention), (2) parallelizing `admin/esp32s3-poly1305`'s 6 serial Xtensa builds (`217s -> ~45–50s`) and dropping `Cargo.lock`/`flake.{nix,lock}` from its `pr`-tier trigger, and (3) isolating `abi-check`'s `CARGO_TARGET_DIR` so `abi-check` and `rs` never serialize on `target/.cargo-lock`.

Non-goals: weakening `admin/test-scope` coverage verification, skipping `esp32s3-poly1305` on Poly1305/Xtensa source PRs or in weekly `esp32s3-poly1305.yml`, or duplicating PR #2783's `abi-check` `--lib` narrowing.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` CI & proof-speed audit): ✅ parallelize `admin/esp32s3-poly1305`'s 6 Xtensa builds AND drop `Cargo.lock`, `flake.nix`, and `flake.lock` from `quest.toml`'s `pr`-tier `paths` (weekly `esp32s3-poly1305.yml` still covers lock/flake bumps) (rejected: keeping `Cargo.lock`/`flake.{nix,lock}` in `pr`-tier merge queue).

Profiled local limiters (`quest gate` on `azure-x64`) & observed queue logs (`51497035338`, `51433988491`, `51702044768`, `50682368487`):
- `admin/test-scope check` (warm binaries, uncontended) took `15,956 ms` across 26 serial `cargo nextest list` calls (vs `1,451 ms` for 1× warm `nextest list`), blowing up to `92s–328s–700s` under concurrent Cargo target locks. Replacing with `1× cargo metadata + cargo test --no-run` (`1,176 ms`) + `25× nextest list --cargo-metadata --binaries-metadata` (`10,837 ms` serial, zero Cargo locks -> `~1.1–1.5s` at 8 workers) cuts it to `~2.5s` (`-84%` uncontended, `-95%+` under contention).
- `admin/esp32s3-poly1305:860-867` runs 6 sequential `cargo build --release -Z build-std=core,alloc` builds (`217.4s` in `51497035338`) whenever any PR touches `Cargo.lock` or `flake.{nix,lock}`.
- `abi-check` and `rs` contended on `target/.cargo-lock` in `51702044768` (`Blocking waiting for file lock on build directory`) even though `--cfg rind_abi_check` shares zero `rind` artifacts with `rs`.

Implementation guidance:
1. **`admin/test-scope:316-347` & `suites()`**:
   - Run `cargo metadata --format-version 1 --locked` and `cargo test --no-run --locked --profile test-fast <packages> --tests --message-format json` once into a `TemporaryDirectory` (keeping `clippy_wrapper` active so the build shares artifacts with `rs`), then execute the `every` listing and all per-family `-E` listings concurrently via `concurrent.futures.ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 1))` using `cargo nextest list --cargo-metadata <meta> --binaries-metadata <bins> --message-format json --run-ignored all` (zero Cargo lock acquisitions per family).
2. **`admin/esp32s3-poly1305:860-867` & `quest.toml:556-573`**:
   - Give each `(target, level)` pair its own directory `target/esp32s3-poly1305/{target}-{level}` and run the 6 builds + checks in parallel via `ProcessPoolExecutor(max_workers=6)`, preserving deterministic output order and fail-closed exit status.
   - Remove `Cargo.lock`, `flake.nix`, and `flake.lock` from `[tests.esp32s3-poly1305]` `paths` in `quest.toml:567-571` (keep `poly1305_32*`, `blockwise.rs`, `hide.rs`, `mul16.rs`, `portable/poly1305.rs`, `vartime_planted.rs`, `rind/build.rs`, `rind/Cargo.toml`, `admin/esp32s3-poly1305`; weekly `esp32s3-poly1305.yml` still scans `main`).
3. **`sh/dispatch.sh:346-349` / `sh/abi-check.sh`**:
   - Isolate `abi-check`'s target directory (e.g., `${CARGO_TARGET_DIR:-target}/abi-check` or `--target-dir` compatible with `mbx` managed targets) so `abi-check` and `rs` compile in parallel without stalling on `target/.cargo-lock`.
4. **Verify**: Benchmark `admin/test-scope check` and `admin/esp32s3-poly1305` via `quest gate` before/after, verify `admin/esp32s3-poly1305 --self-test`, `sh/test_affected.py`, and `just ci`.

## Related

- [Cut local development and merge-queue CPU and memory 10x](/quest/m4/dev-speed/README.md) - overarching local/queue speed tracking
- [Trim bench.yml legacy tiers, x86-cpu SDE overhead, and PR abi-check scope](/quest/m0/ci-diet/trim-bench-sde-and-pr-abi.md) - narrows PR `abi-check` to `rind --lib`
