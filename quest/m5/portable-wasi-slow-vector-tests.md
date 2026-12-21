# [M] Profile and reduce portable and WASI test time for slow complete-vector tests

## Goal

Profile the four slow portable and WASI complete-vector tests (`high::kem::tests::cctv_accumulated`, `mid::x25519::tests::rfc7748_3`, `unit::high::digest::acvp_sha256`, and `unit::high::digest::acvp_sha3_512`) in isolation—separate from concurrent Lean translation and runner contention—and apply only profiling-justified optimizations that reduce their `just portable` and `just wasm` runtime while preserving every test vector, known-answer regression, and current `.config/nextest.toml` slow-timeout threshold.

Non-goals: shrinking or skipping any vector counts (including `SLOW_TESTS=1`'s 1,000,000 KEM/X25519 iterations and 15 GiB per-set ACVP LDT messages), raising or loosening `.config/nextest.toml` slow-timeout thresholds, weakening `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS` or `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS` in `sh/portable.sh` / `sh/wasm.sh`, or adding unproven fast paths to `rind`'s portable backend.

## Plan

Triaged from [#2291](https://github.com/kixel-ai/rind/issues/2291) ([issue comment](https://github.com/kixel-ai/rind/issues/2291#issuecomment-7890405644)): profile the four slow portable/WASI complete-vector tests in isolation before optimizing, separating vector execution, test build/translation time, and runner contention, while preserving all vectors and `.config/nextest.toml` thresholds (rejected: shrinking vectors, raising nextest thresholds from contended timings, or optimizing without an isolated baseline).

Observed contended timings during [kixel-ai/rind#2225](https://github.com/kixel-ai/rind/pull/2225) (with concurrent Lean translation running on the same host; all tests passed, well inside `.config/nextest.toml`'s 900 s `default` and 1200 s `emulated` bounds):
- `high::kem::tests::cctv_accumulated` (`rind/src/high/kem.rs:740`): 117.6 s portable / 180.5 s WASI. Runs 1,000,000 stack-allocated ML-KEM-768 keygen+encaps+2×decaps iterations under `SLOW_TESTS=1` (`kem.rs:772-801`; note `.github/workflows/build.yml:74` excludes `cctv_accumulated` from the native release nextest pass because `sh/cpu-tiers.sh:81-90` deduplicates it per tier via `RIND_TEST_MLKEM_CCTV_DIR`, while `sh/portable.sh:28` and `sh/wasm.sh:27` run it directly with `SLOW_TESTS=1`).
- `mid::x25519::tests::rfc7748_3` (`rind/src/mid/x25519.rs:175`): 65.4 s portable / 150.6 s WASI. Runs 1,000,000 sequential X25519 ladder iterations under `SLOW_TESTS=1` (`x25519.rs:205-218`) on `curve25519-dalek`'s `serial` backend (`rind/src/low/portable/curve25519.rs:10-16`, selected by `sh/portable.sh:22`).
- `unit::high::digest::acvp_sha256` (`rind-tests/tests/it/unit/high/digest.rs:9`): 62.5 s portable / 70.0 s WASI.
- `unit::high::digest::acvp_sha3_512` (`rind-tests/tests/it/unit/high/digest.rs:39`): 98.0 s portable / 109.6 s WASI. Both run `acvp_hash` (`digest.rs:45-75`), dominated under `SLOW_TESTS=1` by 15 GiB of `LDT` repeating messages per set (`1 + 2 + 4 + 8 GiB` in `thirdparty/acvp/SHA2-256-1.0.json.zst` and `SHA3-512-2.0.json.zst`, streamed in 1 MiB chunks at `digest.rs:55-69`), alongside `AFT` and `acvp_hash_mct` (`digest.rs:80-116`).

Implementation guidance:
1. **Isolated vs contended profiling first:** measure all four tests via `just portable` (`sh/portable.sh`) and `just wasm` (`sh/wasm.sh`) on an otherwise quiet host with a rerunnable script, separating:
   - test build / WASI compilation time,
   - individual test wall and CPU time in isolation (one test at a time) vs full suite run (`just portable` and `just wasm`),
   - breakdown inside each test (`AFT` vs `MCT` vs `LDT` in `acvp_hash`; harness overhead vs inner primitive time; `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true` / `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true` cost vs pure release).
2. **Optimize only proven bottlenecks:**
   - Apply targeted harness or portable-backend improvements only where isolated profiles show material headroom and changes respect `AGENTS.md` (constant-time on secret paths, panic freedom, Lean/Aeneas proof compatibility, no unproven fast paths).
   - Do not change `.config/nextest.toml` (`default` `60s × 15`, `emulated` `120s × 10`) or drop `SLOW_TESTS=1` coverage. If isolated profiling shows the remaining runtime is inherent to the full 1M-iteration and 15 GiB LDT vector sets and comfortably inside hang bounds, record the isolated measurements and stop rather than weakening checks.
3. **Validation:** record the before-and-after isolated and full-suite timing table for all four tests on both `just portable` and `just wasm` (comparable WASI control), verify every digest/known-answer assertion and vector count is unchanged, run `just check`, `just ci`, `just portable`, and `just wasm`, and run portable `admin/ctgrind` if any library code changes.

## Hosts

- linux - `just portable` requires Linux x86_64 (`sh/portable.sh`)
- x86_64 - `just portable` forces the portable backend on x86_64 (`sh/portable.sh`)
- nix - `just portable` and `just wasm` enter `flake.nix`'s default and `wasm` dev shells

## Waiting

- Maintainer: keep this `m5` profiling pass for `#2291`, or close `#2291` as expected full-vector cost? Even under concurrent Lean translation, all four tests pass well inside `.config/nextest.toml` bounds (62.5–117.6 s vs 900 s `default`; 70.0–180.5 s vs 1200 s `emulated`), run only in nightly/dispatched `.github/workflows/build.yml` (`portable` 30 min, `wasm` 20 min) rather than `just check`, `just ci`, or the merge queue, and are dominated by fixed `SLOW_TESTS=1` vector work (1M ML-KEM-768 cycles in `kem.rs:772-801`, 1M serial X25519 ladders in `x25519.rs:205-218`, and 15 GiB of ACVP `LDT` hashing per digest set in `digest.rs:55-69` at ~156–245 MiB/s with overflow checks on).
  - Run the isolated profiling pass in `m5` (Recommended) - confirms contention-free portable and WASI timings and checks whether test build settings (`debug-assertions`/`overflow-checks`) or hot-loop overhead yield safe speedups without shrinking vectors or raising thresholds
  - Close `#2291` without running the quest - accepts the current nightly portable/WASI runtimes as inherent to the full 1M-iteration and 15 GiB LDT vector sets

## Closes

- [#2291](https://github.com/kixel-ai/rind/issues/2291)
