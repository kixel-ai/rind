# [S] Add targeted codegen flags and fast inner-loop just recipes

## Goal

Eliminate all-or-nothing regeneration and manual test/verification command assembly during local Rust and assembly development by:
1. Adding `--only <upstream>` (repeatable) and `--list` to `admin/regenerate` so updating a single pinned upstream (e.g. `s2n-bignum`, `aws-lc`, `mlkem-native`) fetches and regenerates only that upstream's outputs without wiping unrelated generated directories.
2. Adding single-driver / single-routine filtering and parallel execution across the 11 `driver.*.py` scripts in `admin/parse-asm/all.sh`, plus an optional routine filter (`--routine <name>`) on `admin/prove bytes` / `admin/prove-bytes check`.
3. Adding fast, agent-ergonomic targeted inner-loop recipes to `justfile`: `just test <family>` (via `admin/test-scope`), `just abi-check <family>`, `just regenerate <upstream>`, `just parse-asm [driver]`, `just ctgrind <filter>`, and `just prove-bytes [routine]`.

Non-goals: altering default full `admin/regenerate` behavior in `.github/workflows/regenerate.yml`, changing any generated Rust/asm/Lean output bytes, or replacing `just check` / `just ci`.

## Plan

Evidence: `admin/regenerate` currently has no selector — every run fetches all 12 upstreams and regenerates every target sequentially (~2.7m in CI with broad local diff noise). `admin/parse-asm/all.sh` runs all 11 `driver.*.py` scripts serially in a `for` loop with no parallelism or driver filter. `justfile` exposes only coarse whole-diff or whole-target recipes (`check`, `ci`, `prove`, `armv7`, `portable`, `wasm`, `miri`), forcing developers and agents to construct raw `cargo nextest`, `sh/abi-check.sh`, `admin/ctgrind`, and `admin/prove bytes` invocations manually.

Implementation guidance:
1. **Targeted `admin/regenerate --only <upstream>`**:
   - Define a clean dispatch table of named upstreams (`--list` prints valid names; unknown names fail loudly with exit 2).
   - When `--only` is passed, fetch and invoke only the matching importer/generator(s) and wipe only the outputs owned by those upstream(s); when omitted, preserve exact current full-regeneration behavior for `.github/workflows/regenerate.yml`.
2. **Parallel & filtered `admin/parse-asm/all.sh` and single-routine `admin/prove bytes`**:
   - Accept optional driver names in `admin/parse-asm/all.sh` (e.g., `admin/parse-asm/all.sh p256 mlkem` matching `driver.<name>.py`, failing loudly on unknown names).
   - When running multiple drivers, execute them concurrently (bounded by `nproc` / `PARSE_ASM_JOBS`) while capturing per-driver output cleanly and failing on any non-zero exit.
   - Add an optional `--routine <name>` filter to `admin/prove bytes` (`admin/prove:3376`) and `admin/prove-bytes check` so checking one edited assembly routine does not inspect every routine in `admin/prove-bytes list` (keeping full checks as the default when omitted).
3. **Targeted `justfile` recipes**:
   - Add concise recipes using `just`'s `{{ARGS}}` interpolation (matching existing recipes, since `justfile` does not set `positional-arguments`):
     - `test FAMILY`: run `cargo nextest run --cargo-profile test-fast` filtered to `{{FAMILY}}` via `admin/test-scope`.
     - `abi-check *ARGS`: run `sh/abi-check.sh {{ARGS}}` with optional family/filter forwarding.
     - `regenerate *ARGS`: run `sh/subshell.sh regenerate -- admin/regenerate {{ARGS}}`.
     - `parse-asm *ARGS`: run `sh/subshell.sh regenerate -- admin/parse-asm/all.sh {{ARGS}}`.
     - `ctgrind *ARGS`: run `sh/subshell.sh ctgrind -- admin/ctgrind {{ARGS}}`.
     - `prove-bytes *ARGS`: run `sh/prove.sh bytes {{ARGS}}` (forwarding `--routine` when given).
   - Document the new recipes concisely in `justfile` comments (visible via `just --list`) and `CONTRIBUTING.md`.
4. **Verify**:
   - Test `admin/regenerate --list`, invalid `--only` rejection, and `admin/parse-asm/all.sh <single-driver>` + parallel full run confirming identical generated outputs (`git diff --exit-code`).
   - Test `just --list`, `just test aes`, and `just ci`.

## Related

- [Right-size PR task triggers and close all unmapped admin/test-scope files](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md) - supplies complete family mappings reused by `just test <family>` and `just abi-check <family>`
