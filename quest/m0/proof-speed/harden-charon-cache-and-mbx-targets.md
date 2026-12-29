# [S] Harden Charon extraction cache soundness and remaining mbx target links

## Goal

Fix the cache-soundness, verdict-policy, over-invalidation, and `mbx` target-linking bugs left by [#3142](https://github.com/kixel-ai/rind/pull/3142) and [#3129](https://github.com/kixel-ai/rind/pull/3129):

1. Add `extract` to `CHECKS["verdicts"]` in `admin/lean-modules:294` so edits to `admin/prove_lib/extract.py` (which now writes `cache.WROTE` at `extract.py:78`) still trigger full `self.policy` verdict checks.
2. Clear `CARGO_ENCODED_RUSTFLAGS` (and reflect the effective flag set in `charon_inputs()` / `key`) whenever `translation.rustflags` is set in `admin/prove_lib/extract.py:98-100`, preventing `CARGO_ENCODED_RUSTFLAGS` from silently overriding `Portable`/`Mcu` backend cfgs and poisoning the cache.
3. Make the Charon outer cache key complete and per-target: hash the hardcoded `charon cargo` invocation flags (`--preset=aeneas`, `-p rind --lib`, etc.) and relevant compiler/Charon env vars (`CHARON_*`, `RUSTC_BOOTSTRAP`, `RUSTC_WRAPPER`, `RUSTC_WORKSPACE_WRAPPER`, `CARGO_UNSTABLE_*`), assert every transitive dependency in `lock_inputs()` carries a `checksum` (or hash path-dep sources), remove the global `"proofs/extract"` directory hash from `charon_inputs()` (`extract.py:193`) so editing one target manifest/comment doesn't invalidate all 59 translations, and unlink each `.llbc` inside a `finally` in `extract.py:make()`.
4. Fix the remaining `mbx` target bypasses in `admin/prove_lib/spec.py:60` and `admin/x86-cpu:232-233`, put `sys.dont_write_bytecode = True` before `from prove_lib import cargo` in `admin/apple-bytes`, `admin/win64-stack`, `admin/adapter-api`, and `admin/ct-vartime`, and prune empty parent directories / `.old-*` leftovers in `extract.py:sweep_seeds`.

Non-goals: changing Lean's `.olean` cache or `host.py` signal/lock handling (owned by [harden-prove-signals-and-locks](/quest/m0/proof-speed/harden-prove-signals-and-locks.md)) or changing Charon/Aeneas pins.

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` 24h PR audit): ✅ fix the verified `#3142` Charon cache bugs and `#3129` `mbx`/bytecode leftovers in one focused `m0/proof-speed` quest.

Implementation steps:

1. **Verdict policy & Charon cache key soundness (`admin/lean-modules`, `admin/prove_lib/extract.py`, `admin/prove_lib/lean.py`):**
   - Update `CHECKS["verdicts"]` in `admin/lean-modules:294` to `prove_lib/(__init__|cache|extract|host|manifest)\.py`.
   - In `admin/prove_lib/extract.py:98-100` (`charon()`), pop `CARGO_ENCODED_RUSTFLAGS` (and `CARGO_BUILD_RUSTFLAGS` / target-specific `CARGO_TARGET_<TRIPLE>_RUSTFLAGS` if applicable, or align exact precedence with `charon_inputs()`) whenever `translation.rustflags` is set, so `Portable`/`Mcu` always compile with their manifest flags.
   - Hash the hardcoded `charon cargo` command flags (`--preset=aeneas`, `-p`, `rind`, `--lib`) into `key` (`extract.py:57-58`), include `CHARON_*`, `RUSTC_BOOTSTRAP`, `RUSTC_WRAPPER`, `RUSTC_WORKSPACE_WRAPPER`, and `CARGO_UNSTABLE_*` in `charon_inputs()` (`extract.py:191-192`), and assert in `lock_inputs()` (`extract.py:200-217`) that every transitive package of `rind` has a `checksum` (failing loud if a workspace/path dependency is ever added without source hashing).
   - Remove `"proofs/extract"` from `charon_inputs()` (`extract.py:193`) since each translation's resolved triple, flags, wrappers, Charon args, and Aeneas options are already hashed in `key`.
   - Unlink each translation's temporary `.llbc` inside a `finally` block in `extract.py:make()` (retiring the delayed cleanup at `lean.py:514-515`), and prune empty `<key>-<lockhash>` parent directories and crashed `.old-*`/`.tmp.*` leftovers in `extract.py:sweep_seeds`.
2. **Fix remaining `mbx` target bypasses & `__pycache__` writes (`admin/prove_lib/spec.py`, `admin/x86-cpu`, `admin/prove_lib/cargo.py`, `admin/{apple-bytes,win64-stack,adapter-api,ct-vartime}`):**
   - Call `cargo.link_target(ROOT)` and pass `str(cargo.target(ROOT))` (or respect caller `CARGO_TARGET_DIR`) in `admin/prove_lib/spec.py:57-60`, and call `cargo.link_target` before `os.makedirs` in `admin/x86-cpu:232-233`.
   - Ensure `sys.dont_write_bytecode = True` runs before `from prove_lib import cargo` in `admin/apple-bytes:67-70`, `admin/win64-stack:27-30`, `admin/adapter-api:62`, and `admin/ct-vartime:117`, and ensure `cargo.link_target()` routes errors cleanly instead of dumping a raw traceback inside `admin/prove`.
3. **Validate with negative tests:**
   - Extend `admin/translation-cache-test` to verify (a) `CARGO_ENCODED_RUSTFLAGS` cannot override `Portable`/`Mcu` `translation.rustflags`, (b) changing a `CHARON_*` / `RUSTC_BOOTSTRAP` env var or hardcoded Charon flag misses the cache, (c) a comment edit in one `proofs/extract/*.toml` does not invalidate unrelated translations (while an actual flag edit does), and (d) `sweep_seeds` prunes empty parent directories.
   - Extend `admin/lean-modules-test` to verify editing `admin/prove_lib/extract.py` populates `policy`.
   - Run `admin/translation-cache-test`, `admin/lean-modules-test`, `admin/prove-lib-test`, `admin/prove-bytes-test`, and `just ci`.

## Hosts

- linux - runs `admin/translation-cache-test`, `admin/lean-modules-test`, and `admin/prove-lib-test` on Linux

## Related

- [Fix admin/prove timeout signal race, Lake/VG lock gaps, and cold-deps slot admission](/quest/m0/proof-speed/harden-prove-signals-and-locks.md) - sibling `admin/prove_lib` hardening quest for `#3096`, `#3131`, and `#3148`
