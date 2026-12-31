# [M] Close false-green holes in zeroing tests, panic-lints, and constant-time gates

## Goal

Fix confirmed false-green bugs and blind spots in `rind`'s automated zeroing, panic-lint, and constant-time gates, proving every closed hole with a negative test (`AGENTS.md`):

1. **Zeroing tests (`rind-tests/tests/zeroing.rs`, `rind-tests/tests/heap_scratch.rs`):**
   - `check_span_zeroed_on_drop` (`zeroing.rs:644-682`) calls `frees_unwiped` and asserts `unwiped == 0`, which is a silent no-op whenever `HEAP` is `false` (outside `check_heap_wiped`), because `HeapCheck::dealloc` (`zeroing.rs:88-90`) only inspects freed blocks when `HEAP.get() && DROPPING.get()`. Note that `HEAP` is intentionally `false` for `ml_dsa`'s post-verification public expansion (`"Only the secret allocation requires wiping"`), so the bug is that secret-holding direct callers (`rsa::KeyPair`, `rsa::DecryptingKey`, `rsa::Plaintext`, `ecdsa::KeyPair`, `ed25519::KeyPair`, `hpke::*`, `aead::Sealer`, `cipher::*`, `key_wrap::AesKek`) sit outside `check_heap_wiped` while `check_span_zeroed_on_drop` still runs a vacuous `assert_eq!(unwiped, 0)`.
   - `check_span_zeroed_on_drop` never asserts that non-empty secret values have non-zero bytes before drop, allowing zero-initialized structs to pass vacuously.
   - Expand `zeroing.rs` and `heap_scratch.rs` to cover omitted constructors/paths (`AesKek<_, Kwp>`, `AesCtrStream`, `rsa::from_pkcs8`, `mlkem::DecapsulationKey::new` + tampered-ciphertext implicit rejection, `ml_dsa::Signer`, `aead::Sealer`).
2. **`admin/panic-lints` bypasses (`admin/panic-lints:15-46`):**
   - Scan **every** `.rs` file in each published crate (not only `src/lib.rs`) to reject module-level `#![allow(clippy::...)]` / `#![expect(clippy::...)]` bypasses in submodules.
   - Add `clippy::expect_used` (cleaning up unguarded `.expect(...)` calls in `rind/src/mid/xwing.rs:255`, `mid/sha1.rs:55`, `mid/sha2.rs:63`, and any other published-crate sites), plus `clippy::unreachable`, `clippy::todo`, `clippy::unimplemented`, and `clippy::string_slice` (coordinating cleanly with [expect-guard](/quest/m2/tcb/panic-freedom/expect-guard.md)).
   - Strip raw string literals (`r#"..."#`) in `IGNORED` so `reason = r#"...)"#` cannot confuse attribute parsing.
3. **Constant-time gate holes:** done.

Non-goals: loosening any check, requiring public ML-DSA verification caches to be wiped on drop, rewriting `admin/ct-vartime`'s Thumb-1 analyzer or consolidating `admin/`'s parsers (owned by [prune-admin-tooling](/quest/m0/scope-diet/prune-admin-tooling.md)), or fixing `prove-bytes`/`win64-stack`/`apple-bytes` (split into [harden-prove-bytes-win64-stack-and-apple-bytes](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md)).

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-plan` bug-hunt audit): ✅ keep these false-green zeroing, `panic-lints`, and CT-gate fixes in `m0` and require a negative test for every closed bypass (`AGENTS.md`), preserving `zeroing.rs`'s `HEAP` gate for `ml_dsa`'s public cache while wrapping every secret-holding caller in `check_heap_wiped`, and splitting out `prove-bytes`/`win64-stack`/`apple-bytes` into a sibling `[S]` quest so both stay `[S]`–`[M]` and land in parallel (rejected: dropping the `HEAP` gate and breaking `ml_dsa`'s public-expansion check; cramming all verification-script fixes into one `[L]` quest).

Implementation steps:

1. **Fix `rind-tests/tests/zeroing.rs` and `heap_scratch.rs`:**
   - Keep `HEAP` gating in `HeapCheck::dealloc` so `ml_dsa`'s cached public expansion (`"Only the secret allocation requires wiping"`) remains exempt, wrap every secret-holding caller (`rsa::KeyPair`, `rsa::DecryptingKey`, `rsa::Plaintext`, `ecdsa::KeyPair`, `ed25519::KeyPair`, `hpke::*`, `aead::Sealer`, `cipher::*`, `key_wrap::AesKek`) in `check_heap_wiped`, and make the distinction explicit in helper names (`check_zeroed_on_drop` requiring `HEAP.get()`, plus an explicit `check_stack_zeroed_on_drop_allowing_public_heap` for the single `ml_dsa` cached-public-expansion case) so no caller can silently skip heap-wipe checking behind a vacuous `assert_eq!(unwiped, 0)`.
   - Assert non-zero pre-drop bytes on non-empty secret fixtures, and add a negative unit test proving an unwiped heap allocation or unwiped stack field fails the harness.
   - Add missing coverage for `AesKek<_, Kwp>`, `AesCtrStream`, `rsa::from_pkcs8`, `mlkem::DecapsulationKey::new` (and tampered-ciphertext implicit rejection), `ml_dsa::Signer`, and `aead::Sealer`.
2. **Harden `admin/panic-lints`:**
   - Walk all `src/**/*.rs` files of every published crate, add raw-string stripping to `IGNORED`, enforce `clippy::expect_used`, `clippy::unreachable`, `clippy::todo`, `clippy::unimplemented`, and `clippy::string_slice` (updating `Cargo.toml` / `lib.rs` and fixing any unguarded `.expect()` sites like `xwing.rs:255`, `sha1.rs:55`, `sha2.rs:63`), and add negative self-tests for submodule `#![allow]`, raw-string `reason`, and `.expect()`.
3. **Close CT-gate holes and add negative tests:** done.
4. **Verify:**
   - Run `cargo nextest run -p rind-tests --test zeroing --test heap_scratch`, `admin/panic-lints`, `sh/dispatch.sh task vg-traces`, `sh/subshell.sh ct-vartime -- admin/ct-vartime`, `sh/subshell.sh binsec -- admin/ct-binsec` on new/changed harnesses, `admin/ct-sde-test`, `admin/ctgrind`, and `just ci`.

## Hosts

- linux - runs `ct-binsec`, `ct-vartime`, `ct-sde`, `ctgrind`, and `just ci`

## Related

- [Harden prove-bytes clobber checks, win64-stack tracking, and apple-bytes coverage](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md) - sibling verification-gate hardening quest
- [Automated attribute-parsing guard checks translated clippy panic-expects against Lean PanicFree statements](/quest/m2/tcb/panic-freedom/expect-guard.md) - downstream Lean panic-freedom guard over `#[expect]` sites
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m0/scope-diet/prune-admin-tooling.md) - later consolidation of duplicated `admin/` Rust parsers
