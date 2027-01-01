# [S] Fix zeroing harness panics, leak blindspots, and CT test gaps

## Goal

Fix confirmed test-harness, leak-detection, and constant-time gaps introduced or exposed in [PR #3283](https://github.com/kixel-ai/rind/pull/3283), [PR #3287](https://github.com/kixel-ai/rind/pull/3287), and [PR #3263](https://github.com/kixel-ai/rind/pull/3263):

1. **Fix `rind-tests/tests/zeroing.rs` harness bugs and coverage gaps (`#3283`):**
   - Wrap `HEAP` and `DROPPING` updates (`zeroing.rs:110-126`) and `addr` cleanup in `check_drop` in RAII `Drop` guards so `#[should_panic]` tests do not leak `HEAP = true` across tests (today `cargo test -p rind-tests --test zeroing -- --test-threads=1` fails `refuses_a_drop_outside_the_heap_check`).
   - Construct values *inside* the `make` closures of `check_zeroed_on_drop` across the ~20 `|| prebuilt` callers (`zeroing.rs:253-684`) so `LIVE.get() == live` actually detects heap leaks instead of false-greening (and cannot false-fail if a type allocates and frees).
   - Remove `println!` inside `check_drop` (`zeroing.rs:770`) so growing libtest's capture buffer cannot trip `LIVE`.
   - Add `check_zeroed_on_drop` coverage for `ml_dsa::KeyPair::generate()` (`zeroing.rs:317` currently drops `key` unchecked) and expanded-form `ml_dsa::KeyPair::from_pkcs8`.
2. **Fix `rind-aws-lc-rs` ECDSA `full_width` CT ordering and `x86_64` AES test/slice guards (`#3287`, `#3263`):**
   - In `rind-aws-lc-rs/src/signature.rs:497-520`, check/fold `excess` without letting `PrivateKey::from_scalar` declassify scalar validity on an oversized scalar with nonzero `excess` (or check `excess == 0` under constant-time masking before declassifying), and add a `ctgrind` test for `excess != 0` in `rind-aws-lc-rs/tests/it/ctgrind.rs:255`.
   - Call `encrypt_words` (`aes{128,192,256}_encrypt_words_asm`) in `rind/src/low/x86_64/aes.rs:1933-1970`'s `hw_matches_vpaes` `ctgrind` test, and add defensive debug/internal length assertions on `xor_tail` (`tail.len() <= 128`) and `xor_first` (`n <= 5`) in `rind/src/low/x86_64/aes_ctr.rs:118, 135-149`.

Non-goals: changing `rind-object-store/src/pem.rs` (`zeroize 1.9.2`'s `Vec` `Drop` impl already wipes full spare capacity, and wiping full capacity per section would be quadratic on hostile PEMs), changing `rind::aead` or `rind-ring` public APIs, or duplicating `admin/panic-lints` / CT-gate fixes in [fix-false-green-zeroing-panic-and-ct-gates](/quest/m0/fix-false-green-zeroing-panic-and-ct-gates.md).

## Plan

Decided 2027-01-01 (Orchestrator, `/quest-plan` 35h PR audit): ✅ group the `zeroing.rs` RAII/leak-detection/ML-DSA fixes (`#3283`) and minor CT/guard gaps (`#3287`, `#3263`) into one `[S]` `m0` quest parallel to [fix-abi-option-u8-and-no-default-features-docs](/quest/m0/fix-abi-option-u8-and-no-default-features-docs.md) (rejected: filing three `[XS]` quests; adding per-section `zeroize()` in `rind-object-store/src/pem.rs`, which is unnecessary under `zeroize 1.9.2` and quadratic on hostile input).

Implementation steps:

1. **Fix `rind-tests/tests/zeroing.rs`:**
   - Add RAII `Drop` guards for `HEAP`, `DROPPING`, and `check_drop`'s boxed buffer, remove `println!` from `check_drop`, move prebuilt values inside `check_zeroed_on_drop` closures, and cover `ml_dsa::KeyPair::generate()` + expanded `from_pkcs8`.
   - Verify `cargo test -p rind-tests --test zeroing -- --test-threads=1` and `cargo nextest run -p rind-tests --test zeroing --test heap_scratch` both pass.
2. **Fix `rind-aws-lc-rs/src/signature.rs` and `rind/src/low/x86_64/aes*.rs`:**
   - Fix `full_width` CT ordering on oversized scalars with a `ctgrind` test for `excess != 0`; add `encrypt_words` to `hw_matches_vpaes` and length assertions to `xor_first`/`xor_tail`.
3. **Verify:**
   - Run `cargo test -p rind-tests --test zeroing -- --test-threads=1`, `cargo nextest run -p rind-aws-lc-rs -p rind-tests`, `admin/ctgrind`, and `just ci`.

## Hosts

- linux - runs `admin/ctgrind`, `x86_64` AES tests, and `just ci`

## Related

- [Close false-green holes in zeroing tests, panic-lints, and constant-time gates](/quest/m0/fix-false-green-zeroing-panic-and-ct-gates.md) - sibling zeroing/CT quest
- [Fix aarch64 Option ABI assumption, --no-default-features docs, and audit/cleanup gaps](/quest/m0/fix-abi-option-u8-and-no-default-features-docs.md) - parallel bug-fix quest from the 2027-01-01 audit
