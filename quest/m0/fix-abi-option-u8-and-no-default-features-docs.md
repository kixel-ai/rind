# [S] Fix aarch64 Option ABI assumption, --no-default-features docs, and audit/cleanup gaps

## Goal

Fix confirmed Rust ABI, `--no-default-features` doc/feature, test-oracle, and cleanup bugs introduced in [PR #3290](https://github.com/kixel-ai/rind/pull/3290), [PR #3256](https://github.com/kixel-ai/rind/pull/3256), [PR #3051](https://github.com/kixel-ai/rind/pull/3051), [PR #3243](https://github.com/kixel-ai/rind/pull/3243), [PR #3244](https://github.com/kixel-ai/rind/pull/3244), and [PR #3285](https://github.com/kixel-ai/rind/pull/3285):

1. **Remove unspecified `#[repr(Rust)]` `Option<u8>` ABI assumption (`rind/src/low/abi.rs:186-192`, `rind/src/low/aarch64/cpu.rs:277-310, 429, 461-489`):** Return `u8` (`0x00` for unavailable) from `read_midr_implementer` (since `needs_dit_barrier` already treats `None` and `Some(0x00)` identically) and delete `impl Ret for Option<u8>` in `abi.rs`. Also replace the tautological assertion in `packs_dit_barrier_flags` (`cpu.rs:461-471`) with concrete expected booleans for `0x00`/`0x61` vs `0x41`/`0x6d`, and make `midr_matches_cpuinfo` (`cpu.rs:477-489`) accept heterogeneous big.LITTLE `/proc/cpuinfo` implementer sets.
2. **Fix `--no-default-features` rustdoc, `getrandom` floor, and `wasm_js` dev-deps (`#3256`):**
   - Fix the 6 broken intra-doc links in `rind/src/lib.rs:34-50` (`hpke`, `kem`, `rsa`, `KeyPair`, `encoding::Pkcs8`, `encoding::Spki`) under `cargo doc -p rind --no-default-features`, and add `--no-default-features` rustdoc to `sh/tasks/rs-extended.sh:70`.
   - Bump `getrandom` in `rind/Cargo.toml:42` from `"0.4"` to `"0.4.4"` (per `docs/randomness.md:31-33` so downstream lockfiles cannot resolve broken `0.4.0..0.4.3` under `wasm_js` + custom backend).
   - Switch the 7 adapters' wasm dev-deps (`rind-{aws-lc-rs,dimpl,jsonwebtoken,object-store,rcgen,rustls,str0m}/Cargo.toml`) from direct `getrandom = { version = "0.4", features = ["wasm_js"] }` to `rind/wasm_js`, and gate `rind_abi_check` (`rind/src/low/mod.rs:321`) and `rind_vartime_planted` (`rind/src/mid/mod.rs:43`) cleanly on `feature = "alloc"`.
3. **Fix native oracle regression, `admin/audit` unit-test blind spot, and minor proof leftovers (`#3051`, `#3243`, `#3244`, `#3285`):**
   - Gate `rind-jsonwebtoken/tests/common/mod.rs:139, 200` on `#[cfg(target_family = "wasm")]` so native hosts restore `aws_lc::DEFAULT_PROVIDER` as the differential oracle instead of self-testing against `rind_jsonwebtoken`.
   - Extend `packaged_tests_errors` in `admin/audit:192-215` (with a negative test in `admin/audit-test`) so published crates importing stripped versionless path dev-deps from `src/` `#[cfg(test)]` unit tests cannot silently slip past the gate (explicitly documenting/handling `rind`'s own `rind-test-support` if intentional, or excluding internal test modules from published tarballs).
   - Remove the stale `low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe` entry from `ENVIRONMENT` in `admin/lean_foundations.py:436` (`#3244`), and delete or confirm necessity of the 4 empty `proofs/Rind/{Aarch64,Mcu,Portable,X86_64}/Aes/TypesExternal.lean` stubs left by `#3285`.

Non-goals: changing `rind` public APIs, changing `aarch64` DIT barrier policy, or rewriting `proofs/Rind/X86_64/CipherConstants.lean` if it requires broad proof churn (leave as a follow-up if not trivial).

## Plan

Decided 2027-01-01 (Orchestrator, `/quest-plan` 35h PR audit): ✅ batch the `aarch64` `Option<u8>` ABI fix (`#3290`), `--no-default-features` rustdoc + `getrandom` floor + adapter `wasm_js` cleanup (`#3256`), `rind-jsonwebtoken` native oracle restore (`#3051`), `admin/audit` `src/` unit-test guard (`#3243`), and dead `avx_movbe` / `TypesExternal.lean` cleanup (`#3244`, `#3285`) into one `[S]` `m0` quest parallel to [fix-zeroing-harness-and-ct-gaps](/quest/m0/fix-zeroing-harness-and-ct-gaps.md) (rejected: filing five `[XS]` quests; leaving broken `--no-default-features` docs or unspecified `Option<u8>` ABI unfixed).

Implementation steps:

1. **Fix `aarch64` `read_midr_implementer` and tests (`rind/src/low/abi.rs`, `rind/src/low/aarch64/cpu.rs`):**
   - Return `u8` (`0x00` for unavailable) from `read_midr_implementer`, remove `impl Ret for Option<u8>` from `abi.rs:186-192`, replace tautological assertions in `packs_dit_barrier_flags` with explicit expected booleans, and check membership in the `/proc/cpuinfo` implementer set in `midr_matches_cpuinfo`.
2. **Fix `--no-default-features` rustdoc and `Cargo.toml` features:**
   - Use relative links (matching `ml_dsa`) or `#[cfg_attr]` in `rind/src/lib.rs:34-50` so `RUSTDOCFLAGS="-D warnings" cargo doc -p rind --no-default-features --no-deps` passes, add it to `sh/tasks/rs-extended.sh`, bump `getrandom = "0.4.4"`, update the 7 adapter wasm dev-deps to `rind/wasm_js`, and guard `rind_abi_check`/`rind_vartime_planted` on `feature = "alloc"`.
3. **Restore `rind-jsonwebtoken` native oracle, tighten `admin/audit`, and prune proof leftovers:**
   - Gate `rind-jsonwebtoken/tests/common/mod.rs:139, 200` on `target_family = "wasm"`; tighten `admin/audit` `packaged_tests_errors` with a negative test in `admin/audit-test`; remove dead `avx_movbe` from `admin/lean_foundations.py:436` and prune the 4 empty `TypesExternal.lean` stubs if Aeneas builds cleanly without them.
4. **Verify:**
   - Run `RUSTDOCFLAGS="-D warnings" cargo doc -p rind --no-default-features --no-deps`, `admin/audit-test`, `cargo nextest run -p rind -p rind-jsonwebtoken`, `just abi-check` on aarch64 (if available), and `just ci`.

## Hosts

- aarch64 - verifies `read_midr_implementer` and `abi-check` on aarch64
- linux - runs `admin/audit-test`, rustdoc, and `just ci`

## Related

- [Fix zeroing harness panics, leak blindspots, and CT test gaps](/quest/m0/fix-zeroing-harness-and-ct-gaps.md) - parallel bug-fix quest from the 2027-01-01 audit
