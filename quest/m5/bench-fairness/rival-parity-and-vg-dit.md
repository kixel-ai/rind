# [S] Fix verified-garbage DIT/HKDF/HMAC, RustCrypto SEC1/Argon2, and libcrux X-Wing parity

## Goal

Eliminate the remaining cross-library setup and work asymmetries in `rind-bench`: give `verified-garbage` the same held AArch64 `PSTATE.DIT` guard as `rind`, update `verified-garbage`'s HMAC and HKDF rows to its intended public APIs, align `rustcrypto`'s EC public-key serialization and Argon2id memory zeroization with other libraries, align `libcrux`'s X-Wing keygen output, and fix minor `black_box` omissions.

Non-goals: modifying `verified-garbage` itself, exposing `verified-garbage` in public reports (it remains internal for `benchmarks/gaps.toml` tracking), changing `aws-lc-rs`/`ring`/`OpenSSL`/`BoringSSL` rows (covered by sibling quests), or updating `benchmarks/gaps.toml` on non-AArch64 hosts (left to [bench-report-refresh](/quest/m5/bench-report-refresh.md) or follow-up triage if new AArch64 gaps appear).

## Plan

Decided 2026-12-19 (maintainer, `/quest-plan`):
- ✅ Wrap `verified-garbage` setups so AArch64 `PSTATE.DIT` is held across timed loops, matching `rind::cpu::Dit::hold()` (rejected: leaving `verified-garbage` paying per-call DIT toggles on AArch64).
- ✅ Include other rivals' verified parity bugs (`verified-garbage` HMAC/HKDF, `rustcrypto` SEC1 serialization and Argon2id `zeroize`, `libcrux` X-Wing keygen) alongside `aws-lc-rs`, `OpenSSL`, and `BoringSSL` (rejected: narrowing the plan to only those four libraries).

Implementation steps:
- **`verified-garbage` AArch64 `PSTATE.DIT` guard (`rind-bench/benches/*`):**
  - Note: pinned `verified-garbage` (`c692639`) exposes closure-based `verified_garbage::dit::scope` rather than an RAII guard, and its `vg_dit_enter()` checks the hardware `PSTATE.DIT` bit directly (`src/dit.rs:255-298`). Holding `common::Dit::hold(...)` (or `common::dit`) in every secret-handling `verified_garbage` benchmark's `setup` sets `PSTATE.DIT = 1` on the benchmark thread for the entire loop, so `verified-garbage`'s internal `enter!` guard reads `PSTATE.DIT == 1` and skips toggling/clearing DIT per call — identical to running inside `verified_garbage::dit::scope` — and drops cleanly when setup drops.
  - Apply `common::Dit::hold` / `common::dit` / `common::restore_dit` across all secret-handling `verified_garbage` rows (`aes_gcm.rs`, `chacha20poly1305.rs`, `cipher.rs`, `hmac.rs`, `hkdf.rs`, `pbkdf2.rs`, `p256.rs`, `p384.rs`, `p521.rs`, `x25519.rs`, `ed25519.rs`, `rsa_priv.rs`, `mlkem.rs`, `mldsa.rs`). Leave public-only rows (unkeyed hashes and signature verification) unguarded just as `verified-garbage` marks them `Why::UnkeyedHash`/`Why::Verify`.
- **`verified-garbage` HMAC and HKDF (`rind-bench/benches/hmac.rs`, `rind-bench/benches/hkdf.rs`):**
  - In `hmac.rs`, switch one-shot `verified_garbage` rows from 3-step `Hmac::new(&KEY)` + `update` + `finalize` to one-shot `Hmac::<$vg>::mac(&KEY, input)` (already called in setup).
  - In `hkdf.rs`, replace the hand-rolled `vg_extract_expand` and `vg_expand` helpers (whose stale comment says `verified-garbage has no HKDF` and which re-key `Hmac::new(prk)` on every `expand` iteration) with `verified_garbage::kdf::hkdf::Hkdf::<$vg>`: call `Hkdf::<$vg>::new(Some(b"salt"), &SECRET).expand(INFO[0], &mut out)` in `extract_expand`, and construct `Hkdf::<$vg>::new(Some(b"salt"), &SECRET)` once in `expand` setup so timed `expand` calls `hkdf.expand(INFO[0], &mut out)` with pre-keyed PRK states matching `rind`, `ring`, and `rustcrypto`.
- **`rustcrypto` parity (`rind-bench/benches/{p256,p384,p521,argon2}.rs`, `rind-bench/Cargo.toml`):**
  - In `p{256,384,521}_{ecdh,keygen}::p*_rustcrypto`, serialize `our_private_key.public_key()` to uncompressed SEC1 bytes (`to_sec1_bytes()` / `to_encoded_point(false)`) inside `black_box(...)`, matching every other library in those tables (`rind`, `ring`, `aws-lc-rs`, `openssl`, `boringssl`, `graviola`, `libcrux`, `verified-garbage`).
  - In `rind-bench/Cargo.toml`, add `"zeroize"` to the `argon2` dev-dependency features (`features = ["alloc", "zeroize"]`) and add `zeroize` as a direct dev-dependency (already in `Cargo.lock`). Because `argon2 0.6.0`'s internal `Blocks::drop` (`src/block.rs:191-201`) deallocates directly without zeroizing even with `"zeroize"` enabled, update `rind-bench/benches/argon2.rs`'s `rustcrypto` row to allocate `let mut blocks = vec![argon2::Block::new(); ctx.params().block_count()]`, call `ctx.hash_password_into_with_memory(PASSWORD, SALT, out, &mut blocks).unwrap()`, and call `blocks.zeroize()` inside the timed call so allocation and matrix wiping both match `rind::argon2`'s `Argon2Memory::drop`.
- **`libcrux` X-Wing keygen parity (`rind-bench/benches/xwing.rs`):**
  - In `xwing_keygen::libcrux_kem`, drop `sk.encode()` so the timed row calls `black_box((sk, pk.encode()))` instead of heap-allocating and serializing the private key as well, matching `rind`, `rustcrypto`, and `boringssl`.
- **Minor `black_box` hygiene (`rind-bench/benches/{chacha20poly1305,xchacha20poly1305}.rs`):**
  - Pass `black_box(&super::KEY)` in `chacha20poly1305::rind::key` (`chacha20poly1305.rs:77`), matching `aes_gcm.rs:171` and `xchacha20poly1305.rs:56`.
  - `black_box` the returned nonce/tag outputs in `xchacha20poly1305.rs` (`rind`, `rustcrypto`, `graviola`).
- **Verification:**
  - Run `cargo bench -p rind-bench --bench aes_gcm --bench chacha20poly1305 --bench xchacha20poly1305 --bench cipher --bench hmac --bench hkdf --bench pbkdf2 --bench argon2 --bench p256 --bench p384 --bench p521 --bench x25519 --bench ed25519 --bench rsa_priv --bench mlkem --bench mldsa --bench xwing` to confirm all rows compile and pass setup checks.
  - Run paired `nix run .#swole -- bench main -- -p rind-bench --bench hmac --bench hkdf --bench p256 --bench xwing --bench argon2` to confirm the expected `verified-garbage` HKDF/HMAC and `libcrux` X-Wing fixes, `rustcrypto` SEC1 cost, and `rustcrypto` Argon2id matrix zeroization.
  - Run `just ci`.

## Related

- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - re-measures all hosts and triages any new `verified-garbage` AArch64 gaps
