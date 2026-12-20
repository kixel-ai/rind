# [S] Optimize aws-lc-rs public APIs, drop rustls HPKE, and unify one-shot hash benches

## Goal

Optimize every suboptimal `aws-lc-rs` public-API benchmark in `rind-bench` (`sha1`, `sha2`, `mlkem`, `mldsa`), standardize the one-shot hash tables (`sha1`, `sha2`, `sha3`, `md5`) on each library's public one-shot `digest()` API, and remove the misattributed `rustls::crypto::aws_lc_rs::hpke` rows from `rind-bench` and `admin/bench-report` (listing HPKE as missing from `aws-lc-rs`'s public API).

Non-goals: changing `ring` rows outside the one-shot hash tables (audited and already optimal through its public API), changing `sha256_updates` (which intentionally benchmarks streaming updates), adding a raw `aws-lc-sys` HPKE benchmark, or re-measuring all report hosts.

## Plan

Decided 2026-12-19 (maintainer, `/quest-plan`):
- ✅ Standardize `sha1`, `sha2`, `sha3`, and `md5` tables on each library's public one-shot `digest()` API, leaving streaming coverage to `sha256_updates` (rejected: keeping streaming `Context` across one-shot hash tables and moving `libcrux`/`boringssl`/`openssl` onto per-call streaming contexts).
- ✅ Remove `aws-lc-rs` HPKE rows and list HPKE as missing from `aws-lc-rs`'s public API in `docs/benchmarks.md` and `README.md` (rejected: relabeling `rustls::crypto::aws_lc_rs::hpke` as a separate row; keeping as-is under `aws-lc-rs`). Culprit: [kixel-ai/rind#2033](https://github.com/kixel-ai/rind/pull/2033) abandoned direct `aws-lc-sys` HPKE and left `rustls::crypto::aws_lc_rs::hpke` under `aws-lc-rs`, where `rustls 0.23.48` re-expands the AES-128 key schedule on every `seal`/`open`, recomputes the recipient's X25519 public key on every `setup_recipient` (two scalar multiplications), double-extracts `"secret"`, and allocates `Box`/`Vec`s per call.

Implementation steps:
- **One-shot hash tables (`rind-bench/benches/{sha1,sha2,sha3,md5}.rs`):**
  - Switch `aws_lc_rs` in `sha1.rs`, `sha2.rs`, and `sha3.rs` from `Context::new` + `update` + `finish` to `aws_lc_rs::digest::digest(&alg, input)`. In `aws-lc-rs 1.19`, `digest::digest` calls stack-only `aws_lc::SHA1`/`SHA256`/`SHA384`/`SHA512`/`SHA512_256` directly, eliminating the per-call heap `OPENSSL_malloc`/`OPENSSL_free` inside `EVP_DigestInit_ex` on SHA-1 and SHA-2.
  - Switch `rind`, `ring`, `rustcrypto`, `graviola`, and `verified_garbage` in `sha1.rs`, `sha2.rs`, `sha3.rs`, and `md5.rs` to their public one-shot APIs (`rind::digest::digest`, `ring::digest::digest`, `<Hash as Digest>::digest`, `graviola::hashing::Sha*::hash`, `verified_garbage::hashes::*::digest`). In `verified-garbage`, `Sha1::digest`/`Sha256::digest`/`Sha384::digest`/`Sha512::digest`/`Sha512_256::digest` dispatch directly to single-call `vg_*_digest_auto` kernels without three-step dispatch or state wipe.
  - Leave `sha256_updates` (`sha2.rs`) streaming on `Context::new` + chunked `update` + `finish`.
- **`aws-lc-rs` ML-KEM keygen (`rind-bench/benches/mlkem.rs`):**
  - In `mlkem512_keygen::aws_lc_rs`, `mlkem768_keygen::aws_lc_rs`, and `mlkem1024_keygen::aws_lc_rs`, drop the redundant `decaps.encapsulation_key().unwrap()` call and `black_box(kem::DecapsulationKey::generate(&kem::$aws).unwrap())` directly. `DecapsulationKey::generate` already generates the complete keypair; `encapsulation_key()` unnecessarily clones `EVP_PKEY` and runs `marshal_raw_public_key` (allocating and immediately dropping an 800/1184/1568-byte `Vec<u8>`). Keep `mlkem768_combined` calling `encapsulation_key().key_bytes()` where public bytes are required.
- **`aws-lc-rs` ML-DSA `load_verify` (`rind-bench/benches/mldsa.rs`):**
  - Switch `mldsa*_load_verify::aws_lc_rs` from `ParsedPublicKey::new(&$aws_verify, public_key).unwrap().verify_sig(MESSAGE, signature)` (which copies the 1312–2592 B key bytes into a `Box<[u8]>` in addition to `EVP_PKEY` parsing) to `UnparsedPublicKey::new(&$aws_verify, public_key).verify(MESSAGE, signature)`. Keep cached `mldsa*_verify::aws_lc_rs` on `ParsedPublicKey`.
- **Remove `aws-lc-rs` HPKE (`rind-bench/benches/hpke.rs`, `admin/bench-report`, `admin/bench-report-test`):**
  - Remove the `aws_lc_rs` benchmark rows and `rustls::crypto::aws_lc_rs::hpke` helper from `rind-bench/benches/hpke.rs`.
  - Mirror [kixel-ai/rind#2103](https://github.com/kixel-ai/rind/pull/2103) in `admin/bench-report`: filter stale saved `hpke-*/aws-lc-rs` rows out of `comparable()` so pre-refresh host data in `benchmarks/data/*.json` renders cleanly without showing removed rows, add HPKE to `aws-lc-rs`'s `UNTIMED` / missing-API list, and update `admin/bench-report-test` with a regression test covering stale saved `aws-lc-rs` HPKE rows.
  - Re-render `docs/benchmarks.md`, `README.md`, `benchmarks/report.json`, and `benchmarks/overview*.svg` via `admin/bench-report render`.
- **Verification:**
  - Run `cargo bench -p rind-bench --bench sha1 --bench sha2 --bench sha3 --bench md5 --bench mlkem --bench mldsa --bench hpke` to confirm every modified target compiles and passes its setup assertions.
  - Run `nix run .#swole -- bench main -- -p rind-bench --bench sha2 --bench mlkem --bench mldsa` (scoped to affected rows) to verify the `aws-lc-rs` speedups on `sha2`, `mlkem*_keygen`, and `mldsa*_load_verify`.
  - Run `admin/bench-report-test`, `admin/bench-report render --check`, and `just ci`.

## Related

- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - picks up updated `aws-lc-rs` and hash numbers on all hosts
