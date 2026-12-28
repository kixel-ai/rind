# [M] Triage ten recurring CPU-tier gaps from the December 26 weekly benchmarks

## Goal

Every one of the ten recurring (>1.10× in both the [December 19](https://github.com/kixel-ai/rind/actions/runs/50515632258) and [December 26](https://github.com/kixel-ai/rind/actions/runs/51984721209) scheduled weekly runs) cross-library CPU-tier benchmark gaps reported in [kixel-ai/rind#2971](https://github.com/kixel-ai/rind/issues/2971) is investigated against equivalent setup, teardown, and timing windows and settled — each row either closed by a verified, proof-preserving change confirmed at or below `1.10×` on the affected CPU tier (via a paired measurement or a subsequent weekly `bench.yml` run, requiring no `benchmarks/gaps.toml` entry), or recorded with a measured, supported decision in `benchmarks/gaps.toml` alongside a `benchmarks/data/tiers.json` refresh (`admin/bench-report weekly` + `admin/bench-report render`) so `admin/bench-report gate DIR --scheduled 51984721209` leaves no recorded row undecided and `admin/bench-report render --check` passes. Once [PR #3063](https://github.com/kixel-ai/rind/pull/3063) ([drop-aes192-gcm-custom-asm](/quest/m0/scope-diet/drop-aes192-gcm-custom-asm.md)) lands and a subsequent scheduled weekly `bench.yml` run covers it, also record the `aarch64` `aes192-gcm` `[[gap]]`/`[[slowdown]]` entries `admin/bench-report gate` requires in `benchmarks/gaps.toml` ([kixel-ai/rind#3065](https://github.com/kixel-ai/rind/issues/3065)), copying `first` from that run's gate summary and citing `#3063` (via `pr`) and the 2026-12-27 maintainer decision without re-triaging AES-192-GCM.

Non-goals: adding unproven assembly fast paths (any gap under 20% cannot take an unproven assembly exception under `AGENTS.md`), changing the `1.10×` weekly gate threshold or weakening `admin/bench-report gate`, refreshing the full six-host pre-0.6.0 benchmark report (owned by [bench-report-refresh](/quest/m5/bench-report-refresh.md)), or narrow RSA PKCS#1 row classification (owned by [PR #2974](https://github.com/kixel-ai/rind/pull/2974)).

## Plan

Decided 2026-12-26 (maintainer, `/quest-import`): ✅ keep one combined `[M]` quest in `m5` (`quest/m5/weekly-bench-dec26-gaps.md`), keeping weekly benchmark triage behind `m1`–`m3` proofs and letting `m1`'s [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) land first on the six `*/key` rows (rejected: moving to `m0` ahead of proof work; splitting per algorithm before verifying timing-window parity; folding into [bench-report-refresh](/quest/m5/bench-report-refresh.md)).

The ten recurring gaps (`rind` / fastest comparable library):

- **aarch64 (Neoverse N2) vs BoringSSL:** `aes128-ctr/*/32B` (Dec 19 `2.01×`, Dec 26 `1.30×`), `aes192-ctr/*/32B` (`2.08×`, `1.36×`), `aes256-ctr/*/32B` (`2.11×`, `1.42×`), `aes128-gcm/*/key` (`1.23×`, `1.22×`), `aes192-gcm/*/key` (`1.24×`, `1.23×`), `aes256-gcm/*/key` (`1.20×`, `1.22×`), `chacha20poly1305/*/key` (`1.61×`, `1.44×`).
- **armv7 NEON (Neoverse N2) vs aws-lc-rs:** `aes128-gcm/*/key` (`1.11×`, `1.12×`), `aes192-gcm/*/key` (`1.14×`, `1.14×`).
- **no AVX2 (Xeon 6975P-C / EPYC 7763) vs aws-lc-rs:** `aes192-gcm/*/16KB` (`1.17×`, `1.15×`).

Implementation steps:

1. **Reproduce the December 26 gate and inspect timing windows:**
   - Download the `bench-*` artifacts from run `51984721209`, preserving per-tier directories, and run `admin/bench-report gate DIR --scheduled 51984721209` (once [PR #2974](https://github.com/kixel-ai/rind/pull/2974) lands on `main`, or with its narrow RSA classification applied locally).
   - Check `window_warnings` output (`admin/bench-report:4087`) and per-row setup, teardown, and timing windows before attributing any gap to library speed.
2. **Triage the six AEAD `*/key` setup gaps (`aarch64` vs BoringSSL, `armv7 NEON` vs aws-lc-rs):**
   - Compare what each harness times: `rind-bench/benches/aes_gcm.rs:170-174,516-520` and `rind-bench/benches/chacha20poly1305.rs:74-86` time `rind::aead::Key::new` + `Drop` (which wipes the entire multi-algorithm enum in `rind/src/aead.rs` via `zeroise_value`), while BoringSSL times `EVP_AEAD_CTX_init` + `EVP_AEAD_CTX_cleanup` (`rind-bench-boring/benches/support/aead.rs:1-31`) and aws-lc-rs times `UnboundKey::new` (`rind-bench/benches/aes_gcm.rs:157-162,500-508`).
   - Re-measure after [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) ([PR #2970](https://github.com/kixel-ai/rind/pull/2970)) lands, because replacing the unified `aead::Key` enum with monomorphic `aead::Key<A>` shrinks `Key<ChaCha20Poly1305>` from 896 B `align(64)` to 32 B and eliminates both indirect fn-pointer setup and the oversized enum drop wipe. Measure on the affected `aarch64` tier (hosted `ubuntu-24.04-arm`, Neoverse N2) via scoped `.github/workflows/bench.yml` (`-f benches='aes_gcm chacha20poly1305'`); the `armv7 NEON` rows retire with [drop-armv7-asm-and-proofs](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md).
   - For any `*/key` gap that remains >1.10× after `monomorphic-aead` (for example, GHASH table precomputation vs BoringSSL/aws-lc-rs or required whole-value drop wiping per `AGENTS.md`), check whether a benchmark-parity fix or proof-preserving setup trim closes it; otherwise record the measured breakdown in `benchmarks/gaps.toml` (keeping AES-GCM's single CPU-tier dispatch table per `benchmarks/aead-key-ops.md`).
3. **Triage the three `aarch64` `aes{128,192,256}-ctr/*/32B` gaps vs BoringSSL (`1.30×`–`1.42×`):**
   - Check benchmark parity between `rind-bench/benches/cipher.rs:56-70` (`AesCtr::apply_keystream` under `Dit::hold`) and `rind-bench-boring/benches/cipher.rs:138-180` (`ctx.restart()` + `EVP_EncryptUpdate`).
   - Inspect the short-message path: `rind/src/low/aarch64/aes_ctr.rs:14` dispatches `AesKey::Hw` to `ctr::by8` (`rind/src/low/generic/ctr.rs:32-45`), which copies a 32 B tail into a 128 B stack buffer and executes the 8-block `aes_ctr8_kernel` (128 B) even for a 2-block (32 B) message.
   - Measure on the affected Neoverse N2 tier via a scoped `.github/workflows/bench.yml` dispatch (`-f benches='cipher'`) on `ubuntu-24.04-arm` (not `azure-arm`, which is Neoverse-V3) whether a proven short-tail path using existing proven AES block routines closes all three 32 B rows to or below `1.10×` without regressing 128 B+ throughput or adding unproven assembly; if the win does not hold up or carries disproportionate proof churn for a 32 B AES-CTR tail, record the measured decision in `benchmarks/gaps.toml`.
4. **Triage `no AVX2` `aes192-gcm/*/16KB` vs aws-lc-rs (`1.17×` / `1.15×`):**
   - `rind/src/low/x86_64/aes_gcm.rs:58-77` (`vale()`) excludes `HwKey::Aes192` because Vale only supplies stitched AVX AES-GCM kernels for AES-128 and AES-256, so `no AVX2` (AES-NI + PCLMULQDQ + AVX, without AVX2/VAES) falls through to unstitched `by8` (`rind/src/low/x86_64/aes_gcm.rs:274`).
   - Because `1.15×`–`1.17×` is below `AGENTS.md`'s 20% unproven-fast-path exception bar and AES-192-GCM is unused in TLS 1.3 and QUIC, confirm from the December 26 artifact whether `by8` has any unintended regression and record the measured rationale in `benchmarks/gaps.toml` (unless an audited, proven stitched AES-192 AVX kernel already exists upstream).
5. **Record post-#3063 `aarch64` `aes192-gcm` gaps ([kixel-ai/rind#3065](https://github.com/kixel-ai/rind/issues/3065)):**
   - Once [PR #3063](https://github.com/kixel-ai/rind/pull/3063) ([drop-aes192-gcm-custom-asm](/quest/m0/scope-diet/drop-aes192-gcm-custom-asm.md)) lands and a subsequent scheduled weekly `bench.yml` run covers it, refresh `benchmarks/data/tiers.json` from that run and add the `aes192-gcm` `aarch64` `[[gap]]` and `[[slowdown]]` entries `admin/bench-report gate` requires in `benchmarks/gaps.toml` (`benchmarks/gaps.toml:3-30`): copy `first` from the first slow commit printed in that run's gate summary (the weekly run's HEAD that first observed the slowdown, per `admin/bench-report:4339,4353`), set `pr = "https://github.com/kixel-ai/rind/pull/3063"`, and cite the 2026-12-27 maintainer decision recorded in `drop-aes192-gcm-custom-asm.md` without re-triaging AES-192-GCM (paired `swole` runs in `#3065` measured `1.10×`–`1.28×` vs `aws-lc-rs` on longer `seal`/`open` rows on Neoverse V3 and Apple M5 Pro).
6. **Refresh tier data where needed and verify:**
   - Because `admin/bench-report render` (`load_gaps` in `admin/bench-report:2323-2327`) refuses any `benchmarks/gaps.toml` entry that covers no gap in committed `benchmarks/data/` (where `benchmarks/data/tiers.json` currently holds November 28 run `46185734689`), refresh `benchmarks/data/tiers.json` via `admin/bench-report weekly` and run `admin/bench-report render` whenever adding new weekly `benchmarks/gaps.toml` entries, reconciling any entries that opened or closed since November 28.
   - Verify every row settled by a `benchmarks/gaps.toml` decision is no longer listed as undecided by `admin/bench-report gate DIR --scheduled 51984721209` (and the post-#3063 scheduled run once available), and every row closed by a code change is confirmed at or below `1.10×` by a paired measurement on the affected tier or a subsequent weekly `bench.yml` run (needing no `benchmarks/gaps.toml` entry). Verify `admin/bench-report render --check` and `just ci` pass (plus `just prove lean --changed` if any Rust or proof files change).

## Hosts

- linux - `admin/bench-report`, artifact triage, and scoped `bench.yml` dispatches run on Linux

## Required

- [Drop hand-maintained aarch64 8-way AES-192-GCM assembly and 192-only proofs](/quest/m0/scope-diet/drop-aes192-gcm-custom-asm.md) - must land and appear in a scheduled weekly run before `#3065`'s `aarch64` `aes192-gcm` gaps can be recorded

## Closes

- [#2971](https://github.com/kixel-ai/rind/issues/2971)
- [#3065](https://github.com/kixel-ai/rind/issues/3065)

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - shrinks `Key<ChaCha20Poly1305>` from 896 B to 32 B and removes indirect fn-pointer setup, directly affecting the six `*/key` gaps
- [Drop armv7 assembly, AArch32 HOL Light proofs, and armv7/Android ARM runtime CI](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md) - retires the `armv7 NEON` benchmark rows
- [Refresh the benchmark report before rind 0.6.0](/quest/m5/bench-report-refresh.md) - pre-release multi-host report refresh that rechecks recorded `benchmarks/gaps.toml` entries
