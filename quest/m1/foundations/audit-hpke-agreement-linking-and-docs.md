# [S] Measure #3012 hpke/adapter binary bloat and reconcile linking documentation

## Goal

Measure the actual stripped release binary size of `hpke` and adapter (`rind-ring`, `rind-rustls`, `rind-dimpl`) consumers after [#3012](https://github.com/kixel-ai/rind/pull/3012)'s enum-dispatch refactor, split or gate post-quantum KEMs out of DHKEM-only `hpke` linking if practical without breaking Aeneas translation, reconcile all linking claims in `docs/architecture.md`, `rind/src/lib.rs`, `rind/src/high/hpke.rs`, and `rind/src/high/agreement.rs` with measured reality, and clean up `UPSTREAM.md:347`'s stale `algorithms!` macro note from [#2699](https://github.com/kixel-ai/rind/pull/2699).

Non-goals: reverting [#3012](https://github.com/kixel-ai/rind/pull/3012)'s Aeneas translation wins, monomorphizing `hpke::Suite` (explicitly kept runtime-negotiated per [hpke-typing-and-must-use](/quest/m4/api-cleanup/hpke-typing-and-must-use.md)), or migrating ECDSA (now owned by [monomorphic-ecdsa](/quest/m1/foundations/monomorphic-ecdsa.md)).

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` PR audit): ✅ keep [#3012](https://github.com/kixel-ai/rind/pull/3012)'s Aeneas wins, measure real `hpke`/adapter binary bloat, fix/retract false linking claims in docs (or gate PQ KEMs in `hpke`), and pause [#2973](https://github.com/kixel-ai/rind/pull/2973) for ECDSA in favor of [monomorphic-ecdsa](/quest/m1/foundations/monomorphic-ecdsa.md) (rejected: reverting `#3012`; proceeding with `#2973` on ECDSA and silently dropping linking guarantees across every asymmetric module).

Evidence from audit of `#3012` (`68618d2fb`):
- `rind/src/high/hpke.rs:468-476,516-525,546-569,648-670,710-724,740-748`: non-`#[inline]` methods match all 5 `Decap`/`Encap` variants (calling `#[inline(never)] ZeroableBox::free` on all 4 PQ KEMs) and pass runtime `dh.agreement` into `agreement::*`, so using `DHKEM_X25519_HKDF_SHA256` unconditionally links X25519, P-256, P-384, P-521, ML-KEM-512/768/1024, and X-Wing.
- `rind/src/high/agreement.rs:211-272`: `generate_on`/`load_on` return a multi-variant `Drop` enum across `sret`, and `to_pkcs8`/`to_scalar` are not `#[inline]`, pulling all 4 curves into `rind-ring::agreement::X25519`, `rind-dimpl`, and `rind-rustls::kx_group` (including P-521, which `rind-ring` does not even expose).
- The 2026-12-24 spike only measured `admin/build-cost-fixtures/rind/src/main.rs`, which never imports `hpke`. Meanwhile `docs/architecture.md:10-25`, `rind/src/lib.rs:49`, `rind/src/high/hpke.rs:44-46`, and `rind/src/high/agreement.rs:29-32` still assert that binaries link only the curves/KEMs they name.

Implementation steps:
1. **Measure real stripped binary sizes (`--release`, no LTO and with `lto = "thin"`):**
   - Measure minimal binaries importing: (a) `rind::hpke::DHKEM_X25519_HKDF_SHA256` only, (b) `rind_ring::agreement::X25519` only, and (c) `rind_rustls` ECH with `DH_KEM_X25519_HKDF_SHA256_AES_128`, comparing `68618d2fb^` vs `HEAD` (using `nm` / `twiggy` or section sizes to record exact symbol pull-in).
2. **Mitigate or document honestly:**
   - Check whether marking `agreement::PrivateKey::{to_pkcs8, to_scalar}` `#[inline]` or splitting DHKEM-only `hpke` dispatch from PQ KEMs (e.g. gating PQ `hpke` variants or separating DHKEM vs PQ `Decap`/`Encap` paths where Aeneas still translates cleanly) meaningfully recovers stripped size; implement only what stays Aeneas-clean and measurably helps.
   - Update `docs/architecture.md:10-25`, `rind/src/lib.rs:49`, `rind/src/high/hpke.rs:44-46`, and `rind/src/high/agreement.rs:29-32` so every linking claim accurately matches the measured symbols (and note the `pub const` vs `pub static` split inside `hpke`).
   - Also update `UPSTREAM.md:347` to remove the stale reference to the deleted `algorithms!` macro from `#2699`.
3. **Validation:**
   - Record before/after byte measurements in the PR body, and run `just prove lean --changed` (if Rust changes) and `just ci`.

## Related

- [Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them](/quest/m1/foundations/enum-dispatch-retire-models.md) - Slice 3 now excludes ECDSA and measures RSA/OAEP impact
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m1/foundations/monomorphic-ecdsa.md) - replaces enum-dispatch for ECDSA while preserving dead-code stripping
- [Type HPKE encapsulated keys, add detached-tag HPKE methods, and enforce #[must_use] on signatures and secrets](/quest/m4/api-cleanup/hpke-typing-and-must-use.md) - keeps HPKE runtime-negotiated
