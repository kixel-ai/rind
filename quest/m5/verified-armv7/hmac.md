# [M] armv7's HMAC-SHA1 and HMAC-SHA256 are proven

## Goal

`rind::hmac` over SHA-1 and SHA-256 is proven in Lean on armv7 across every CPU tier (integer, NEON, and crypto-extension), and `benchmarks/verified.toml` carries armv7 `hmac-sha1/*` and `hmac-sha256/*` entries once every represented CPU tier is covered.

Non-goals: proving armv7 HKDF or PBKDF2 (separate follow-up work).

## Plan

Split out of [armv7's SHA-1 quest](/quest/m5/verified-armv7/sha1.md) by maintainer decision on 2026-12-06 ([kixel-ai/rind#1458](https://github.com/kixel-ai/rind/pull/1458#issuecomment-7462652264)): ✅ cover armv7 HMAC-SHA1 and HMAC-SHA256 together in one quest (rejected: proving armv7 HMAC-SHA1 inside `#1458`).

- Compose the armv7 `sha1_hashSpec` (from `#1458`) and SHA-256 `Hash` contracts (`proofs/Rind/Armv7/ShaBlocks.lean` and `proofs/Rind/Armv7/DigestApi.lean`) with the shared `rind::hmac` (`rind/src/high/hmac.rs`) Lean proof glue already used on x86_64 and aarch64.
- Cover all API paths and tiers: short and long keys (block-size hashing), streaming updates versus reset/finalize, and runtime CPU feature dispatch across integer (`nohw`), NEON, and crypto-extension (`hw`) routines. Keep functional composition clearly separated from trace/constant-time guarantees.
- Add armv7 `hmac-sha1/*` and `hmac-sha256/*` rows to `benchmarks/verified.toml` only for tiers fully covered by the Lean proofs and passing `admin/prove lean` and `admin/prove bytes`, then re-render the benchmark report artifacts if needed (`admin/bench-report render --check`).

## Required

- [armv7's SHA-1 is proven](/quest/m5/verified-armv7/sha1.md) - lands armv7's SHA-1 block and digest contracts that HMAC-SHA1 composes over

## Closes

- [#1623](https://github.com/kixel-ai/rind/issues/1623)
