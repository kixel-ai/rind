# [S] Spike fiat-crypto Curve25519/Ed25519 speed and Aeneas translatability

## Goal

Prototype `rind`'s portable/armv7 Curve25519 and Ed25519 arithmetic over already-pinned `fiat-crypto 0.3.0` (`curve25519_{32,64}` and `curve25519_scalar_{32,64}`) on a scratch branch, measure `portable` (64-bit) and `armv7` (32-bit) speeds against `rind`'s current `curve25519-dalek` rows (go/no-go bar: ≤ 1.20× of current `curve25519-dalek` on every published row, reporting the `aws-lc-rs` C ratio as context), and verify Charon/Aeneas cleanly translates the ladder, Edwards comb, and MSM loops without new hand-models before committing to the `[XL]` Lean proof effort in [fiat-curve25519-replace-dalek](/quest/m3/verified/fiat-curve25519-replace-dalek.md).

Non-goals: merging unproven Curve25519/Ed25519 code into `main`, proving the prototype in Lean during this spike, or removing BoringSSL's `x25519_NEON` assembly on NEON-capable `armv7`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` dependency audit; refined in review): ✅ run a throwaway `[S]` speed + Aeneas-translatability spike first before investing in the `[XL]` Lean proof rewrite, gating go/no-go at ≤ 1.20× of `rind`'s current `curve25519-dalek` rows on every published portable/armv7 Curve25519/Ed25519 benchmark (matching `AGENTS.md`'s 20% rule against the replaced fast path) with `aws-lc-rs` C ratios reported for context (rejected: gating only against `1.20×` of `aws-lc-rs`, which could approve a ~1.9× slowdown over today's `0.58×–0.82×` dalek rows; jumping straight into `[XL]` proofs without benchmarking; dropping `curve25519-dalek` replacement and leaving portable/armv7 permanently `?`).

Why this matters: `docs/benchmarks.md` currently shows `rind` on `curve25519-dalek` running at `0.58×–0.82×` of aws-lc C across portable/armv7 (`ed25519-keygen` 0.59× / 0.70×, `ed25519-sign` 0.67× / 0.68×, `ed25519-verify` 0.61× / 0.82×, `x25519-ecdh` 0.68× / 0.79×, `x25519-keygen` 0.58× / 0.70×). Confirming that `fiat-crypto` (the same 5×51-bit and 10×26/25-bit radices as dalek) plus a fixed-base Edwards comb table and shared `mid/half_size` verification stays within 20% of current `curve25519-dalek` and translates cleanly through Charon/Aeneas derisks the `[XL]` swap.

Implementation (throwaway prototype — land only the recorded measurements & decision on `main`):

1. **Import and wire the 9 `low::` hooks in a scratch checkout**:
   - Extend `admin/import-fiat` locally to import `curve25519_{32,64}` and `curve25519_scalar_{32,64}` from pinned `fiat-crypto 0.3.0` (`67316f05`).
   - Implement the 9 hooks `rind/src/mid/ed25519.rs` and `rind/src/mid/x25519.rs` already call (`curve25519_x25519`, `curve25519_x25519base`, `edwards25519_decode`, `edwards25519_scalarmulbase` with a constant-time fixed-base Edwards comb table, `edwards25519_msm`, `bignum_mul_p25519`, `bignum_neg_p25519`, `bignum_mod_n25519`, `bignum_madd_n25519`) in `low/portable` (keeping `low/arm/curve25519.rs`'s `x25519_NEON` for NEON `armv7`).
   - Pass Wycheproof and differential Ed25519/X25519 tests against `aws-lc-rs`.
2. **Benchmark against `curve25519-dalek` (go/no-go gate) and `aws-lc-rs` (context)**:
   - Measure `x25519-keygen`, `x25519-ecdh`, `ed25519-keygen`, `ed25519-sign`, and `ed25519-verify` on forced `--cfg rind_portable` (both 64-bit and 32-bit limbs) and `armv7` (if host/runner available), plus stripped binary/table size impact.
3. **Check Charon/Aeneas translation**:
   - Run Charon + Aeneas on the prototype portable Curve25519/Ed25519 functions (matching `admin/prove`'s portable/armv7 translation flags) and confirm zero translation blockers or hand-model regressions.
4. **Land outcome**:
   - Record observed benchmark ratios (vs `curve25519-dalek` and vs `aws-lc-rs`), table size, and Aeneas translation notes in [fiat-curve25519-replace-dalek](/quest/m3/verified/fiat-curve25519-replace-dalek.md) and delete this spike quest (unlocking the `[XL]` quest) if every published row stays ≤ 1.20× of current `curve25519-dalek` and Charon/Aeneas translates cleanly; otherwise remove [fiat-curve25519-replace-dalek](/quest/m3/verified/fiat-curve25519-replace-dalek.md) too with the measured reason to stop.

## Related

- [Replace curve25519-dalek on portable/armv7 with Lean-proven fiat-crypto](/quest/m3/verified/fiat-curve25519-replace-dalek.md) - gated `[XL]` implementation and Lean proofs
- [Delete libcrux-hacl-rs, libcrux-macros, and cfg-if from rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) - complementary core `rind` dependency removal
- [kixel-ai/rind#2851](https://github.com/kixel-ai/rind/pull/2851) - draft PR isolating `curve25519-dalek` out of armv7's NIST agreement statements
