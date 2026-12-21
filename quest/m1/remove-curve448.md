# [M] Remove Curve448 (Ed448 and X448) from rind

## Goal

Remove Ed448 and X448 (Curve448) completely from `rind`—public APIs, `high`/`mid`/`low` Rust and assembly (`curve448_ifma.s`, fiat-crypto `p448`), Lean and HOL Light proofs, `SPECS_AWAITING_GROUNDING` (`Rind.Curve448`), test vectors, benchmarks, and docs—making a clean pre-1.0 breaking removal that sheds ~15k LOC and resolves the `s390x` ctgrind failures ([kixel-ai/rind#2111](https://github.com/kixel-ai/rind/issues/2111)).

Non-goals: removing SLH-DSA, Argon2id, X-Wing, MD5, HPKE, or `rind-aws-lc-rs`, or changing X25519 / Ed25519.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit, superseding the 2026-11-04 Curve448 target in [adoption](/quest/m4/adoption/README.md)): ✅ cut only Curve448 (Ed448 + X448) and keep SLH-DSA, Argon2id, X-Wing, MD5, HPKE, and `rind-aws-lc-rs` (rejected: cutting SLH-DSA/Argon2id/X-Wing/MD5/HPKE/`rind-aws-lc-rs`; keeping Curve448 and fixing `#2111`). Verified zero consumers in `moq`, `kodecs`, `moq.pro`, `rustls`, or any `rind-*` adapter (`rind-rustls/src/sign.rs` only references `SignatureScheme::ED448` in negative unit tests), and Curve448 fails `s390x` ctgrind on the current `[i686, s390x, riscv64]` matrix (`#2111`) with no audited upstream spec.

- **Remove Rust source and assembly:**
  - Remove `rind/src/high/ed448.rs`, `rind/src/mid/ed448.rs`, `rind/src/mid/x448.rs`, `rind/src/mid/curve448.rs`, `rind/src/low/**/curve448*`, `rind/src/low/**/p448*`, and `X448` / `ED448` exports from `rind::agreement`, `rind::signature`, `rind::hpke` (DHKEM(X448, HKDF-SHA512) if present—keep the ECH/X25519/P-256/P-384/ML-KEM HPKE suites intact), and `rind/src/lib.rs`.
  - Keep `rind-rustls/src/sign.rs` negative unit tests compiling cleanly (testing that `rustls::SignatureScheme::ED448` is rejected).
- **Remove proofs, ledger entries, and scripts:**
  - Delete Curve448/Ed448/X448 Lean modules (`proofs/Rind/Curve448*`, `proofs/Rind/*/Curve448*`, `proofs/Rind/*/Ed448*`, `proofs/Rind/*/X448*`), fiat-crypto `p448` axiom/quote bindings, `Rind.Curve448` from `admin/lean_foundations.py` (`SPECS_AWAITING_GROUNDING`), `admin/lean-reviewed`, `proofs/allowed-axioms.jsonl`, `admin/prove`, `admin/apple-bytes`, `admin/vg-bytes`, `admin/ctgrind`, and `admin/sources.toml` / `admin/upstream-licenses.toml` entries no longer used.
  - Note in [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md) and [per-target-spec-glue](/quest/m1/foundations/per-target-spec-glue.md) that the six `p448` operations and `X448` spec glue are gone.
- **Remove tests, vectors, benchmarks, and docs:**
  - Remove Curve448/Ed448/X448 tests, Wycheproof/RFC/4L vectors, fuzz targets, `rind-bench` rows (`x448-ecdh`, `ed448-*`), `benchmarks/verified.toml` entries, and update `README.md`, `ALGORITHMS.md`, `docs/`, and `site/`.
  - Mark the commit/PR as a pre-1.0 breaking change (`feat(rind)!:` or `refactor(rind)!:`) per release policy.
- **Verify:** run `just check`, `just ci`, `admin/ledger check`, `admin/prove bytes`, `admin/ctgrind`, and verify `benchmarks/lean-proofs.json` and `docs/benchmarks.md` render cleanly with zero dangling Curve448 references.

## Closes

- [#2111](https://github.com/kixel-ai/rind/issues/2111)
- [#2161](https://github.com/kixel-ai/rind/issues/2161)
- [#2135](https://github.com/kixel-ai/rind/issues/2135)
- [#2026](https://github.com/kixel-ai/rind/issues/2026)

## Related

- [Classify per-target spec glue under the strict spec-foundation rule](/quest/m1/foundations/per-target-spec-glue.md) - drops `X448` from the audit list once removed
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - drops the six `p448` operations once removed
