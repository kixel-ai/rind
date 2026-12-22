# [S] Align README and site claims with verified reality

## Goal

Audit and tighten every inaccurate verification, zeroing, panic-freedom, constant-time, and provenance claim across `README.md`, `site/src/lib/rigor.ts`, `site/src/lib/landing.ts`, `docs/audit/`, and `docs/platforms.md` so every public statement matches the actual proof, audit, and debug-build state before announcing.

Non-goals: rewriting marketing prose wholesale or drafting the announcement blog post (owned by [correctness-announcement](/quest/m2/correctness-announcement.md)).

## Plan

Verified 2026-12-21 (fresh pre-announcement audit):
- **`site/src/lib/rigor.ts:10`** claims *"Rind’s proofs rely on a foundation of audited, human-written work. It is fully verified, provided the underlying sources are correct."* — false while only 3 `rind` entries (`aarch64` X25519, `aarch64` SHA-3, `portable` SHA-3) earn `✓` and 0 of 15 TLS 1.3 rows earn `✓`.
- **`README.md:20-21` and `site/src/lib/rigor.ts:48-50`** claim every assembly instruction is modeled against Arm's Sail spec, Kraken, and `s2n-bignum` — false while Sail (`ArmPilot`) and Kraken grounding are still partial and `proofs/Foundations/Isa/Observer.lean:5` is an unaudited x86 leakage policy.
- **`README.md:32` and `site/src/lib/landing.ts:48`** claim *"on return a routine's scratch space and temporary registers hold no secret-derived data"* — directly contradicts `README.md:187-189`, `AGENTS.md`, and code (`low/x86_64/argon2.rs`, `curve25519_ifma.rs`, vector registers stay unwiped; only vendored VG routines scrub scratch/registers).
- **`README.md:28`** states *"Branches and memory addresses never depend on secret data"* without qualifying Argon2id's RFC 9106 exception or unproven paths.
- **`README.md:30`** claims *"No panics: The Rust code never panics, whatever the input"* linking `PanicFree.lean`, overstating while [panic-freedom](/quest/m2/tcb/panic-freedom/README.md) still has open `#[expect]` discharges and `PanicFree` covers listed translated entry points under input bounds.
- **`docs/audit/scope.md:107`** cites a stale count of 407 axioms (actual `proofs/allowed-axioms.jsonl` has 427).
- **`docs/audit/overview.md:71-73` and `site/src/lib/rigor.ts:134-137`** present `cargo-vet` and `hol-axioms` without disclosing that 4/4 `supply-chain/audits.toml` entries are LLM-written, `supply-chain/config.toml` carries 33 exemptions (including `curve25519-dalek`, `getrandom`, `libc`, `libcrux-hacl-rs`) and `criteria = []` on adapter crates, and `admin/hol-axioms` is AI-authored.
- **Dependents' debug builds (`Cargo.toml:66-85`):** Cargo ignores workspace `[profile.dev.package.*]` overrides in downstream crates, so external consumers building `rind` in debug mode on `armv7` or portable targets execute secret-dependent branches in `curve25519-dalek` and `subtle` without any warning in `README.md` or `docs/platforms.md`.

Steps:
- Fix each overclaim above across `README.md`, `site/src/lib/rigor.ts`, `site/src/lib/landing.ts`, `docs/audit/overview.md`, and `docs/audit/scope.md`, keeping prose concise and accurate per `AGENTS.md`.
- Add a concise note in `docs/platforms.md` (and link from `README.md` if appropriate) warning downstream consumers that debug builds on `armv7` / portable require `[profile.dev.package.{curve25519-dalek,subtle}]` overrides for constant-time execution.
- Verify `just ci` (`site` tests and link checks) passes cleanly.

## Related

- [Fix weekly nanoda build and refresh stale ECDSA lean-proofs.json verdicts](/quest/m0/fix-nanoda-and-stale-verdicts.md) - restores green weekly `nanoda` runs
- [Narrow ML-DSA rej_eta ctgrind declassification, audit signing declassifications, and make Zeroable unsafe](/quest/m1/ct-declassification-and-zeroable-hardening.md) - narrows `rej_eta!` declassification and audits ML-DSA signing's declassifications
- [The correctness post and rind.kixel.me are announced](/quest/m2/correctness-announcement.md) - depends on accurate public claims
