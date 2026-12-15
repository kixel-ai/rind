# [M] Simplify x86_64 and aarch64 runtime CPU dispatch to clean monotonic tiers

## Goal

Collapse `rind`'s overfitted x86_64 and aarch64 runtime CPU dispatch into clean, feature-based monotonic tiers per algorithm under `AGENTS.md`'s amended simplicity-versus-speed rule (allowing sub-3% micro-win drops for audit, proof, CT, and tarball savings, while retaining documented >10% measured hardware gaps such as `DESKTOP_ZEN5` RSA-2048 CRT's ~21% mobile-vs-desktop Zen 5 difference unless a simpler replacement matches)—pruning discontinuous 8-interval ChaCha20/ChaCha20-Poly1305 length brackets where a monotonic cutoff stays within budget, evaluating `COFFEE_LAKE_U0` Ed25519 verification, and consolidating redundant overlapping x86_64 AES-GCM engines—shrinking binary size, crates.io tarball weight, proof surface, and constant-time testing combinatorics.

Non-goals: dropping hardware crypto acceleration (`AES-NI`/`VAES`, `AVX2`/`AVX-512`, `NEON`/`Armv8 Crypto`), removing `DESKTOP_ZEN5` for RSA-2048 CRT while mobile Zen 5 still suffers a ~21% regression (`rind/src/low/x86_64/cpu.rs:363-375`, [zen5-mobile-512](/quest/m5/speed/zen5-mobile-512.md)), silently accepting >10% regressions on unmeasured operations, or removing the portable fallback.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ simplify x86_64 and aarch64 runtime dispatch under `AGENTS.md`'s amended <3% / >10% rule—dropping sub-3% micro-wins, discontinuous length brackets, and redundant overlapping engines while protecting >10% measured gaps (such as mobile vs. desktop Zen 5 RSA-2048 CRT) unless benchmarks establish an equally fast replacement (rejected: keeping every stepping gate and discontinuous bracket unconditionally; dropping >10% hardware gaps without measuring all affected operations).

- **Audit & prune model/stepping dispatch (`rind/src/low/x86_64/cpu.rs:709-718,919-927`):**
  - **Retain `DESKTOP_ZEN5` for RSA-2048 CRT** (`cpu.rs:363-375`, ~21% mobile Zen 5 penalty) as an explicit >10% exception documented alongside [zen5-mobile-512](/quest/m5/speed/zen5-mobile-512.md); remove any `DESKTOP_ZEN5` branch whose measured gap is <3%.
  - **Measure `COFFEE_LAKE_U0` (`cpu.rs:479-486`, Ed25519 verify):** benchmark Ed25519 verify with and without the stepping gate; drop `COFFEE_LAKE_U0` only if the regression is <3% at every affected size.
  - Respect the individual settled decision thresholds (5%) already recorded in the core-specific `m5/speed/` quests ([zen5-mobile-512](/quest/m5/speed/zen5-mobile-512.md), [a72-a76-p256-narrow](/quest/m5/speed/a72-a76-p256-narrow.md), [a72-keccak-alt2](/quest/m5/speed/a72-keccak-alt2.md)) rather than overriding them with a blanket 10% bar.
- **Simplify discontinuous byte-length brackets:**
  - `rind/src/low/aarch64/chacha20.rs:89-95` and `rind/src/low/aarch64/chacha20poly1305.rs:95-108`: measure the single best monotonic cutoff (or single routine per tier) across all sizes; note `chacha20poly1305.rs:82-92` records reversals up to 1.38× on specific sizes—replace the 8 discontinuous intervals with a single monotonic threshold only where the worst-case regression is <3%. Try a documented two-region split under the same bound, otherwise retain the existing intervals.
  - `rind/src/low/x86_64/cpu.rs:547-553`: replace per-family ChaCha20-Poly1305 `(705, 449)` / `(865, 577)` / `(321, 321)` tables with one simple monotonic threshold per feature tier (verifying <3% impact across sizes).
- **Consolidate x86_64 AES-GCM engines (`rind/src/low/x86_64/aes_gcm.rs:636-662`):**
  - Reduce the 6 overlapping x86_64 AES-GCM implementations (Graviola short / by8 / AVX-512 by16, HACL\*/Vale AVX, BoringSSL VAES AVX2/AVX-512, VG AVX-512 >= 9216 B, plus SSSE3 vpaes and proven SSE2 fallback) to at most 3 clean tiers (e.g., VAES+VPCLMULQDQ, AES-NI+PCLMULQDQ, and baseline fallback), retaining any engine needed to preserve proof coverage or avoid a regression of 3% or more and removing dead engines, their `.s`/`.rs` code, and redundant proof/CT harness rows.
- **Update proofs, CT matrices, and docs:**
  - Remove obsolete dispatch branches from `proofs/Rind/{X86_64,Aarch64}/`, `sh/cpu-tiers.sh`, `admin/x86-cpus/`, `ALGORITHMS.md`, and `docs/platforms.md`.
- **Validation:** run `swole bench main` across **every affected operation and size** (AES-GCM, ChaCha20, ChaCha20-Poly1305, Ed25519 verify, and RSA-2048 CRT) on x86_64 and aarch64, confirming every dropped branch falls within `AGENTS.md`'s <3% rule (with zero unapproved >10% regressions), measure `rind-rustls` binary size and `.crate` tarball size before and after, and pass `just ci` + `admin/prove lean`.

## Related

- [Deduplicate VG comb tables and shared x86_64 CPUID decoding](/quest/m0/dedup-vg-comb-tables-and-cpuid.md) - shares architectural CPUID decoding cleanly from stepping gates
- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - coordinates which VG tiers remain
- [Prune bespoke MCU and museum-arch code paths in favor of portable](/quest/m1/prune-bespoke-mcu-and-exotic-paths.md) - sibling platform diet
- [Mobile Zen 5 measures its 512-bit kernels and both core types](/quest/m5/speed/zen5-mobile-512.md) - tracks the >10% Zen 5 mobile vs. desktop gap
