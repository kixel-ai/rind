# [S] Audit and prune unproven microarch-stepping, crossover, and VEX re-encoding tiers

## Goal

Audit every unproven / unaudited (`?`) performance-selection dispatch branch on `x86_64` — specifically vendor/die/stepping checks (`DESKTOP_ZEN5` model `44h`, `FAMILY_19H`, `FAMILY_1AH`, and `INTEL` in `runs_vg`), byte-length crossover tables (`runs_vg` in `rind/src/low/x86_64/cpu.rs` and `aes_gcm::vg` cutoffs in `rind/src/low/x86_64/aes_gcm.rs`), `HaveFp16ForVgHmac`, the hand-re-encoded VEX `AVX-IFMA` Curve25519 tier (`rind/src/low/x86_64/avx_ifma/` + `rind/src/low/x86_64/curve25519_avx_ifma.rs` + `proofs/verified-garbage/AvxIfma/`), and redundant `Have*` capability tokens in `rind/src/low/x86_64/cpu.rs` — deleting any unproven branch verified `<20%` (and collapsing subsumed tokens) in the same PR while routing any audited/proven (`✓`) branch (such as Vale's AES-GCM cutoffs) to a `Maintainer:` decision in PR `## Waiting`.

Non-goals: touching **any** side-channel mitigation guard (`DIT`, `SB`, or `APPLE_CORE` in `rind/src/low/aarch64/cpu.rs`, or `Mcdt` / `is_intel()` in `rind/src/low/mcdt.rs` — strictly out of scope and forbidden to remove), duplicating `<20%` VG routine pruning already tracked in `/quest/m0/proof-speed/prune-vg-proofs.md`, deleting any audited/proven (`✓`) path or `>=20%` tier without maintainer approval, deleting a crossover while keeping both underlying routines when a sweep shows mid-size regression, or amending `AGENTS.md` policy wording without explicit maintainer sign-off in PR `## Waiting`.

## Plan

Decided 2026-12-26 (maintainer, `/quest-plan` clean-room architecture):
- ✅ Audit and immediately delete any **unproven / unaudited (`?`)** stepping, die-model, crossover (when retiring a routine or verified regression-free across the cutoff band), or VEX re-encoding branch verified `<20%` on the host that actually executes it, pausing on a `Maintainer:` decision in PR `## Waiting` for any audited/proven (`✓`) path, any `>=20%` tier, or any `AGENTS.md` 2-tier policy wording change (rejected: report-only audit with zero deletions; automatically deleting audited/proven paths).

Implementation guidance:
1. **Inventory & host-matched paired `swole` measurements (strictly performance-selection branches):**
   - Enumerate only implementation-selection branches in `rind/src/low/x86_64/cpu.rs`, `rind/src/low/x86_64/aes_gcm.rs`, and `rind/src/low/x86_64/curve25519_avx_ifma.rs` (`rind/src/low/x86_64/avx_ifma/`) not already retired by `/quest/m0/proof-speed/prune-vg-proofs.md`. Explicitly exclude `DIT`, `SB`, `APPLE_CORE`, and `Mcdt` (`low/mcdt.rs`).
   - Run paired `swole` measurements on the exact host that exercises each branch (`docs/benchmarks.md`):
     - `fedora` (AMD Ryzen 9 9950X): `DESKTOP_ZEN5` (RSA-2048/3072/4096 CRT form-512 vs default), `FAMILY_1AH` (`runs_vg` cutoffs), and `aes_gcm::vg` (`zen5` / `VG_FROM` cutoff in `rind/src/low/x86_64/ghash.rs` and `aes_gcm.rs`).
     - `desktop` (Intel Core Ultra 7 270K Plus, no AVX-512): Arrow Lake VEX `AVX-IFMA` Curve25519 (`X25519` and `Ed25519` verify) vs s2n-bignum ADX / standard path, and Vale's `VAES_AVX2` short-open cutoff in `aes_gcm.rs` (audited/proven — route to `## Waiting`).
     - `azure-x64` (Intel Xeon 6973P-C, AVX-512): `HaveFp16ForVgHmac` HMAC-SHA-384/512 key setup and Intel `runs_vg` cutoffs (`INTEL`).
     - `FAMILY_19H` (Zen 4): measure on a Zen 4 host if available; otherwise leave `FAMILY_19H` untouched and note the unmeasured host in the PR body.
   - For **every** measured branch, verify positively (e.g. `gdb` breakpoint counts or symbol trace, matching `/quest/m0/proof-speed/prune-vg-proofs.md`) that the native build actually entered the branch under test so a never-taken branch cannot masquerade as a `0%` delta.
   - For **byte-length crossovers** (`runs_vg`, `aes_gcm`), measure a dedicated size sweep around each cutoff (e.g., 256 B–1024 B for `runs_vg`, since published ChaCha20-Poly1305 rows are 32 B, 1350 B, and 16 KB and `ALGORITHMS.md` already records Zen 4 vs Zen 5 divergence at 640 B). Delete a crossover only when doing so also retires a routine/proof or shows no material regression across the sweep band.
2. **Delete `<20%` unproven branches & collapse redundant `Have*` tokens:**
   - Remove every unproven/unaudited (`?`) branch verified `<20%` on its matching host (together with dead `cpuid` vendor/family/model flags, test overrides such as `FORCE_RSA_FORM512` if unused, and any orphaned Lean proofs such as `proofs/verified-garbage/AvxIfma/`, `proofs/Rind/X86_64/AvxIfmaCurve25519.lean`, and `proofs/Rind/X86_64/Ed25519AvxIfma.lean` if VEX `AVX-IFMA` is dropped).
   - Collapse `Have*` capability tokens in `rind/src/low/x86_64/cpu.rs` that check identical or strictly-subsumed feature bitmasks after pruning, without relaxing any instruction precondition required by Lean/HOL Light proofs.
3. **Decision gate & validation:**
   - Record the complete before/after measurement table (including host CPU, branch-taken verification, and crossover sweeps) in the PR body. Pause under PR `## Waiting` with a `Maintainer:` choice for any audited/proven (`✓`) branch (such as Vale AES-GCM cutoffs), any `>=20%` tier, or any proposed `AGENTS.md` / `docs/platforms.md` 2-tier policy wording.
   - Verify with `just prove lean --changed`, `admin/ledger check`, `admin/ctgrind`, and `just ci`.

## Hosts

- x86_64 - requires `fedora` (Ryzen 9 9950X for `DESKTOP_ZEN5`, `FAMILY_1AH` `runs_vg`, and `aes_gcm::vg`), `desktop` (Arrow Lake for `AVX-IFMA` and Vale `VAES_AVX2` cutoffs), and `azure-x64` (Xeon for `HaveFp16ForVgHmac` and Intel `runs_vg` cutoffs)

## Related

- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - applies the 20% bar to vendored VG assembly roots
- [Triage ten recurring CPU-tier gaps from the December 26 weekly benchmarks](/quest/m5/weekly-bench-dec26-gaps.md) - tracks weekly cross-tier benchmark gaps
