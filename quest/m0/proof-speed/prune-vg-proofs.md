# [L] Prune vendored VG proofs to owned high-win routines

## Goal

`rind` stops blindly mirroring `pyca/verified-garbage`'s 4,015-file transitive `Artifacts.*` closure: `proofs/verified-garbage/` holds only VG's `TCB/` ISA models (`X86_64`, `AArch64`), the specific high-benchmark-win VG routines `rind` keeps (pruning routines whose non-VG `s2n-bignum`/`aws-lc`/`BoringSSL`/`mlkem-native` fallback is within the amended `AGENTS.md` <3% threshold), and their minimal pruned, kernel-checked Lean proofs owned directly in this repository—completely severing unrelated algorithms (Blowfish, RC4, SM4/SM4-GCM, BrainpoolP256–P512, P-224, Camellia, RC2, FFDH) and unused variants. Unchanged pruned VG modules hit the unified per-module `kernel-replay` cache in [verdict-cache-and-streaming-replay](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) automatically without a second VG-specific cache layer. VG is never trusted as an axiom.

Non-goals: trusting VG as an unverified upstream axiom, dropping VG's `TCB/` ISA models used by `RindIsa`/`ArmPilot`, adding a bespoke VG-only verdict cache that bypasses `admin/kernel-replay.lean`, or leaving unbridged hand-restated VG axioms on kept routines.

## Plan

The AArch64 RSA audit now registers only `vg_rsa_public_precompute` in
`VgOwned.Rsa.AArch64`. Its direct imports replace the RSA registration
list and remove 218 vendored modules, including the AArch64 FFDH proofs.
Continue with the remaining registration lists and shared helpers. The
benchmark audit below still covers every assembly root.

Decided 2026-12-14 (maintainer, `/quest-plan`, superseding the 2026-12-04 raw-mirror and no-drop rulings in [verified](/quest/m2/verified/README.md)): ✅ take ownership of a pruned subset of VG (keep only high-win routines + minimal kernel-checked proofs + `TCB/` ISA models; sever the 4,015-file upstream mirror), rely on the single unified `main`-only per-module Lean verdict cache in [verdict-cache-and-streaming-replay](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) rather than a separate VG cache layer, and apply `AGENTS.md`'s amended <3% simplicity-versus-speed threshold when deciding which VG routines earn their proof and tarball cost (rejected: dropping all 60+ VG assembly routines completely; keeping the full 4,015-file raw mirror behind a `REV` cache; maintaining a second VG-specific verdict cache). Why: VG is AI-generated code and cannot be trusted as an axiom, so we must check its Lean proofs ourselves—but mirroring `VerifiedGarbage.Artifacts.*` pulled 4,015 files / 1.24M LOC / 4.77 GiB of `.olean`+IR (including Blowfish, RC4, 44 SM4 modules, Brainpool, P-224, and 69 FFDH modules) into every strict Lean run, pushing warm `admin/prove lean` past 90 minutes and blocking releases.

- **Benchmark audit derived dynamically from `ROOTS` (`admin/import-vg:43-151`, currently 40 x86_64 + 26 aarch64 = 66 roots):**
  - Measure every VG root in `admin/import-vg`'s `ROOTS` against `rind`'s existing non-VG `s2n-bignum`/`aws-lc`/`BoringSSL`/`mlkem-native` implementation across its dispatched sizes using `swole`.
  - Drop VG routines whose non-VG alternative ties within noise or loses by <3% across dispatched sizes (per `AGENTS.md`'s amended speed-vs-simplicity rule), removing their `.byte` files under `rind/src/low/{x86_64,aarch64}/vg/`, dispatch branches, and proof axioms; keep clear material winners (>3%, e.g., AVX-512 IFMA curves/RSA, standout ML-KEM-768 / ChaCha20-Poly1305 / AES-GCM / P-256 / P-384 wins).
- **Sever the raw mirror and prune `proofs/verified-garbage/`:**
  - Retire `admin/import-vg-models --check` enforcement against VG's full `Artifacts.*` closure (preserving upstream copyright/SPDX attribution in `admin/upstream-licenses.toml` and `LICENSE`).
  - Update `admin/import-vg-models` to replace barrel `VerifiedGarbage.Artifacts.*` imports in `proofs/Rind/VgAudit/` and [the checked bridges](/proofs/README.md#verified-garbages-models) with direct imports of only the kept routines' own `Verified`/`VerifiedScrubbed` theorems.
  - Inline or extract the tiny shared helpers that currently drag in unrelated algorithm families (`Proof.Blowfish.AArch64.Lanes`, `Proof.Rc4.AArch64.Rows`, `Proof.Sm4Gcm.*`, `Impl.Ecdsa.Rfc6979.AArch64.Fn`'s Brainpool/P-224 tables, `Proof.Ffdh.*`, `Proof.Camellia.*`, `Proof.Rc2.*`), then delete every unreachable file from `proofs/verified-garbage/VerifiedGarbage/`.
  - Update `proofs/README.md`, `docs/audit/overview.md`, `ALGORITHMS.md`, and `benchmarks/verified.toml` to describe the retained subset and its checked bridges. Preserve the binding between checked programs and printed assembly, ISA cosimulation, and the ledger checks against handwritten VG axioms outside the FFI seam and any axioms in `Vg*Ct.lean`.
- **Validation:** report before/after module count, `.lean` LOC, `.lake/build` bytes, crates.io tarball size, and warm/cold `admin/prove lean` wall time; verify `admin/ledger`, `admin/vg-bytes`, `admin/prove vg`, and `admin/prove lean` pass with zero `sorry` and zero unbridged VG axioms on kept routines.

## Related

- [Cache per-module kernel-replay verdicts via main-only actions/cache](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) - provides the single unified per-module replay cache covering unchanged VG modules
