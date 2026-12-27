# [S] Retire con-leche and the forked nanoda external-kernel runner until foundations are signed

## Goal

Remove `.github/workflows/nanoda.yml`, `admin/external-kernels`, `admin/external-kernels-test`, `admin/kernel-bench/`, the `kixel-ai/nanoda` fork and `con-leche` pins from `flake.nix`, `quest.toml`, and `UPSTREAM.md`, and every workflow/script/site reference to weekly `nanoda` or `con-leche` runs while `HUMAN_REVIEWED_FOUNDATIONS` remains unsigned, keeping Lean's own fresh-kernel replay (`admin/kernel-replay.lean`) and `cake_lpr` `bv_decide` certificate checks intact.

Non-goals: weakening `admin/kernel-replay.lean`, axiom-allowlist auditing, `cake_lpr` LRAT rechecking, or ruling out re-adopting an upstream un-forked external kernel in `m4` after `✓` foundations are signed.

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` first-principles audit): ✅ retire `con-leche` and the `kixel-ai/nanoda` fork until `HUMAN_REVIEWED_FOUNDATIONS` is signed — independent external kernels are not foundations and currently cost fork maintenance, weekly 19 GiB runner budget, and Nix cache churn while zero foundations have been signed (rejected: keeping both external kernels running weekly before any `✓` foundation is signed).

Implementation steps:

1. **Delete external-kernel tooling, Nix pins, and workflow dependents:**
   - Delete `.github/workflows/nanoda.yml`, `admin/external-kernels`, `admin/external-kernels-test`, and `admin/kernel-bench/`.
   - Remove the `external-kernels` subcommand from `admin/prove`, `packages.nanoda` and `packages.con-leche` from `flake.nix` and `quest.toml`, and `proofs/ExternalKernelFixture.lean` if unused elsewhere.
   - Remove `nanoda` dependents across CI and release scripts:
     - `.github/workflows/nix-cache.yml` (drop `nanoda` build, closure publish, and fresh-store substitute steps so `main` cache pushes do not fail on `nix build .#nanoda`).
     - `.github/workflows/site-deploy.yml` (remove `nanoda` from `workflows:` trigger).
     - `.github/workflows/alert.yml` (remove `nanoda` from alerted workflows).
     - `sh/release-check.sh` and `admin/replay_status.py` (remove `nanoda` / external-kernel status handling).
2. **Update site, docs, and upstream tracking:**
   - Update `site/src/lib/rigor.ts` and `site/src/lib/replay.ts` (and any affected site tests) so `rind.kixel.me` no longer claims `nanoda` or `con-leche` rechecks run weekly.
   - Delete the `nanoda` fork entry and `con-leche export order and axioms` workaround entry from `UPSTREAM.md`.
   - Update `proofs/README.md`, `proofs/docs/trust-base.md`, `docs/audit/overview.md`, and `quest/m0/proof-speed/README.md` to remove weekly `nanoda`/`con-leche` claims.
3. **Verify:**
   - Run `just ci` (including `site` and `gh` workflow validation), `admin/ledger check`, and verify `admin/prove lean --changed` and `admin/kernel-replay.lean` pass unchanged.

## Related

- [Maintainer reviews and hash-pins the foundations of today's live ✓ entries](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - re-evaluating an un-forked external kernel can revisit once foundations are signed
