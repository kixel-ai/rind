# [S] Replace TESTING.md mirror and admin/testing with a focused VG trace check

## Goal

Extract the unaudited verified-garbage constant-time trace enforcement (`TRACED`, `CTGRIND`, `GROUNDED`, and `ctgrind.yml` `x86_64-sde` coverage check) out of `admin/testing` into a focused ~80-line `admin/check-vg-traces` script, delete `TESTING.md` (1,871 LoC) and `admin/testing` (547 LoC), preserve `admin/ct-binsec --check` in the replacement task, and update all links in docs, `site/`, `proofs/`, `quest.toml`, and `sh/dispatch.sh` so `just ci` and `site` link checks pass cleanly.

Non-goals: dropping `admin/ct-binsec --check` or `admin/test-scope`; weakening VG constant-time trace or BINSEC contract enforcement.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` test/CI audit): ✅ extract `admin/check-vg-traces` (~80 LoC) and delete `TESTING.md` + `admin/testing` mirror (~-2,340 LoC) (rejected: keeping `TESTING.md` as un-gated human docs; keeping the `admin/testing` gate as-is). The 120 KB Markdown table blocks every test rename/deletion without catching crypto bugs, whereas the VG trace and BINSEC contract checks guard genuine CT invariants.

Implementation scope:

1. Create `admin/check-vg-traces` extracting `TRACED`, `CTGRIND`, `GROUNDED`, and the checks from `admin/testing` verifying that every unaudited `admin/import-vg` secret-taking routine has an existing `ct_sde`/`ct_qemu`/`ctgrind` test, every `GROUNDED` retirement is backed by `benchmarks/lean-proofs.json`, and every `ct_sde_*` test runs in `.github/workflows/ctgrind.yml`'s `x86_64-sde` job. Keep unit tests covering this script (or fold into `admin/check-vg-traces --self-test`).
2. Wire `admin/check-vg-traces` alongside **`admin/ct-binsec --check`** (currently run in `sh/dispatch.sh:674-677` under `check:testing`) in `quest.toml` and `sh/dispatch.sh` in place of `admin/testing`, including `admin/import-vg`, `admin/check-vg-traces`, `admin/ct-binsec`, `benchmarks/lean-proofs.json`, `.github/workflows/ctgrind.yml`, and `rind/src/` CT/BINSEC files in the task's `paths`.
3. Delete `TESTING.md` and `admin/testing`.
4. Update all repo references to `TESTING.md` (~39 hits across `README.md`, `CONTRIBUTING.md`, `REVIEW.md`, `docs/audit/{overview,scope}.md`, `docs/{stability,platforms}.md`, `proofs/{README,docs/vg}.md`, `site/inputs.txt`, `site/src/lib/{rigor,side-channels}.ts`, `fuzz/Cargo.toml`, `fuzz/fuzzer/aes_oracle.rs`, `admin/ctgrind`, `sh/fuzz-replay.sh`) to point to `CONTRIBUTING.md`, `docs/audit/overview.md`, `ALGORITHMS.md`, or `.github/workflows/` as appropriate, moving any essential short tool/workflow overview into `CONTRIBUTING.md` if needed so zero broken links remain in `site/` or Markdown docs.
5. Verify `just ci` and `site` build/link checks pass.

## Related

- [Unify tools and thirdparty layout](/quest/m4/repo-layout/unify-tools-and-thirdparty.md) - no longer needs to move `TESTING.md` or `admin/testing`
