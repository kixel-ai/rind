# [S] Share Lake builds with on-demand lake cache get/put

## Goal

Once Lean ships atomic on-demand fetches and no-overwrite uploads and Aeneas and Mathlib support that release, pin it and have `admin/prove` share builds through Lake's `kixel` service at `artifacts.kixel.quest`. Fetch mappings before building and publish outputs after a successful build. Skip unconfigured hosts, Windows, and hosted CI jobs other than read-only pulls for off-`main` `prove.yml` `lean` dispatches (migrate those read-only pulls from `admin/lake-cache-sync` to native `lake cache get` before retiring the sync client). Retire `admin/lake-cache-sync`, `admin/lake-cache-sync-test` and `packages.<system>.lake-cache-sync` once Lake can replace the sync client.

Keep the Worker in `admin/artifact-cache/` serving both Lake and `rind/translations/*`. Cache failures must never fail proofs. Removing the systemd timer and boot hooks stays in `kixel-ai/dotfiles`.

## Plan

Amended 2026-12-28 (maintainer, `/quest-plan` parallel-unblocking audit): ✅ tighten `## Waiting` to require a stable `v4.38.0` release supported by `AeneasVerif/kraken` (alongside Aeneas and Mathlib, with `PINNED_UPSTREAM["Kraken"]` alignment) rather than bumping onto `v4.38.0-rc2` while Kraken is still on `v4.37.0` (rejected: attempting to bump `proofs/` to `v4.38.0-rc2` now).

Amended 2026-12-29 (maintainer, `/quest-plan` 24h PR audit): ✅ decouple `v4.38.0` native caching from `vjeux/slean` so an unreviewed third-party binary fork never blocks stock Lean native caching (rejected: keeping `lake-on-demand-cache.md` gated on `vjeux/slean` `v4.38.0` support).

- Bump `proofs/lean-toolchain` (and compatible Aeneas/Mathlib/Kraken pins in `proofs/lakefile.toml`, `proofs/lake-manifest.json`, and `flake.nix`, coordinating any `PINNED_UPSTREAM["Kraken"]` maintainer approval) to a stable Lean 4 release carrying both [lean4#16461](https://github.com/leanprover/lean4/pull/16461) and [lean4#16951](https://github.com/leanprover/lean4/pull/16951). If [slean-hybrid-builds](/quest/m0/proof-speed/slean-hybrid-builds.md) has already landed on `main`, either repin `slean` to the matching `v4.38.0` release or disable hybrid `slean` builds in the same PR so stock `v4.38.0` kernel replay never tries to read `v4.36.0` `.olean` files.
- In `admin/prove`, check for the `kixel` service in `~/.lake/config.toml` or `LAKE_CONFIG`. See the [cache protocol](/admin/artifact-cache/README.md) for the S3 endpoints, authentication and upload limits.
- Before `lake build`, run `lake cache get --mappings-only --service=kixel --scope=<toolchain-dir>/<package> --package=<package>` for each shared package (with `<toolchain-dir>` as elan names it, e.g. `leanprover--lean4---v4.38.0`). Let a cold or missing revision map fall through to the build. Check whether `--force-download` is needed to refresh mappings published by other hosts. Serialize mapping import with a lock unless the pinned Lake writes revision maps atomically.
- After a successful `lake build -o <mappings>`, run `lake cache put <mappings> --service=kixel --scope=<toolchain-dir>/<package>` only when a writer explicitly supplies `LAKE_CACHE_KEY=<writer-token>:unused`. The Worker treats the SigV4 credential's access key ID as the writer token. Confirm Lake never logs the credential on transfer errors. Preserve the build's exit status.
- Validate a cold second build, concurrent worktrees, stale mapping refresh, and a repeat upload. Measure bytes sent on the repeat because the Worker verifies duplicate bytes even for `If-None-Match: *`. Check how Lake handles artifacts that currently require presigned uploads.
- Coordinate removal of the host timer and boot hooks before dropping the packaged client. Remove the sync tests and package smoke check from the `artifact-cache` task while keeping the Worker suite.

## Waiting

- leanprover/lean4: stable `v4.38.0` (carrying [lean4#16461](https://github.com/leanprover/lean4/pull/16461) and [lean4#16951](https://github.com/leanprover/lean4/pull/16951)) is released and supported by Aeneas, Mathlib, and `AeneasVerif/kraken` (with `PINNED_UPSTREAM["Kraken"]` aligned); check `gh release view v4.38.0 -R leanprover/lean4 --json isPrerelease` (`false`), `gh api repos/AeneasVerif/kraken/contents/lean-toolchain --jq '.content' | base64 -d` (`v4.38.*`, was `v4.37.0` on 2026-12-28), and `gh api repos/leanprover/lean4/compare/v4.38.0...6cb9bf8b09 --jq .status` (`behind` or `identical`).

## Related

- [proof-speed](/quest/m0/proof-speed/README.md) - complementary proof-build speedup work
- [Bound hosted prove.yml workflow_dispatch Lean runs](/quest/m0/proof-speed/bound-prove-workflow-dispatch.md) - relies on read-only `artifacts.kixel.quest` Lake pulls on hosted off-`main` `lean` dispatches
