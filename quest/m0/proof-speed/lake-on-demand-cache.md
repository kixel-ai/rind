# [S] Share Lake builds with on-demand lake cache get/put

## Goal

Once Lean ships atomic on-demand fetches and no-overwrite uploads and Aeneas and Mathlib support that release, pin it and have `admin/prove` share builds through Lake's `kixel` service at `artifacts.kixel.quest`. Fetch mappings before building and publish outputs after a successful build. Skip unconfigured hosts, hosted CI and Windows. Retire `admin/lake-cache-sync`, `admin/lake-cache-sync-test` and `packages.<system>.lake-cache-sync` once Lake can replace the sync client.

Keep the Worker in `admin/artifact-cache/` serving both Lake and `rind/translations/*`. Cache failures must never fail proofs. Removing the systemd timer and boot hooks stays in `kixel-ai/dotfiles`.

## Plan

- Bump `proofs/lean-toolchain` (and compatible Aeneas/Mathlib pins in `proofs/lakefile.toml`, `proofs/lake-manifest.json`, and `flake.nix`) to a Lean 4 release carrying both [lean4#16461](https://github.com/leanprover/lean4/pull/16461) and [lean4#16951](https://github.com/leanprover/lean4/pull/16951).
- In `admin/prove`, check for the `kixel` service in `~/.lake/config.toml` or `LAKE_CONFIG`. See the [cache protocol](/admin/artifact-cache/README.md) for the S3 endpoints, authentication and upload limits.
- Before `lake build`, run `lake cache get --mappings-only --service=kixel --scope=<toolchain-dir>/<package> --package=<package>` for each shared package (with `<toolchain-dir>` as elan names it, e.g. `leanprover--lean4---v4.38.0`). Let a cold or missing revision map fall through to the build. Check whether `--force-download` is needed to refresh mappings published by other hosts. Serialize mapping import with a lock unless the pinned Lake writes revision maps atomically.
- After a successful `lake build -o <mappings>`, run `lake cache put <mappings> --service=kixel --scope=<toolchain-dir>/<package>` only when a writer explicitly supplies `LAKE_CACHE_KEY=<writer-token>:unused`. The Worker treats the SigV4 credential's access key ID as the writer token. Confirm Lake never logs the credential on transfer errors. Preserve the build's exit status.
- Validate a cold second build, concurrent worktrees, stale mapping refresh, and a repeat upload. Measure bytes sent on the repeat because the Worker verifies duplicate bytes even for `If-None-Match: *`. Check how Lake handles artifacts that currently require presigned uploads.
- Coordinate removal of the host timer and boot hooks before dropping the packaged client. Remove the sync tests and package smoke check from the `artifact-cache` task while keeping the Worker suite.

## Waiting

- leanprover/lean4: a release carrying [lean4#16461](https://github.com/leanprover/lean4/pull/16461) (in `v4.37.0-rc1`) and [lean4#16951](https://github.com/leanprover/lean4/pull/16951) (expected first in `v4.38.0-rc1`) that Aeneas and Mathlib support; check with `gh api repos/leanprover/lean4/compare/<tag>...6cb9bf8b09 --jq .status` reading `behind` or `identical`.

## Related

- [proof-speed](/quest/m0/proof-speed/README.md) - complementary proof-build speedup work
