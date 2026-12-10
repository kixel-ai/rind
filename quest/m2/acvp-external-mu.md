# [S] The flake builds acvptool unpatched

## Goal

`admin/sync-acvp` drops `externalMu` from ML-DSA's external-interface groups, as NIST's prompt files do, `thirdparty/acvp`'s ML-DSA files are regenerated without it, and `flake.nix` builds aws-lc's `acvptool` with no `postPatch`, with `rind-acvp`'s offline test still passing. The `UPSTREAM.md` entry "acvptool sends ML-DSA's externalMu for the external interface" goes.

## Plan

The upstream triage of 2026-12-09 found this is not aws-lc's bug: NIST's prompt files leave `externalMu` off external groups, and only the `internalProjection.json` that `admin/sync-acvp` copies adds `externalMu: false`, which `acvptool` then forwards. Delete the field in `admin/sync-acvp`'s `jq` filter for groups whose `signatureInterface` is `external`, rerun it at the same ACVP-Server pin so only that field changes, and remove the patch, its `internalOnly` helper, and the comment citing the entry.
