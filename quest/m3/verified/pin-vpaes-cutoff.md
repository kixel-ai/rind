# [XS] Pin the Linux AArch64 AES-GCM proof to the x12 change

## Goal

The AES-GCM verification mark for AArch64 without crypto stays tied to the first main commit with the verified CTR block count in x12, even if the mode proof moves or splits.

## Plan

Decided 2026-12-14 (afk, /quest-afk): use the squash commit of [the AArch64 fallback proofs](https://github.com/kixel-ai/rind/pull/1810) once it exists. The temporary lookup by the addition of `VpaesModes.lean` can move forward on a rename.

- Verify the main commit and its parent against the imported CTR assembly. Replace the `since` table in `benchmarks/verified.toml` with that full commit SHA. Remove the file lookup in `admin/bench-report`, its error test and its schema documentation once no entry uses it.
- Check each missing crypto feature in `admin/bench-report-test`. AES-GCM must have no mark on the parent and a full mark on the squash commit. Run `admin/bench-report render` and check that the report is unchanged.
