# [XS] Date Argon2id's strict ✓ from its proven implementation

## Goal

Both Argon2id report rows earn the strict ✓ for rind on every x86_64 and aarch64 CPU that ran the proven code. Older measurements and other targets stay unmarked.

## Plan

- [The Argon2id proof](https://github.com/kixel-ai/rind/pull/1900) covers RFC 9106 and streaming BLAKE2b through Aeneas, including the public API, traversal, dispatch and every compression kernel on both targets. It changes the Rust it proves. Its squash commit exists only after landing, as for [the AES-192-GCM proof](https://github.com/kixel-ai/rind/pull/1811).
- Read the merged PR's `merge_commit_sha` and verify that commit is on `main`. Use that full SHA for `since` in both new `benchmarks/verified.toml` entries. The branch head and the earlier change to the lane traversal would give the wrong date.
- Set `library = "rind"`, `operations = ["argon2id-16MiB-t1-p1", "argon2id-64MiB-t3-p4"]` and one `arch` per entry. Use the default full status with no CPU restrictions. Link `proofs/Rind/X86_64/Argon2.lean` for scalar, SSSE3, AVX2 and AVX-512F and `proofs/Rind/Aarch64/Argon2.lean` for NEON with or without SHA3. Include the quoted memory and output models in the proof descriptions.
- Check both rows with `admin/bench-report-test` on the squash commit and its parent. Only measurements whose recorded `main` descends from the squash commit earn ✓. Check `admin/bench-report render` with the existing data without retiming it.
