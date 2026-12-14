# [XS] Date armv7's AES-CBC ✓ from its proven loops

## Goal

The armv7 AES-CBC encryption and decryption rows earn the strict ✓ for rind on every tier that ran the proven code. Older measurements stay unmarked.

## Plan

- The armv7 AES modes proof (branch `quest/m3/verified-armv7/aes-modes-cells`) covers `aes_nohw.rs`'s CBC loops in the indexed form it rewrites them to, which a CPU without NEON runs, so their first covered revision is that PR's squash commit, which exists only after landing, as for [the Argon2id proof](https://github.com/kixel-ai/rind/pull/1900). It already dates AES-CTR, header protection, and CBC key setup from [the generated AES axioms](https://github.com/kixel-ai/rind/pull/1858).
- Read the merged PR's `merge_commit_sha` and verify that commit is on `main`. Add one armv7 `benchmarks/verified.toml` entry for `aes{128,192,256}-cbc-encrypt/*` and `aes{128,192,256}-cbc-decrypt/*` with that full SHA as `since`, and the CBC key entry's `proof` and `link`. The branch head would give the wrong date.
- In `admin/bench-report-test`, have `test_checked_in_armv7_aes_tier_marks_wait_for_their_since` expect the ✓ on the CBC rows too. Check `admin/bench-report render` with the existing data without retiming it: the marks wait for a weekly run whose `main` descends from the squash commit.
