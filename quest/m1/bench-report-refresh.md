# [S] Benchmark report refresh, to earn the strict ✓ marks and unblock the announcements

## Goal

`BENCHMARKS.md`, and with it the README's heatmap, is regenerated on every host in `admin/bench-report`'s `HOSTS` from a commit containing [kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740), and every new gap is triaged, so the post-quantum rows render the strict ✓ that [the CNSA 2.0 announcement](/quest/m1/cnsa2-announce.md) and [the correctness announcement](/quest/m2/correctness-announcement.md) wait on.

## Plan

Decided 2026-12-12 (maintainer, /quest-run): ✅ run this full refresh in m1, now, so the strict ✓ marks and both announcements land sooner (rejected: leaving it in m5). Another refresh still runs before `rind` 0.6.0 (the recurrence bullet below), so this one costs an extra refresh.

Decided with the maintainer on 2026-11-09: ✅ refresh the benchmark report once before each minor release (rejected: at the end of each milestone; leaving it stale). `CONTRIBUTING.md`'s Releases section holds the `rind` 0.6.0 minor-version release PR until the pre-0.6.0 refresh lands, not this one. Carried forward from the 0.5.0 refresh ([kixel-ai/rind#1480](https://github.com/kixel-ai/rind/pull/1480)).

- Run `admin/bench-report collect` for every host in `admin/bench-report`'s `HOSTS`, including both core types on `desktop`, then `admin/bench-report render --from DIR`. Review the diff for regressions and triage gaps above 10% into follow-up issues or recorded reasons in `benchmarks/gaps.toml`, which `render` requires.
- Before triaging a gap or regression on a shared host (`fedora`, `nixos`, `desktop`, `mini`), compare it with a second collection of the same commit: in the 0.5.0 refresh, `fedora`'s first run, with 16 other CPUs busy, showed VRF-P256 1.5 to 1.6× slower and three gaps that its quieter second run did not.
- Drop each `benchmarks/gaps.toml` entry that says the next refresh measures or rechecks it once this run's data shows it closed.
- Every host except `kixtop` must give a quiet, successful result: rerun any noisy, busy, failed, or unreachable host until it does, since `render --from` preserves stale data for missing hosts. If `kixtop` stays offline, note it in the PR and keep its last data.
- Settled rules (do not reopen): each host on its native path; libraries rind, aws-lc-rs, ring, RustCrypto with dalek, graviola, libcrux, OpenSSL, and pyca/verified-garbage; a ✓ only where a published proof covers the whole computation run on that host; speed bar of the fastest permissively licensed source usable from Rust at symmetric sizes 32 B, 128 B, 256 B, 512 B, 1200 B, 1350 B, and 16 KB (plus 64 B and 8 KB for hashes); 1.10x threshold for `gaps.toml` triage.
- Recheck `README.md`'s opening performance claims against the new results.
- Check that every ML-KEM and ML-DSA row in [TLS 1.3's post-quantum operations earn the strict ✓](/quest/m1/tls-pq-proofs/README.md)'s Goal renders ✓ on the hot tiers: its `since` entries ([kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740)'s squash commit) already gate ML-KEM-512 and ML-KEM-1024 encapsulation and aarch64 `!sha3` ML-KEM-768 and X-Wing encapsulation, so only a measurement of a commit containing them is missing.
- Recurrence: when this PR finishes, rewrite this file for the pre-0.6.0 refresh and `quest mv` it to `quest/m5/`, carrying forward this Plan, with a `## Required` entry for [Use 5-byte TLS 1.3 AAD in benchmarks and keep handshake allocation prose in sync](/quest/m5/bench/tls-aad-and-allocations.md) so the release measures the 5-byte AAD rows, restoring `quest/m5/README.md`'s mention of the refresh and removing this path from [TLS 1.3's post-quantum operations earn the strict ✓](/quest/m1/tls-pq-proofs/README.md)'s `## Required` (which the move would otherwise rewrite to wait on the 0.6.0 refresh), and recurring before every minor release while `rind` ships minor versions.
