# [S] Argon2id's known-answer test runs in seconds under ctgrind

## Goal

`mid::argon2::tests::reference_kat` stops being the slowest Argon2 test: it took 20 s in a debug `cargo nextest` run and 1,162 s (19 min) under `admin/ctgrind unit argon2` on x86_64 (measured in [kixel-ai/rind#1859](https://github.com/kixel-ai/rind/pull/1859)), and nextest flags it `SLOW`. The reference implementation's vectors stay checked, and every traversal path they reach (data-independent and data-dependent references, multiple passes, two lanes) stays covered on each run that checks Argon2.

## Plan

Most of the time is the two vectors at 2^16 and 2^18 KiB. Keep a small-memory vector for each path in the default and ctgrind runs (the 2^8 KiB vectors with one and two lanes already reach both halves of pass 0 and later passes), and move the large-memory vectors to the release-profile run or replay them from recorded answers as `rind/src/test/replay.rs` does, so ctgrind and debug runs no longer pay for 256 MiB of BlaMka under Valgrind.
