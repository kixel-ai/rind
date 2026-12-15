# [S] Verify local mbx reuse and bounded disk use on the aarch64 merge queue build

## Goal

Verify that `Build aarch64 Linux` in `.github/workflows/queue-build.yml` reuses local `mbx` compilations across queue builds on `azure-arm`'s `public-linux-arm64` runner (`kx-arm64`) with bounded disk use after [kixel-ai/rind#2027](https://github.com/kixel-ai/rind/pull/2027) lands on `main`.

## Plan

[kixel-ai/rind#2027](https://github.com/kixel-ai/rind/pull/2027) enabled local `mbx` caching (`jdx/mr-boxington-action` v1.8.1, `backend: local`, queue guard, per-workspace version stamp, and Cargo shim check) on `Build aarch64 Linux`, verified `kx-arm64` guest provisioning (`mbx 2.1.0`, `/var/cache/mbx`, `/var/lib/ci-slot/kx-arm64/mbx-targets` on `/dev/md0` 3.5 TiB XFS, `MBX_GC_AUTO=false`, 15-minute `ci-cache-gc.sh` `mbx gc`, unpinned 5% / 175.0 GiB storage budget separate from 64 GiB scheduler memory), and checked x86_64 `Build` post-remote-rollout logs (runs `49440724635` and `49449791045`: `Remote cache: http://127.0.0.1:8339 (public) is compatible`, `rs` 275 hits / 95 misses and 20 hits / 53 misses, GC `174.9 GiB logical remain`).

Pre-rollout `Build aarch64 Linux` baseline on `kx-arm64`:

- Run `49440724635`: `rs` 46.2s (~76s job wall time).
- Run `49449791045`: `rs` 46.1s (37.36s `test-fast` compile, ~56s job wall time); `ci-cache-gc.sh`: `0 B logical remain`.

After [kixel-ai/rind#2027](https://github.com/kixel-ai/rind/pull/2027) lands on `main`:

1. Inspect at least two successive queue `Build aarch64 Linux` runs on `kx-arm64` that build Rust changes.
2. Confirm `Using mbx ... from PATH` (no fallback download) and no `Remote cache:` error.
3. Compare local hits/misses, wall time, disk writes, and store/target sizes across `ci-cache-gc.sh` `mbx gc` against the pre-rollout baseline, and verify disk usage stays bounded. Delete this quest once verified (or open a fix if reuse fails or disk use is unbounded).

## Waiting

- kixel-ai/rind: merge [kixel-ai/rind#2027](https://github.com/kixel-ai/rind/pull/2027) and let at least two successive queue runs build Rust changes on `public-linux-arm64` (`kx-arm64`), since both GitHub merge groups and Kixel Quest candidates call `.github/workflows/queue-build.yml` from `main`.

## Related

- [rind's release checks run in about 20 minutes on our runners](/quest/m1/release-checks-speed.md) - shared remote cache for release checks
- [Measure CI and the thinner merge gate after ci-speed's changes](/quest/m1/ci-speed.md) - measures PR wait times and merge-gate compute
