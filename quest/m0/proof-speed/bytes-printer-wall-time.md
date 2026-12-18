# [S] Confirm the bytes timeout on public-async after the printer speedup

## Goal

Measure an uncached nightly and a cache-miss push on `main` with the faster HOL Light statement printers. Record both `public-async` job times in [TESTING.md](/TESTING.md#public-async-canary) and keep the `bytes` timeout at about twice the slower of the hosted and self-hosted measurements, excluding queue time.

## Plan

The [hosted dispatch](https://github.com/kixel-ai/rind/actions/runs/50311225057) passed in 50m25s, so the limit is 105 minutes. The [34m38s nightly](https://github.com/kixel-ai/rind/actions/runs/50165036128) predates the speedup. Check the push log for printers that actually ran after cache restore.

## Waiting

- GitHub Actions: A nightly and a push that reprints statements must finish on `main` after [the printer change](https://github.com/kixel-ai/rind/pull/2219) lands.
