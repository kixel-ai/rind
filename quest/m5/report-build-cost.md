# [M] Restore build comparisons on shared benchmark hosts

## Goal

The README and benchmark report show which libraries need a C compiler and the size of their stripped binaries. [The December refresh](https://github.com/kixel-ai/rind/pull/1941) retired the only dedicated host, so every remaining host skips `admin/build-cost` and the README lists every library as unmeasured.

## Plan

- Use the existing `admin/build-cost` fixtures to record build tools and binary sizes with their commit, target and toolchain. Keep noisy build times and all-core throughput out of shared-host results.
- Exercise the renderer and site with and without these measurements. Link the funding evidence to the refreshed comparison.
