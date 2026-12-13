# [S] Skip unused kernel builds on macOS and before cache publication

## Goal

On macOS and on Linux with fork revisions the cache has yet to publish, entering the `prove` shell for `spec-server`, `spec-tests`, `admin/prove --fast lean` or a scoped Lean run avoids building `nanoda` and `con-ron`. Strict `admin/prove lean` still requires both pinned kernels and can substitute both from the Linux cache once published.

## Plan

- Expose both forks as flake packages. Keep both in the Linux cache publication set when removing them and their environment variables from the `prove` shell closure.
- Resolve the packages in `admin/prove`'s `external_kernels` with `nix build --no-link --print-out-paths`, honoring `RIND_NANODA_BIN` and `RIND_CON_RON_BIN` overrides. Include both derivations in the strict result key so a pin change invalidates it.
- Compare shell setup for `spec-tests` before and after on macOS and with an unpublished pin on Linux. Verify strict Lean uses both kernels and substitutes published builds on both Linux architectures.

## Related

- [Linux cache quest](https://github.com/kixel-ai/rind/blob/140744b69319031ceafe3b18d1491272238e602b/quest/m0/nix-cache.md) - [implemented by kixel-ai/rind#1940](https://github.com/kixel-ai/rind/pull/1940), covers the published Linux revisions of the forks through the current `prove` closure
- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - the self-hosted strict Lean job requires both kernels
