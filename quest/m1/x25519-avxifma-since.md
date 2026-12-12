# [XS] Date X25519's AVX-IFMA check marks from the proven ladder

## Goal

`benchmarks/verified.toml`'s x86_64 `x25519-ecdh` entry gives no ✓ to a result timed on a CPU with AVX-IFMA but not AVX-512 IFMA before [#1597](https://github.com/kixel-ai/rind/pull/1597) (8cea8464), whose re-encoded ladder bytes the linked proof covers. Today `desktop`'s run, whose `main` predates #1597, shows a ✓ on X25519 for code the proof no longer describes.

## Plan

- Split the entry by `cpu`: `["!avxifma"]` and `["avx512ifma"]` keep no `since`; `["avxifma", "!avx512ifma"]` takes `since = "8cea8464e9bb207ef0f79a9666a30027d1229e3b"`, as the x86_64 X-Wing encapsulation and decapsulation entry does ([#1806](https://github.com/kixel-ai/rind/pull/1806)).
- Rerun `admin/bench-report render` and check that only `desktop`'s X25519 rows lose the mark.

## Related

- [Composite marks](/quest/m1/verified-composite-marks.md) - would carry this date into X-Wing and HPKE automatically
