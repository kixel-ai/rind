# [XS] Date MD5's check marks from the proven Rust

## Goal

`benchmarks/verified.toml`'s `md5/*` entry gives no ✓ to a result timed before [#1846](https://github.com/kixel-ai/rind/pull/1846) landed. That PR rewrote `low/generic/md5.rs` and `mid/md5.rs` into the shape its Lean proof covers, so results measured on the earlier Rust show a ✓ for code the proof does not describe.

## Plan

- Add `since = "<#1846's commit on main>"` to the `md5/*` entry, as the x86_64 X-Wing entries do ([#1806](https://github.com/kixel-ai/rind/pull/1806)).
- Rerun `admin/bench-report render` and check that only MD5 rows measured before that commit lose the mark.

## Related

- [X25519's AVX-IFMA date](/quest/m1/x25519-avxifma-since.md) - the same fix for another entry
