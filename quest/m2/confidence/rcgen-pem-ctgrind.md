# [XS] rind-rcgen's PEM decode passes ctgrind again

## Goal

`pem::tests::constant_time` in `rind-rcgen` passes under valgrind in `ctgrind.yml`'s adapters suite on every row, so a ctgrind dispatch for any adapter change is green again.

## Plan

[kixel-ai/rind#1175](https://github.com/kixel-ai/rind/pull/1175) rewrote `rind-rcgen/src/pem.rs`'s `decode` and `strip_whitespace` to avoid index panics, and the scheduled ctgrind run on `main` at d4393c216 (before it) passed. A dispatch of `build`, `portable`, and `armv7:adapters` on a branch cut from `main` at 4c2308310 (after it) fails this one test on each release row and the armv7 one, with "Conditional jump or move depends on uninitialised value(s)" under `decode` at `pem.rs:54`, `pem.get(at..)`, while every `rind-digest`, `rind-aead`, and `rind-signature` ctgrind test passes (run 46355163075).

Reproduce with `admin/ctgrind adapters` in the ctgrind shell, bisect the rewrite's three hunks, and restore the property the test checks: no branch or index depends on the key's bytes, only on public framing. Fix the code, not the test's marks.
