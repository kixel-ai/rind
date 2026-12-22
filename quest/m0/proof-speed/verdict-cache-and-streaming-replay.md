# [XS] Measure a warm Lean replay after a one-line edit

## Goal

Fill the unmeasured warm row of [the Lean replay cache table](/TESTING.md#lean-replay-cache): `admin/prove lean` wall time, peak RSS and modules replayed after a one-line edit in one algorithm family.

## Plan

[kixel-ai/rind#2489](https://github.com/kixel-ai/rind/pull/2489) measured the cold run, a fully cached replay and the allowlist check, and found lazy `.olean` mapping unnecessary. Only the warm row remains.

- Run `admin/prove lean` once with a verdict directory to fill it, add a trivial theorem to `proofs/Rind/Aarch64/ChaCha20Poly1305Layout.lean`, and run it again with the same directory, host and 4 workers. The pull request gives the commands.
- Count the modules replayed as the lines of `.tmp/prove/kernel-replay/modules` less those of `hits`, plus any promoted hits the log reports. Record the host load beside the time.

## Closes

- [#2031](https://github.com/kixel-ai/rind/issues/2031)

## Related

- [Measure the kernel replay's memory with 1 to 4 workers](/quest/m0/proof-speed/kernel-replay-memory-admission.md) - memory by worker count
- [Cut the kernel memory of the heaviest Lean proof modules](/quest/m0/proof-speed/heavy-kernel-checks.md) - lowers the single-module kernel memory floor
