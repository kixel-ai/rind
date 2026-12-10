# [M] Split asserting slice wrappers into unchecked routines for axiom generation

## Goal

Every `admin/parse-asm` routine whose Rust wrapper `assert!`s slice lengths is split across architectures into a translated checking wrapper around an opaque `#[inline(never)]` `<name>_unchecked` routine holding only the `asm!` block, with `admin/prove-bytes`, `admin/prove`, and `admin/hol-axioms` updated so Aeneas translates the length assertions and `admin/hol-axioms` emits cross-slice length hypotheses that the checking wrapper discharges.

## Plan

- Decided 2026-12-07 (maintainer, [kixel-ai/rind#1663#issuecomment-7493841383](https://github.com/kixel-ai/rind/pull/1663#issuecomment-7493841383) item 1): ✅ split asserting slice wrappers into `<name>_unchecked` routines in their own cross-arch PR (rejected: inside the x86_64 PR, don't split).
- In `admin/parse-asm/driver.py`, when a routine has slice length assertions, keep the `pub(crate)` wrapper's signature and panic behavior intact with its `assert!`s (and `#[expect(clippy::arithmetic_side_effects, ...)]` where needed), dropping `#[inline(never)]` on the checking wrapper itself so callers (such as `mont.rs`) do not pay two non-inlined calls, and delegating to a private `#[inline(never)]` `<name>_unchecked` routine that holds only the `unsafe { core::arch::asm!(...) }` block. Regenerate the generated Rust assembly files for both `x86_64` and `aarch64`, and run a paired `swole bench` check on RSA to confirm no regression.
- In `admin/prove-bytes`, keep requiring provenance and byte verification for the `<name>_unchecked` body, limiting the unsourced-wrapper exception strictly to the generated checking wrapper.
- In `admin/prove`, `--include` each generated checking wrapper so Charon and Aeneas translate its length checks while leaving `<name>_unchecked` opaque.
- In `admin/hol-axioms`, support reading one slice's memory length as a hypothesis on another slice's length (cross-slice length relationships) so the translated checking wrapper discharges the generated axiom's length preconditions.
- Verify on representative `x86_64` and `aarch64` positive cases plus a too-short slice control that Aeneas translates the assertions, the public wrapper preserves panic behavior on too-short slices, and the generated axiom carries the exact cross-slice length hypotheses. This unblocks the remaining asserting slice axioms in [x86_64's quest](/quest/m4/verified/axiom-generation/x86_64.md) (17 bignum routines plus ML-KEM's `rej_uniform_vartime`) and [aarch64's quest](/quest/m4/verified/axiom-generation/aarch64.md).

## Related

- [x86_64's HOL Light axioms are generated](/quest/m4/verified/axiom-generation/x86_64.md) - consumes the split wrappers for its 18 blocked slice axioms
- [aarch64's HOL Light axioms are generated](/quest/m4/verified/axiom-generation/aarch64.md) - consumes the split wrappers for aarch64's asserting slice axioms

## Closes

- [#1689](https://github.com/kixel-ai/rind/issues/1689)
