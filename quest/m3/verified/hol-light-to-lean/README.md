# rind's x86_64 and aarch64 HOL Light proofs are ported to Lean

## Goal

Every x86_64 and aarch64 proof in `proofs/hol-light/{x86_64,aarch64}/` is a Lean theorem on pyca/verified-garbage's instruction models (already vendored for both architectures), functional correctness and leakage contracts alike, about the bytes rind's build emits. Each axiom in `proofs/Rind/{X86_64,Aarch64}/` that restated one restates the Lean theorem instead, still one per wrapper under the composition rule, as [kixel-ai/rind#912](https://github.com/kixel-ai/rind/pull/912) did for `compress_hw`. `hol-light-x86_64` and `hol-light-aarch64` CI jobs go. Upstream s2n-bignum theorems rind imports stay axioms, checked by `admin/prove bytes`. Porting armv7's HOL Light proofs and retiring `admin/prove hol-light` / DMTCP entirely is split into [hol-light-to-lean-armv7](/quest/m3/verified/hol-light-to-lean-armv7.md).

## Plan

Decided with the maintainer on 2026-11-18 (/quest-plan): ✅ port the existing HOL Light proofs to Lean in m5, once the trial shows the cost (rejected: keep them in HOL Light forever; port them before measuring). Why: the goal is one Lean trust base for rind's own proofs, and porting removes the slowest jobs in `prove`, about 95 minutes of HOL Light per pull request run on 2026-11-17.

- Split 2026-12-10 (maintainer, `/quest-plan` backlog audit): ✅ split x86_64 + aarch64 (~54,302 lines on already-vendored VG models: 39,435 x86_64 + 14,867 aarch64) from armv7 (~36,400 lines in [hol-light-to-lean-armv7](/quest/m3/verified/hol-light-to-lean-armv7.md), needing VG's ARMv7 model vendored) (rejected: keeping all 90,856 lines in one file).
- Size, from the trial ([kixel-ai/rind#912](https://github.com/kixel-ai/rind/pull/912)): its 621-line HOL Light proof of aarch64 SHA-256 took about 940 lines of Lean, a 230-line extension of VG's aarch64 model, and about an hour of one agent session, a third of the HOL Light proof's agent time, and checks in 6 s against HOL Light's 12 s.
- Keep the program in `proofs/verified-garbage/RindIsa` and register it in `Proven.lean` for both the emitted-byte check and cosimulation. Reuse the execution and memory lemmas in `proofs/Rind/Asm.lean`. Generate the Rust contract from the Lean theorem with [the assembly generator](/admin/assembly-wrapper-bindings), preserving any existing wrapper hypotheses and removing the corresponding HOL Light binding, snapshot and object entries together.
- AArch64 axiom generation covers rind's `bn_mul_mont` and ML-DSA accumulations only while their HOL Light proofs remain. Each Lean port replaces the corresponding binding and retires its HOL generation entry, if present.
- What the fork of s2n-bignum still carries for rind's x86_64 and aarch64 proofs, such as the x86 model additions, leaves with the last x86_64/aarch64 proof that needs it (`common/chacha20poly1305.ml` stays until [hol-light-to-lean-armv7](/quest/m3/verified/hol-light-to-lean-armv7.md) ports `proofs/hol-light/armv7/chacha_armv4.ml`). Its upstream code and theorems rind imports stay.
- Each ported proof keeps every check its HOL Light route had, as [kixel-ai/rind#912](https://github.com/kixel-ai/rind/pull/912) does: the build's instruction bytes, relocations, and statics (such as x86_64 SHA-256's `K` table) are checked against the theorem, which keeps the HOL Light theorem's frame (return address, the registers and memory it may change), and `admin/prove vg` cosimulates every instruction the routine runs before its old model check retires.
- Keep CI's checks as `hol-light-x86_64` and `hol-light-aarch64` go: `admin/prove bytes` is already its own standalone job in `.github/workflows/prove.yml`, and [the axiom generator](/admin/hol-axioms)'s regeneration of upstream s2n-bignum and mlkem-native statements loads their proof files with proofs stubbed and does not need rind's HOL Light proofs.
- Retire each routine's dedicated constant-time harness as its leakage contract lands, as [kixel-ai/rind#912](https://github.com/kixel-ai/rind/pull/912) decided, once a check that stays traces its Rust wrapper on that path, as each `ct_binsec_*_vg` region in `admin/ct-binsec`'s `CONTRACTS` does for VG's routines.

## Related

- [rind's armv7 HOL Light proofs are ported to Lean](/quest/m3/verified/hol-light-to-lean-armv7.md) - ports `proofs/hol-light/armv7/` and retires `admin/prove hol-light`, `admin/prove cosim`, and DMTCP
