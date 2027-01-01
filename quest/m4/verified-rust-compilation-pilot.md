# [M] Pilot end-to-end verified Rust compilation on a self-contained rind module

## Goal

Evaluate and pilot compiling one self-contained `rind` pure-Rust module (such as `low::portable::sha256`, `low::generic::poly1305`, or `mid::hkdf`) end-to-end with an audited Lean-verified compiler backend (such as Rattle or an audited Lean-verified Rust-to-machine-code backend) once upstream readiness holds (`VISION.md` Bold Bet #3), demonstrating a single Lean-checked chain from Rust semantics to emitted x86_64 or aarch64 machine code without widening `proofs/allowed-axioms.jsonl` or regressing `swole` performance past `AGENTS.md`'s 20% bar.

Non-goals: forking or maintaining a Rind-owned compiler backend (`AGENTS.md` bans forking trusted verifiers/compilers), adopting an unaudited or LLM-generated compiler backend, or blocking `1.0` or hot-tier verification on upstream compiler research.

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ track `VISION.md` Bold Bet #3's verified-compilation path as a concrete, upstream-gated `[M]` pilot in `m4` (paired with [expand-binary-level-verification](/quest/m4/expand-binary-level-verification.md) for near-term binary-level proofs).

1. Once `## Waiting` clears, pin the upstream verified compiler backend in `flake.nix` and `AUDITED_FOUNDATIONS` (`admin/lean_foundations.py`).
2. Compile a self-contained `rind` leaf module (`low::portable` or `mid` pure-Rust leaf) through the verified backend, link the verified object into `rind`, and compose its compiler-correctness theorem with Aeneas's Rust-level Lean proof to produce an end-to-end machine-code theorem with zero `rustc`/LLVM trust for that module.
3. Benchmark with `swole` against `rustc`/LLVM output and measure proof/replay wall time to decide which `rind` modules should adopt verified compilation next.

## Waiting

- Upstream: an audited, permissively licensed, Lean-verified Rust compiler backend (such as Rattle or an equivalent Lean-verified MIR/LLBC-to-machine-code compiler with named human reviewers) can compile `no_std` Rust using slices, fixed arrays, and monomorphic generics to `x86_64` or `aarch64` object code with a machine-checked Lean refinement theorem. Check upstream release notes / repositories periodically during [upstream-updates](/quest/m1/upstream-updates.md).

## Hosts

- linux - runs the verified compiler backend, Lean proof replay, and `swole` comparison

## Related

- [Expand binary-level machine-code verification beyond Linux ELF drop glue](/quest/m4/expand-binary-level-verification.md) - near-term Bold Bet #3 work that does not wait on upstream verified compilers
- [Take what rind's upstreams changed since their pins](/quest/m1/upstream-updates.md) - bi-weekly upstream sweep
