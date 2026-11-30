# [S] A fresh kernel re-checks every Lean proof

## Goal

After the build, `admin/prove lean` replays every declaration in the libraries `proofs/` builds from this repository through a fresh Lean kernel, and fails when one does not check. Those libraries are `Rind`, the vendored `verified-garbage` models, and the vendored curve25519-dalek specs (`ForHumans`, `Proofs`). The `#print axioms` pins in each `Rind/<Arch>/Axioms.lean` and `admin/ledger`'s axiom table then rest on that re-check, not on the environment that elaboration built. Out of scope: Mathlib, Aeneas, and the other dependencies fetched from upstream, whose own CI checks them.

## Plan

Why (maintainer, 2026-11-29, from the formal-methods failure modes in ["Lies, damned lies, and proofs"](https://lesswrong.com/posts/rhAPh3YzhPoBNpgHg/lies-damned-lies-and-proofs-formal-methods-are-not-slopless)): ✅ keep (rejected: accept the gap). Elaborators and tactics run arbitrary `MetaM` code, and `proofs/` defines its own, such as `no_recover` in `Rind/Aarch64/Asm.lean`, `acct_name` in `Rind/X86_64/Acct.lean`, and `clear_words` in `Rind/X86_64/Sqrx8xPass.lean`. Code like that can add a declaration that skips the kernel, and `#print axioms` reads that same environment, so it would not notice. A replay from the `.olean` files is independent of every elaborator.

- Tool: use the toolchain's own replay checker if `lean-toolchain`'s release ships one. Otherwise add [lean4checker](https://github.com/leanprover/lean4checker) as a `[[require]]` in `proofs/lakefile.toml`, at the tag matching `lean-toolchain`, and run it with `lake exe`. A nix-built copy would be compiled against nixpkgs' Lean, not elan's, and could not read the `.olean` files. Lean's adversarial [comparator](https://github.com/leanprover/comparator) also replays, but its job is matching a solution against a challenge's statements, and rind has no frozen statement file for it to compare.
- Enumerate every module those libraries build and replay each, rather than naming a root module, since lean4checker without `--fresh` replays only the module it is given. Add a fixture module that adds a declaration without kernel checking, and show in the PR that the step fails on it.
- `bv_decide` appears in 15 `Rind` files, and replaying them makes the kernel evaluate `Lean.ofReduceBool`. Replay one of them first and record in the PR how the tool treats it. It must neither reject the proof nor skip it silently.
- Run it as part of `admin/prove lean`, which the nightly `prove` workflow runs, so it gates releases as the other proofs do and needs no new job. Measure its time and say in the PR how much it adds to the `lean` job.
- Add a row to `proofs/README.md`'s TCB table, or edit the kernel's row, so it names the replay as what checks that the elaborated environment is the one the kernel accepted.

## Related

- [Hypothesis witnesses](/quest/m4/verified/hypothesis-witnesses.md) - the other proof-trust check from the same review
