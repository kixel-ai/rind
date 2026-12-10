# [L] admin/prove lean runs on native Windows

## Goal

`admin/prove lean <Module>...` builds a scoped set of Lean proofs on native Windows (Git Bash, no WSL), so a Windows host can take Lean proof quests, and the quests that carry a `## Hosts` line for it, such as [mldsa-loops](/quest/m1/tls-pq-proofs/mldsa-loops.md) and [reuse-cache-model](/quest/m1/tls-pq-proofs/reuse-cache-model.md), drop it. Today it cannot: the Charon and Aeneas releases `flake.nix` pins ship only for Linux and macOS, so the ignored `proofs/Rind/*/{Types,Funs}.lean` translations cannot be generated, and the host has no Lean toolchain.

Non-goals: the HOL Light proofs, `vg`, the cosimulation, and the intrinsic vectors, which stay Linux-only.

## Plan

Found in [kixel-ai/rind#1721](https://github.com/kixel-ai/rind/pull/1721), whose claim of [mldsa-loops](/quest/m1/tls-pq-proofs/mldsa-loops.md) was released because the Windows host it was routed to had no way to build the Lean proofs.

Whatever the route, `just check`'s `ledger` module, which a Lean change selects, must also pass there: `admin/ledger check` reads with the locale's encoding and fails on Windows's cp1252 (`.lean` files hold UTF-8 such as `⁻`). Exporting `PYTHONUTF8=1` once in `sh/dispatch.sh` fixes it for every Python check, in place of the per-call `encoding=` edits [kixel-ai/rind#1707](https://github.com/kixel-ai/rind/pull/1707) made.

## Waiting

- Maintainer: how should a Windows host get the Aeneas translations `admin/prove lean` builds on?
  - Build Charon and Aeneas for Windows (Recommended) - one toolchain on every host, matching the rule that checks run on Windows; costs porting Aeneas's OCaml build and Charon's nightly driver, possibly upstream fixes
  - Fetch translations a Linux `prove` run publishes - smaller, but a proof edit that needs a Rust change still needs Linux, and Windows then trusts a CI artifact
  - Keep Lean proof quests off Windows - no port; every quest that builds Lean proofs (about 70 mention them) gets `## Hosts` linux and macos, and Windows hosts never take them
