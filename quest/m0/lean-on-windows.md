# [L] admin/prove lean runs on native Windows

## Goal

`admin/prove lean <Module>...` builds a scoped set of Lean proofs on native Windows (Git Bash, no WSL), so a Windows host can take Lean proof quests and drop their `## Hosts` line. Today it cannot: the Charon and Aeneas releases `flake.nix` pins ship only for Linux and macOS, so the ignored `proofs/Rind/*/{Types,Funs}.lean` translations cannot be generated, and the host has no Lean toolchain.

Non-goals: the HOL Light proofs, `vg`, the cosimulation, and the intrinsic vectors, which stay Linux-only.

## Plan

Found in [kixel-ai/rind#1721](https://github.com/kixel-ai/rind/pull/1721), whose claim of [mldsa-loops](/quest/m1/tls-pq-proofs/mldsa-loops.md) was released because the Windows host it was routed to had no way to build the Lean proofs.

## Waiting

- Maintainer: how should a Windows host get the Aeneas translations `admin/prove lean` builds on?
  - Build Charon and Aeneas for Windows (Recommended) - one toolchain on every host, matching the rule that checks run on Windows; costs porting Aeneas's OCaml build and Charon's nightly driver, possibly upstream fixes
  - Fetch translations a Linux `prove` run publishes - smaller, but a proof edit that needs a Rust change still needs Linux, and Windows then trusts a CI artifact
  - Keep Lean proof quests Linux-only - no work; every Lean quest carries `## Hosts`, and Windows hosts never take them
