# [S] Make the cached Quest CI shell reproducible

## Goal

`just ci` evaluates its cached Nix dev shell from the declared shell inputs and reaches its checks on a clean checkout.

## Plan

[The December 12 upstream audit](https://github.com/kixel-ai/rind/pull/1882) reproduced the failure on both its branch and clean main: `quest test --all --only format` cannot represent the synthetic shell's `Cargo.toml` as a Nix string. Declare the files read by the relevant `flake.nix` shell evaluations in `quest.toml`'s `[repo] shell` and verify the cached path from a clean checkout. Compare normal and cached shell derivations so a later manifest-only change invalidates the cached shell.
