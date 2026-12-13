# [XS] List flake.nix's Cargo.toml reads in quest.toml [repo] shell

## Goal

Local cached `just ci` (`quest test` without `--no-local-cache`) evaluates `devShells.default` cleanly and runs on `main` without failing `quest: cannot reproduce the dev shell with [repo] shell inputs alone`.

Non-goals: changing what `flake.nix`'s `msrv-shells` or `default` devShell installs.

## Plan

Culprit PR: [kixel-ai/rind#1870](https://github.com/kixel-ai/rind/pull/1870) bumped `quest` to `v0.39.11`, which checks that `[repo] shell` in `quest.toml` includes every repo file `flake.nix` reads when evaluating `devShells.<system>.default`. `flake.nix:673,676,828` reads `./Cargo.toml` and every workspace member's `Cargo.toml` (plus any other local files `flake.nix` reads for `devShells`), which `quest.toml` does not list under `[repo] shell`.

- Inspect all `builtins.readFile` / path reads in `flake.nix` required to evaluate `devShells.<system>.default` (including `Cargo.toml` and workspace member `Cargo.toml` files).
- Add the missing paths to `[repo] shell` in `quest.toml`.
- Verify plain `just ci` (with local cache enabled, not `CHECK_QUEUE=1`) succeeds on a small diff and reuses cached task verdicts on a second run.
