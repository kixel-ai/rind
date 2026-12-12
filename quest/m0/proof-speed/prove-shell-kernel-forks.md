# [S] Build the external kernel forks only for runs that use them

## Goal

Entering the `prove` dev shell no longer compiles rind's `nanoda` and `con-ron` forks from source when the run never starts the external kernels, so `prove.yml`'s `spec-server` and `spec-tests` jobs, `admin/prove --fast lean`, scoped `admin/prove lean <module>` runs, and macOS hosts without a warm Nix store skip those two Rust builds. Strict `admin/prove lean` still runs exactly the binaries `flake.nix` pins, and still fails loud without them.

## Plan

Found in review of [kixel-ai/rind#1543](https://github.com/kixel-ai/rind/pull/1543): `flake.nix`'s `prove` shell interpolates `${nanoda}` and `${con-ron}` into `RIND_NANODA_BIN` and `RIND_CON_RON_BIN`, so every `nix develop .#prove` builds both, and the hosted runners have no Nix binary cache.

- Expose `nanoda` and `con-ron` as flake packages and drop them from the `prove` shell's `packages` and environment.
- In `admin/prove`'s `external_kernels`, which runs only for strict `lean`, resolve each binary with `nix build --no-link --print-out-paths .#nanoda` (and `.#con-ron`), keeping `RIND_NANODA_BIN` and `RIND_CON_RON_BIN` as overrides, and failing loud when neither is available.
- Add both packages to the result key's inputs in place of the shell's, so a bump still misses the key.
- Measure `prove.yml`'s `spec-tests` job's shell setup time before and after.

## Related

- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - the self-hosted strict Lean job, which keeps building them
