# [S] Split 1,246-line flake.nix into focused nix/ modules

## Goal

Split root `flake.nix` (1,246 lines) into small, domain-grouped Nix files under `nix/` with a thin root `flake.nix` entrypoint, keeping every existing `devShells`, `packages`, and `formatter` output name and derivation identical.

Non-goals: bumping nixpkgs, Rust, Lean, Aeneas, or any tool version; changing any shell's package set or environment variables.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan`): ✅ split `flake.nix` immediately as an independent quest (rejected: keeping `flake.nix` monolithic or gating it on `m0/dev-speed`).

Implementation guidance:

1. **Module split under `nix/`:**
   - `nix/toolchains.nix` — `rust-stable`, `rust-toolchain`, `rustfmt-unstable`, `mk-rust-charon`, `charon-sysroots`, `aeneas`, `aeneas-dalek`, `msrv-shells`, `mkDevShell` (`dev-cargo-path`, `mbx-shim`).
   - `nix/packages.nix` — custom derivations (`acvptool`, `ct-qemu-plugin`, `openssl-evp-test`, `sde`, `binsec`, `hol-light-pkg`, `debian-cross-tools`, `armv7-cosim-tools`).
   - `nix/shells-cross.nix` — `armv7-shell`, `qemu-shell`, and all 11 cross/emulated shells (`armv7`, `aarch64`, `s390x`, `i686`, `riscv64*`, `loongarch64`, `armv6*`, `powerpc*`).
   - `nix/shells-prove.nix` — `hol-light`, `prove`, `vg`, `regenerate`.
   - `nix/shells-ct.nix` — `ctgrind`, `ct-vartime`, `binsec`, `ct-qemu`, `ct-qemu-aarch64`, `sde`, `timing`.
   - `nix/shells.nix` — `default`, `dart`, `coverage`, `site`, `openssl`, `acvp`, `wasm`, `miri`, `bench`, `msrv`, plus assembling all shell groups.
   - Deduplicate repeated Charon target lists (`flake.nix:410-415` and `430`) into one shared list.
2. **Update CI/lint scoping:**
   - Update `sh/dispatch.sh` patterns matching `flake\.(nix|lock)$` so edits under `nix/` trigger the same modules, and verify `nixfmt` covers `nix/**/*.nix`.
3. **Validation:** compare `nix eval` derivation paths (`drvPath`) of all `devShells.<system>.*` and `packages.<system>.*` before and after the refactor to confirm zero unintended derivation changes, and run `just check` and `nixfmt --check`.
