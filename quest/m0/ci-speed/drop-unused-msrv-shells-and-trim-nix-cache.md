# [S] Drop unused dynamic msrv-shells from devShells and narrow nix-cache.yml triggers

## Goal

Remove unused dynamic `// msrv-shells` from `flake.nix`'s `devShells` attribute set and narrow `quest.toml` `[repo] shell` and `.github/workflows/nix-cache.yml` `on.push.paths` so ordinary crate `Cargo.toml` edits stop busting `quest`'s dev-shell evaluation cache and firing ~160 wasted no-op `nix-cache.yml` runs (~320 hosted jobs, ~10 hosted runner-hours/month).

Non-goals: weakening MSRV checking for published crates (if a future published crate overrides the workspace `rust-version`, `sh/dispatch.sh:474` still detects it and fails loudly until an explicit shell is added); changing `nix-cache.yml`'s weekly refresh schedule or OIDC cache publishing rules.

## Plan

Profiled/verified locally on `azure-x64` (`Cargo.toml`, `flake.nix:746-771,1342`, `51687277936`):
- Workspace `rust-version = "1.90"`. Only 3 members declare a different `rust-version` (`fuzz` `1.94`, `rind-bench` `1.95`, `rind-bench-boring` `1.95`) and **all 3 are unpublished** (`publish = false`), which `sh/dispatch.sh:467` skips — so `msrv-shells` currently produces **zero** shells used by CI.
- Merging `// msrv-shells` into `devShells` forces `quest.toml:21` (`shell = ["Cargo.toml", "*/Cargo.toml", "admin/*/Cargo.toml"]`) and `nix-cache.yml:7-10` to depend on every workspace member's `Cargo.toml`.
- `nix-cache.yml` ran `188` times (`376` hosted jobs, `~11–12` hosted h/30d), with ~90% downloading 306 Nix paths on both `ubuntu-24.04` (`113s`) and `ubuntu-24.04-arm` (`81s`) only to print `quest: pushed 0 paths to public-ci`.

Implementation guidance:
1. **`flake.nix:746-771,1342`**: Delete the dynamic `msrv-shells` generator and its `// msrv-shells` merge into `devShells` (or move to a separate non-`devShells` output if ever needed; keep `devShells.msrv` reading only root `Cargo.toml`'s `workspace.package.rust-version`).
2. **`quest.toml:21`**: Remove `"*/Cargo.toml"` and `"admin/*/Cargo.toml"` from `[repo] shell` (verify with `quest test --explain` / `quest check` that `cachedDevShell` reproduces `devShells.default` from `flake.nix`, `flake.lock`, and the minimal `[repo] shell` files alone).
3. **`.github/workflows/nix-cache.yml:7-10`**: Remove `"*/Cargo.toml"` and `"admin/*/Cargo.toml"` from `on.push.paths` (keep `Cargo.toml` only if `devShells.msrv` is in `[repo] cache`, plus `flake.nix`, `flake.lock`, `quest.toml`, `proofs/lean-toolchain`, `.github/workflows/nix-cache.yml`, `.github/actions/nix/**`).
4. **Verify**: Run `nix flake check` / `nix path-info --derivation .#devShells.x86_64-linux.{default,hol-light,prove,msrv}`, `actionlint`, `zizmor --offline .github`, `sh/test_affected.py`, and `just ci` (including `msrv`, `nix`, `versions`).
