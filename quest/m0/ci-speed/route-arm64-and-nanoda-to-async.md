# [XS] Route arm64 build/lints and nanoda to self-hosted async slots

## Goal

Once `kixel-ai/dotfiles` allowlists `build.yml`, `lints.yml`, and `nanoda.yml`, route `build (ubuntu-24.04-arm, stable)`, `build / armv7`, and `lints / clippy-aarch64` on `main` to `public-async-arm64` (with local `mbx`) and `nanoda.yml` on `main` to `public-async`, cutting ~45 hosted runner-hours/month and bringing weekly `nanoda` from up to `4.5h` down to `~25–40m`.

Non-goals: moving untrusted PR or fork runs onto self-hosted runners; modifying `kixel-ai/dotfiles` from this repository.

## Plan

Observed baseline (`v_workflow_jobs`, `51653317889`, `50664229248`):
- `public-async-arm64` (`azure-arm`, 3 runners) has a `1s` median queue wait, while hosted `ubuntu-24.04-arm` still runs `build / armv7` (`37.3m/day`), `build (ubuntu-24.04-arm, stable)` (`11.8m/day`), and `lints / clippy-aarch64` (`4.1m/day`) with zero cache.
- Hosted `nanoda.yml` takes `144m` median / `269m` max (4.5h, 50% fail rate) on 4-core `ubuntu-24.04`.

Implementation guidance:
1. Update `.github/workflows/build.yml:45,154` (`ubuntu-24.04-arm` and `armv7`) and `.github/workflows/lints.yml:27` (`clippy-aarch64`) to select `["self-hosted","public-async-arm64"]` on `main` (respecting `inputs.runner`, falling back to `ubuntu-24.04-arm` elsewhere) and wire pinned `jdx/mr-boxington-action` (`backend: local`, `empty-volume-fallback: false`, matching `queue-build.yml`'s `linux-aarch64`) + `mbx setup --yes`.
2. Update `.github/workflows/nanoda.yml:17` to select `["self-hosted","public-async"]` when `github.ref == 'refs/heads/main' && github.repository == 'kixel-ai/rind'`, else `ubuntu-24.04`.
3. Verify `actionlint`, `zizmor --offline .github`, `sh/test_nightly.py`, `sh/release-check.sh --check`, and `just ci`.

## Waiting

- kixel-ai/dotfiles: [kixel-ai/dotfiles#1443](https://github.com/kixel-ai/dotfiles/issues/1443) deploys `rind/.github/workflows/{build,lints}.yml@refs/heads/main` in `public-async-arm64.kixel-ai` and `rind/.github/workflows/nanoda.yml@refs/heads/main` in `public-async.kixel-ai` (`nixos/modules/ci-public-workflows.nix`). Check `gh api repos/kixel-ai/dotfiles/issues/1443 --jq .state` is `closed` and `nixos/modules/ci-public-workflows.nix` on `dotfiles` `main` lists all three entries.

## Related

- [Route allowlisted Linux builds/sanitizers/vg to async slots, wire mbx on build/miri/Windows/macOS, and cache con-leche](/quest/m0/ci-speed/async-runners-and-mbx-for-builds.md) - unblocked companion quest
- [Fix weekly nanoda build and refresh stale ECDSA lean-proofs.json verdicts](/quest/m0/fix-nanoda-and-stale-verdicts.md) - fixes `Rind.Armv7.Rsa.Axioms` in `nanoda.yml`
