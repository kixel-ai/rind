# [S] Fix ct-sde first-record mismatch classification and Ubuntu FHS address layout

## Goal

Count emitted trace records independently of the matching prefix in `admin/ct-sde` so first-record mismatches report as mismatches rather than empty traces (covered by synthetic unit tests), and preserve deterministic address layout across `nix develop .#sde --command admin/ct-sde` runs on Ubuntu (investigating `flake.nix`'s `buildFHSEnv`/bubblewrap interaction with `setarch -R`) without relaxing exact address comparison or planted controls.

Non-goals: relaxing exact instruction/memory address comparison, removing planted leak controls, or patching Intel SDE's proprietary binaries.

## Plan

- Fix trace classification in `admin/ct-sde` (`admin/ct-sde:132-186`): count emitted records from each trace independently of the matching prefix length `lines`, preserving the separate non-planted and planted branches (`admin/ct-sde:173-185`) so a non-planted divergence on record 0 reports `FAIL <name>: traces differ after 0 lines` with both records printed, a planted leak diverging on record 0 still passes as `ok`, and a genuinely empty trace still fails as `traced nothing`. Add synthetic unit tests covering equal traces, empty traces, non-planted first-record divergence, and planted first-record divergence (wired into `just ci`).
- Investigate why `nix develop .#sde --command admin/ct-sde aes_gcm` on Ubuntu x86_64 shifts code/stack addresses across two `setarch -R` runs (e.g. `0x5da00e1a167e` vs. `0x649cc5c6167e`) while direct host `sde64` passes all six checks: inspect how `flake.nix`'s `buildFHSEnv` (`sde`) and bubblewrap interact with `ADDR_NO_RANDOMIZE` / `setarch -R` and where the first address divergence appears before the measured region.
- Fix the FHS launcher or `setarch -R` invocation order so `nix develop .#sde --command admin/ct-sde aes_gcm` passes both planted leak controls and all four AES-GCM checks on Ubuntu with exact address comparison intact.

## Hosts

- linux - Intel SDE runs on Linux only
- x86_64 - Intel SDE emulates x86_64 models on x86_64 hosts
- nix - reproduces `nix develop .#sde`'s `buildFHSEnv` launcher

## Closes

- [#2050](https://github.com/kixel-ai/rind/issues/2050)
