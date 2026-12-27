# [S] Fix weekly Miri i686 address exhaustion in test_hosed_rng and fail loud on self-hosted userns

## Goal

Eliminate the weekly `miri` `i686-unknown-linux-gnu` address-space exhaustion on `main` in `mid::rsa_priv::generate::tests::test_hosed_rng` by diagnosing the roles of PR #2492 (`1bdf1e81f`) and PR #2921 (`a88697977`), fixing any `PosInt::mont_exp` regression if present, moving `test_hosed_rng`'s 5-round Miller–Rabin prime check into `sh/miri.sh`'s `slow` policy while keeping a cheap `PosInt::mont_exp` test in the i686 Miri run and preserving all native FIPS 186-5 RSA keygen coverage, and make `.github/actions/userns` fail loud with an actionable diagnostic when a self-hosted Linux runner denies unprivileged user namespaces for Intel SDE's `bwrap` sandbox, without assuming passwordless `sudo`.

Non-goals: rerunning weekly jobs or raising timeouts to mask symptoms; deleting `test_hosed_rng` or weakening native FIPS 186-5 RSA keygen coverage; editing `kixel-ai/dotfiles` runner hosts (tracked separately in `kixel-ai/dotfiles#1847`).

## Plan

Weekly alert [kixel-ai/rind#3005](https://github.com/kixel-ai/rind/issues/3005) grouped two unrelated `main` failures under `ci:kixel-ai/rind:weekly:main`:

1. **Miri `i686-unknown-linux-gnu` address exhaustion in `test_hosed_rng`**:
   - Dec 20 run [50585395936](https://github.com/kixel-ai/rind/actions/runs/50585395936) passed in 33m; Dec 27 run [52066640719](https://github.com/kixel-ai/rind/actions/runs/52066640719) failed after 4,001s on `mid::rsa_priv::generate::tests::test_hosed_rng` with `error: resource exhaustion: there are no more free addresses in the address space` inside `low::generic::limb32::mont::sub_limbs_masked` ← `PosInt::<64>::mont_exp_in` ← `PosInt::<64>::mont_exp` (`rind/src/low/posint.rs:634`) ← `MillerRabinParams::check_base` (`rind/src/mid/rsa_priv/generate.rs:285`). This is not a timeout (`.config/nextest.toml`'s `default-miri` profile terminates only after `600s × 24 = 14,400s`, and the job timeout is 300m).
   - Leading suspect: PR #2492 (`1bdf1e81f`, Dec 22) added the `"candidate rng, after the first prime"` subcase to `test_hosed_rng` (`rind/src/mid/rsa_priv/generate.rs:376-412`), so the passing Dec 20 run never executed those 5 Miller–Rabin rounds (`rind/src/mid/rsa_key_size.rs:34`) on a real 1024-bit prime—each calling `check_base`'s full `1..1024` squaring loop (`rind/src/mid/rsa_priv/generate.rs:285-315`)—nor did `sh/miri.sh` add `test_hosed_rng` alongside the 6 other excluded `mid::rsa_priv::generate::tests::*` tests (`sh/miri.sh:20-24`, `124-129`). `test_hosed_rng`'s third subcase also uses nondeterministic `SystemRandom` for candidate generation.
   - Secondary suspect: PR #2921 (`a88697977`, Dec 26) switched non-x86_64 `PosInt::mont_exp` (`rind/src/low/posint.rs:626-643`, `908-915`) from a heap `Vec` to an 8 KiB stack array (`STACK_WORDS = 32`, `WINDOW = 5`), which may interact with Miri's 32-bit address reuse (`-Zmiri-address-reuse-rate=1`, `sh/miri.sh:173-179`).
2. **Self-hosted `.github/actions/userns` silent skip**:
   - Dec 25 `x86-cpu` run [51776011805](https://github.com/kixel-ai/rind/actions/runs/51776011805) passed on GitHub-hosted runners; Dec 27 run [52130184203](https://github.com/kixel-ai/rind/actions/runs/52130184203) failed solely on `desktop-kixel-ai-public-async-1` with `bwrap: Operation not permitted`.
   - `.github/actions/userns/action.yml:1-13` only runs `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0` when `runner.environment != 'self-hosted'`, silently succeeding on self-hosted runners even when AppArmor restricts unprivileged user namespaces. Every caller (`x86-cpu.yml:43-45`, `88-90`, `ctgrind.yml:256-258`, `fuzz.yml:245-248`) runs `./.github/actions/nix` before `./.github/actions/userns`, and both `x86-cpu.yml` and `fuzz.yml` run Intel SDE (`flake.nix:301-326`, `pkgs.buildFHSEnv` / `bwrap`) on `["self-hosted", "public-async"]`.

Implementation steps:

1. **Diagnose `#2492` vs `#2921` from the run `52066640719` address-exhaustion error**:
   - Reproduce `mid::rsa_priv::generate::tests::test_hosed_rng` under `i686-unknown-linux-gnu` Miri (matching `sh/miri.sh`'s `sh/portable.rustflags` and `-Zmiri-disable-isolation -Zmiri-address-reuse-rate=1`) both on current `main` (with `#2921`) and with `#2921`'s stack-scratch change reverted on top of `#2492`.
   - Determine whether `#2492`'s 5-round prime check exhausts 32-bit Miri's address space even with the old heap table, or whether `#2921`'s 8 KiB stack array introduced a 32-bit Miri address-reuse regression or bug.
   - Gate step 2 on the finding: if `#2921` introduced a bug or regression in `PosInt::mont_exp`, fix it without regressing native RSA performance before adjusting Miri's `slow` list; record the diagnosis in the PR body.
2. **Update `test_hosed_rng` Miri policy while keeping i686 `mont_exp` coverage**:
   - Once step 1 confirms no unfixed `mont_exp` bug remains, split `test_hosed_rng` in `rind/src/mid/rsa_priv/generate.rs` so fast deterministic RNG-error paths (e.g., immediate candidate-RNG failure with `&[]` and MR-base-RNG failure with a fixed candidate + `&[]`) stay fast and deterministic under Miri, while the 5-round prime-accepting subcase (and any `SystemRandom` subcase) lives in a separate test listed in `sh/miri.sh`'s `slow` array (matching the 6 sibling `mid::rsa_priv::generate::tests::*` entries). Keep all native subcases so native `cargo nextest` retains full FIPS 186-5 coverage.
   - Because `sh/miri.sh` already excludes `low::posint::tests::aws_lc_mod_exp`, `low::posint::tests::mont_exp_matches_square_and_multiply`, all other `mid::rsa_priv::generate::tests::*` tests, `::acvp`, and 32-bit `high::rsa`, removing `test_hosed_rng`'s prime check would otherwise leave `PosInt::mont_exp` with zero i686 Miri coverage (violating `sh/miri.sh:19-23`). Add/keep one cheap deterministic `PosInt::mont_exp` unit test in `rind/src/low/posint.rs` that stays out of `slow` and exercises the portable stack-scratch path (e.g., a small modulus with `k <= STACK_WORDS` and a 1-word exponent) under i686 Miri.
   - Confirm `sh/miri.sh`'s `cargo miri nextest list` stale-entry check passes with zero stale entries.
3. **Add a fail-loud self-hosted preflight to `.github/actions/userns`**:
   - On `runner.environment == 'self-hosted'`, probe the actual capability/sandbox path without invoking `sudo`: run the dev shell's `sde` FHS sandbox with a trivial command (e.g., `nix develop .#sde --command sde -version`, since every workflow runs `./.github/actions/nix` first and Ubuntu AppArmor profiles attach by binary path; do not rely on bare `unshare --user true`, which exits 0 on Ubuntu 23.10+ even when `kernel.apparmor_restrict_unprivileged_userns=1` denies capabilities inside the namespace).
   - If the probe fails, print an actionable diagnostic naming the runner, `/proc/sys/kernel/apparmor_restrict_unprivileged_userns` (when readable), the requirement for Nix `buildFHSEnv` / `bwrap` (Intel SDE), `UPSTREAM.md` ("Ubuntu's AppArmor denies Intel SDE's sandbox"), and [kixel-ai/dotfiles#1847](https://github.com/kixel-ai/dotfiles/issues/1847), then exit nonzero.
   - Keep the existing `sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0` path for non-self-hosted runners unchanged, and update `UPSTREAM.md`'s entry if needed to document the self-hosted preflight.
4. **Validation**:
   - Run `just check` and `just ci`.
   - Run `sh/miri.sh i686-unknown-linux-gnu` locally (via `quest gate` in `nix develop .#miri`) or dispatch `.github/workflows/miri.yml` on the branch to verify i686 Miri passes cleanly and exercises the kept `PosInt::mont_exp` test.
   - Exercise `.github/actions/userns`'s self-hosted probe script on both allowed and denied paths without `sudo`.

## Closes

- https://github.com/kixel-ai/rind/issues/3005

## Related

- https://github.com/kixel-ai/dotfiles/issues/1847 - host-ops tracking for `desktop-kixel-ai-public-async-1` denying `bwrap` unprivileged user namespaces
