# [M] Isolate and fix Ubuntu+Nix ELF loader mismatch in just ci

## Goal

Reproduce and isolate why `just ci` on Ubuntu with Nix built executables and build scripts requesting Ubuntu's dynamic linker (`/lib64/ld-linux-x86-64.so.2`) alongside Nix's glibc `RUNPATH` (`/nix/store/...-glibc-2.44-79/lib`), causing five suites (`scope`, `abi-check`, `bench`, `semver`, and `pe-bytes`) to fail with exit status 127 (`undefined symbol: __pointer_chk_guard, version GLIBC_PRIVATE`), fix the root cause at the owning layer, and make mismatched-loader builds fail closed with a clear diagnostic rather than surfacing as unrelated suite failures.

Non-goals: folding this into [cache-subshell-env-and-dedup-local-check](/quest/m0/ci-speed/cache-subshell-env-and-dedup-local-check.md) (already owned and deleted by open [PR #3325](https://github.com/kixel-ai/rind/pull/3325)), reintroducing dev-shell `cargo`/`lake` PATH wrappers in `flake.nix` (intentionally reverted by [PR #3316](https://github.com/kixel-ai/rind/pull/3316), commit `e549f66555`), breaking legitimate `RUSTFLAGS`/`CARGO_ENCODED_RUSTFLAGS` handling in `sh/abi-check.sh:39-42`, or breaking portability across NixOS, macOS, and GitHub Actions (`ALLOW_HOST_TOOLCHAIN`).

## Plan

Decided 2027-01-02 (Orchestrator, `/quest-import` [#3368](https://github.com/kixel-ai/rind/issues/3368)): ✅ track [#3368](https://github.com/kixel-ai/rind/issues/3368) as a standalone `[M]` quest in `m0/ci-speed/` to isolate the exact trigger channel before editing code and land the fix at the owning layer (`rind`, `mbx`, `quest`, or host dotfiles), keeping only a minimal fail-closed guard in `rind` if the root cause lives upstream (rejected: blindly scrubbing env vars or re-wrapping `cargo` in `flake.nix` before isolating the trigger, since `#3316` reverted `cargo` wrappers and `sh/abi-check.sh` reads `RUSTFLAGS`; folding into `cache-subshell-env-and-dedup-local-check.md`, which `#3325` deletes; closing as host misconfiguration without a fail-closed diagnostic).

### Verified failure mechanism and issue-prose correction

- **Verified ELF/glibc mismatch:** On Ubuntu 26.04.1 LTS with Nix + `mbx 2.6.0` + `quest`, `/home/kixelated/.cargo/bin/cargo` exports `RUSTFLAGS='-C linker=/usr/bin/gcc'` and execs `~/.rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/bin/cargo`. Nix's `rust-minimal-1.98.1/.../gcc-ld/ld.lld` wraps `ld.lld` with `NIX_LDFLAGS` rpath injection but no `nix-support/dynamic-linker`. When `/usr/bin/gcc` invokes that wrapped `ld.lld` inside a Nix dev shell environment, `/usr/bin/gcc` emits `-dynamic-linker /lib64/ld-linux-x86-64.so.2` while Nix's `ld-wrapper` injects `-rpath /nix/store/...-glibc-2.44-79/lib`, yielding exit status 127 (`symbol lookup error: /nix/store/...-glibc-2.44-79/lib/libc.so.6: undefined symbol: __pointer_chk_guard, version GLIBC_PRIVATE`).
- **Correction to issue prose:** `flake.nix:593-616` sets `RUSTUP_TOOLCHAIN=nix-with-rust-src` / `nix-without-rust-src` solely to split `mbx`'s proc-macro cache key (`UPSTREAM.md:56-62`), **not** to keep host rustup out. Meanwhile `dev-cargo-path` (`flake.nix:570-582`) appends `$CARGO_HOME/bin` to `PATH` (`UPSTREAM.md:47-54`), and neither `flake.nix` nor `sh/ci.sh:1-151` / `sh/dispatch.sh:34-56` / `sh/subshell.sh:1-49` scrubs inherited `CARGO`, `RUSTC`, `RUSTFLAGS`, `CARGO_ENCODED_RUSTFLAGS`, or `CARGO_TARGET_*_LINKER`.
- **Affected task paths:** `sh/tasks/scope.sh:1-29`, `sh/tasks/abi-check.sh:1-18` (`sh/abi-check.sh:35-52`), `sh/tasks/bench.sh:1-24`, `sh/tasks/semver.sh:1-22` (`sh/semver.sh:57-125`), and `sh/tasks/pe-bytes.sh:1-15` (`admin/wrapper-abi/manifest.py:59-74`), first observed at commit `25552f6071` ([PR #3152](https://github.com/kixel-ai/rind/pull/3152)).

### Candidate trigger channels to isolate first

Before editing code, isolate which of these three channels actually triggers the mismatch during `just ci`:

1. **Inherited env vars** surviving `quest test` and `nix develop .#ct-vartime` (`CARGO`, `RUSTC`, `RUSTFLAGS='-C linker=/usr/bin/gcc'`, `CARGO_ENCODED_RUSTFLAGS`, `CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER`).
2. **`mbx 2.6.0` link/build-script/remote cache** (`cache_links = true`, `build_script_execution = true`, `remote.url = http://127.0.0.1:8339`, `remote.trust_writes = true`) restoring `*.mbx-real` build scripts or executables originally built with Ubuntu's loader + Nix `RUNPATH`.
3. **`quest test` task environment construction** when launching `sh/dispatch.sh task ...`.

### Owning-layer rule and coordination catches

- **Fix at the owning layer:** If reproduction proves the root cause lies in `mbx`, `quest`, or host dotfiles, file or fix it in that upstream repository rather than adding a local crutch in `rind`, and keep only a minimal fail-closed toolchain/linker guard in `rind` if `rind` owns the boundary (documenting any temporary workaround in `UPSTREAM.md` per `CONTRIBUTING.md`).
- **Preserve settled boundaries:** Respect commit `e549f66555` ([PR #3316](https://github.com/kixel-ai/rind/pull/3316), reverting dev-shell `cargo` wrappers in `flake.nix`), keep `sh/abi-check.sh:39-42`'s legitimate `RUSTFLAGS`/`CARGO_ENCODED_RUSTFLAGS` support working, and preserve portability on NixOS, Ubuntu+Nix, macOS, and GitHub Actions (`ALLOW_HOST_TOOLCHAIN`).
- **Coordinate with open PRs:** Check interaction with open [PR #3325](https://github.com/kixel-ai/rind/pull/3325) (rewrites `sh/subshell.sh` with cached `nix print-dev-env` snapshots—verify whether cached snapshots capture leaked `CARGO`/`RUSTFLAGS`/`CARGO_TARGET_*_LINKER`) and open [PR #3358](https://github.com/kixel-ai/rind/pull/3358) (`fix/gate-admission`, edits `sh/ci.sh` and `sh/dispatch.sh`).

### Implementation steps

1. **Reproduce and isolate on Ubuntu+Nix:**
   - Run `CHECK_MODULES="scope abi-check bench semver pe-bytes" just ci origin/main` on Ubuntu+Nix while logging `env | grep -E '^(PATH|CARGO|RUST|NIX_|MBX_)'` inside task entrypoints and inspecting failing binaries and `*.mbx-real` build scripts with `readelf -l` (program interpreter) and `readelf -d` (`RUNPATH`).
   - Run the same probe both with the default `mbx` local/remote cache and with an isolated `MBX_CACHE_DIR` plus `MBX_REMOTE_MODE=off` (and compare `quest test` against direct `sh/dispatch.sh task ...`) to pinpoint whether inherited env vars, `mbx` cache restoration, or `quest test` env handling is the trigger.
2. **Fix the root cause and add a fail-closed diagnostic:**
   - Land the root-cause fix at the owning layer (`rind`'s `flake.nix:570-643` / `sh/ci.sh` / `sh/dispatch.sh` / `sh/subshell.sh`, or upstream in `mbx` / `quest` / dotfiles with only the minimal fail-closed boundary guard in `rind`).
   - Ensure any mismatched host-linker / Nix-`RUNPATH` build fails closed with a clear diagnostic naming the conflicting linker/interpreter or env var rather than failing downstream suites with exit 127.
   - Add regression tests (extending `sh/test-mbx-toolchain.sh` and/or `sh/test-guards.sh`) proving the isolated failure mode is caught cleanly.
3. **Verify:**
   - Run `bash sh/test-mbx-toolchain.sh`, `bash sh/test-guards.sh`, `CHECK_MODULES="scope abi-check bench semver pe-bytes" just ci origin/main`, and full `just ci` on Ubuntu+Nix, confirming all five suites pass and built binaries request Nix's dynamic linker matching their `RUNPATH`.
   - Verify NixOS, macOS, and `ALLOW_HOST_TOOLCHAIN=1` behavior remain unbroken.

## Hosts

- linux - reproduces the Ubuntu+Nix glibc/loader mismatch and runs `sh/test-mbx-toolchain.sh`, `sh/test-guards.sh`, and `just ci`
- x86_64 - matches the failing Ubuntu+Nix host architecture (`/lib64/ld-linux-x86-64.so.2`)
- nix - exercises `flake.nix` dev shells and `nix develop .#ct-vartime`

## Closes

- [#3368](https://github.com/kixel-ai/rind/issues/3368)

## Related

- [Cache subshell dev environments as a bridge and deduplicate just check](/quest/m0/ci-speed/cache-subshell-env-and-dedup-local-check.md) - open PR `#3325` rewrites `sh/subshell.sh` with cached `nix print-dev-env` snapshots
