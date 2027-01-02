# [M] Isolate and fix Ubuntu+Nix ELF loader mismatch in just ci

## Goal

Reproduce and isolate why `just ci` on Ubuntu with Nix built executables and build scripts requesting Ubuntu's dynamic linker (`/lib64/ld-linux-x86-64.so.2`) alongside Nix's glibc `RUNPATH` (`/nix/store/...-glibc-2.44-79/lib`), causing five suites (`scope`, `abi-check`, `bench`, `semver`, and `pe-bytes`) to fail with exit status 127 (`undefined symbol: __pointer_chk_guard, version GLIBC_PRIVATE`), fix the root cause at the owning layer, and make mismatched-loader builds fail closed with a clear diagnostic rather than surfacing as unrelated suite failures.

Non-goals: folding this into `cache-subshell-env-and-dedup-local-check.md` (already owned and deleted by open [PR #3325](https://github.com/kixel-ai/rind/pull/3325)), reintroducing dev-shell `cargo`/`lake` PATH wrappers in `flake.nix` (intentionally reverted by [PR #3316](https://github.com/kixel-ai/rind/pull/3316), commit `e549f66555`), breaking legitimate `RUSTFLAGS`/`CARGO_ENCODED_RUSTFLAGS`/`CARGO_TARGET_*_LINKER` handling in `sh/abi-check.sh:39-42`, `sh/rustflags.sh:6-19`, or `flake.nix:124`, or breaking portability across NixOS, macOS, GitHub Actions, and local `ALLOW_HOST_TOOLCHAIN=1`.

## Plan

Decided 2027-01-02 (Orchestrator, `/quest-import` [#3368](https://github.com/kixel-ai/rind/issues/3368)): ✅ track [#3368](https://github.com/kixel-ai/rind/issues/3368) as a standalone `[M]` quest in `m0/ci-speed/` to isolate the exact trigger channel before editing code and land the fix at the owning layer (`rind`, `mbx`, `quest`, or host dotfiles), keeping only a minimal fail-closed guard in `rind` if the root cause lives upstream (rejected: blindly scrubbing env vars or re-wrapping `cargo` in `flake.nix` before isolating the trigger, since `#3316` reverted `cargo` wrappers and `sh/abi-check.sh`/`sh/rustflags.sh`/`flake.nix:124` rely on flag and linker vars; folding into `cache-subshell-env-and-dedup-local-check.md`, which [PR #3325](https://github.com/kixel-ai/rind/pull/3325) deletes; closing as host misconfiguration without a fail-closed diagnostic).

### Verified failure mechanism and issue-prose correction

- **Verified ELF/glibc mismatch:** On Ubuntu 26.04.1 LTS with Nix + `mbx 2.6.0` + `quest`, `/home/kixelated/.cargo/bin/cargo` exports `RUSTFLAGS='-C linker=/usr/bin/gcc'` and execs `~/.rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/bin/cargo`. Nix's `rust-minimal-1.98.1/.../gcc-ld/ld.lld` wraps `ld.lld` with `NIX_LDFLAGS` rpath injection but no `nix-support/dynamic-linker`. When `/usr/bin/gcc` invokes that wrapped `ld.lld` inside a Nix dev shell environment, `/usr/bin/gcc` emits `-dynamic-linker /lib64/ld-linux-x86-64.so.2` while Nix's `ld-wrapper` injects `-rpath /nix/store/...-glibc-2.44-79/lib`, yielding exit status 127 (`symbol lookup error: /nix/store/...-glibc-2.44-79/lib/libc.so.6: undefined symbol: __pointer_chk_guard, version GLIBC_PRIVATE`).
- **Correction to issue prose:** `flake.nix:593-616` sets `RUSTUP_TOOLCHAIN=nix-with-rust-src` / `nix-without-rust-src` solely to split `mbx`'s proc-macro cache key (`UPSTREAM.md:56-62`), **not** to keep host rustup out. Meanwhile `dev-cargo-path` (`flake.nix:570-582`) appends `$CARGO_HOME/bin` to `PATH` (`UPSTREAM.md:47-54`), `mbx-shim` (`flake.nix:597-607`) prepends `mbx`'s shim directory to `PATH`, and neither `flake.nix` nor `sh/ci.sh:1-151` / `sh/dispatch.sh:34-56` / `sh/subshell.sh:1-49` scrubs inherited `CARGO`, `RUSTC`, `RUSTFLAGS`, `CARGO_ENCODED_RUSTFLAGS`, or `CARGO_TARGET_*_LINKER`.
- **Affected task paths:** `sh/tasks/scope.sh:1-29`, `sh/tasks/abi-check.sh:1-18` (`sh/abi-check.sh:35-52`), `sh/tasks/bench.sh:1-24`, `sh/tasks/semver.sh:1-22` (`sh/semver.sh:57-125`), and `sh/tasks/pe-bytes.sh:1-15` (`admin/wrapper-abi/manifest.py:59-74`), first observed at commit `25552f6071` ([PR #3152](https://github.com/kixel-ai/rind/pull/3152)).

### Candidate trigger channels to isolate first

Before editing code, isolate which of these four channels actually triggers the mismatch during `just ci`:

1. **Inherited env vars** surviving `quest test` and `nix develop .#ct-vartime` (`CARGO`, `RUSTC`, `RUSTFLAGS='-C linker=/usr/bin/gcc'`, `CARGO_ENCODED_RUSTFLAGS`, `CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER`).
2. **Host `cargo` wrapper reached via `PATH` or underneath `mbx`'s shim** (`flake.nix:570-582` `dev-cargo-path`, `flake.nix:597-607` `mbx-shim`), where `/home/kixelated/.cargo/bin/cargo` sets `RUSTFLAGS='-C linker=/usr/bin/gcc'` at invocation time even if `sh/ci.sh` / `sh/dispatch.sh` started with a clean environment.
3. **`mbx 2.6.0` link/build-script/remote cache** (`cache_links = true`, `build_script_execution = true`, `remote.url = http://127.0.0.1:8339`, `remote.trust_writes = true`) restoring `*.mbx-real` build scripts or executables originally built with Ubuntu's loader + Nix `RUNPATH`.
4. **`quest test` task environment construction** when launching `sh/dispatch.sh task ...`.

### Owning-layer rule and coordination catches

- **Fix at the owning layer:** If reproduction proves the root cause lies in `mbx` (`jdx/mr-boxington`, `UPSTREAM.md:58-61`), `quest`, or host dotfiles, file or fix it in that upstream repository rather than adding a local crutch in `rind` (obtaining the maintainer's approval of the text before posting outside `kixel-ai`, `kixelated`, or `moq-dev` per `CONTRIBUTING.md:404`), and keep only a minimal fail-closed toolchain/linker guard in `rind` if `rind` owns the boundary (documenting any temporary workaround in `UPSTREAM.md`).
- **Preserve settled boundaries:** Respect commit `e549f66555` ([PR #3316](https://github.com/kixel-ai/rind/pull/3316), reverting dev-shell `cargo` wrappers in `flake.nix`). Do not clobber legitimate flag or linker env vars: `sh/abi-check.sh:39-42` and `sh/rustflags.sh:6-19` (used by `admin/ctgrind` and `rs-extended-full`) read/append `RUSTFLAGS` and `CARGO_ENCODED_RUSTFLAGS`, and `flake.nix:124` sets `CARGO_TARGET_${var}_LINKER` for `qemu-shell` / `ctgrind-shell` cross shells. Keep NixOS, Ubuntu+Nix, macOS, GitHub Actions, and the local `ALLOW_HOST_TOOLCHAIN=1` opt-out (`sh/dispatch.sh:43`) working independently.
- **Coordinate with open PRs:** Check interaction with open [PR #3325](https://github.com/kixel-ai/rind/pull/3325) (rewrites `sh/subshell.sh` with cached `nix print-dev-env` snapshots—verify whether cached snapshots capture leaked `CARGO`/`RUSTFLAGS`/`CARGO_TARGET_*_LINKER`) and open [PR #3358](https://github.com/kixel-ai/rind/pull/3358) (`fix/gate-admission`, edits `sh/ci.sh` and `sh/dispatch.sh`).

### Implementation steps

1. **Reproduce and isolate on Ubuntu+Nix:**
   - Run `CHECK_MODULES="scope abi-check bench semver pe-bytes" just ci origin/main` on Ubuntu+Nix against a diff that edits `rind/src/` (such as commit `25552f6071` from [PR #3152](https://github.com/kixel-ai/rind/pull/3152), because `sh/semver.sh:85-87` skips `cargo semver-checks` unless a published crate's `src/`, `Cargo.toml`, or `build.rs` changed) while logging `command -v cargo`, what `mbx`'s shim executes, and `env | grep -E '^(PATH|CARGO|RUST|NIX_|MBX_)'` inside task entrypoints, and inspecting failing binaries and `*.mbx-real` build scripts with `readelf -l` (program interpreter) and `readelf -d` (`RUNPATH`).
   - Run the same probe both with the default `mbx` local/remote cache and with an isolated `MBX_CACHE_DIR` plus `MBX_REMOTE_MODE=off` (and compare `quest test` against direct `sh/dispatch.sh task ...`) to pinpoint which of the four candidate channels triggers the mismatch.
2. **Fix the root cause and add a fail-closed diagnostic:**
   - Land the root-cause fix at the owning layer (`rind`'s `flake.nix:570-643` / `sh/ci.sh` / `sh/dispatch.sh` / `sh/subshell.sh`, or upstream in `mbx`—with maintainer approval of the text—/ `quest` / dotfiles, keeping only the minimal fail-closed boundary guard in `rind`).
   - Ensure any mismatched host-linker / Nix-`RUNPATH` build fails closed with a clear diagnostic naming the conflicting linker/interpreter or env var rather than failing downstream suites with exit 127.
   - Add a targeted negative test covering the isolated failure mode. Note that `sh/test-mbx-toolchain.sh:62` strips `RUSTFLAGS`/`CARGO_ENCODED_RUSTFLAGS` and lines 13–16 exit 0 when `mbx`'s shim is inactive, so any new case (in `sh/test-mbx-toolchain.sh`, `sh/test-guards.sh`, or a dedicated script) must use its own invocation that preserves/injects the offending linker flags or wrapper and must fail rather than silently skip when the guard is absent.
3. **Verify:**
   - Run `bash sh/test-mbx-toolchain.sh`, `bash sh/test-guards.sh`, `CHECK_MODULES="scope abi-check bench semver pe-bytes" just ci origin/main` (including verifying `semver` against a diff touching `rind/src/` so `cargo semver-checks` actually compiles and links), and full `just ci` on Ubuntu+Nix, confirming all five suites pass and built binaries request Nix's dynamic linker matching their `RUNPATH`.
   - Confirm cross-shell `CARGO_TARGET_*_LINKER` (`flake.nix:124`), `sh/rustflags.sh`, `sh/abi-check.sh`, NixOS, GitHub Actions, and `ALLOW_HOST_TOOLCHAIN=1` remain unbroken; keep `sh/ci.sh` Bash 3.2-compatible (`sh/test-guards.sh`) and verify macOS over SSH (per `CONTRIBUTING.md`) if `flake.nix` or shared shell hooks change.

## Hosts

- linux - reproduces the Ubuntu+Nix glibc/loader mismatch and runs `sh/test-mbx-toolchain.sh`, `sh/test-guards.sh`, and `just ci`
- x86_64 - matches the failing Ubuntu+Nix host architecture (`/lib64/ld-linux-x86-64.so.2`)
- nix - exercises `flake.nix` dev shells and `nix develop .#ct-vartime`

## Closes

- [#3368](https://github.com/kixel-ai/rind/issues/3368)
