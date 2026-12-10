# [XL] A native Windows host runs the Lean proof chain

## Goal

`admin/prove lean`, rind's Charon, Aeneas, and Lean chain, passes on a native Windows x86_64 host with AVX2, with no WSL, nix, or SSH to another host. It translates the same Rust to the same `Funs.lean` and `Types.lean` as Linux (byte-identical, which shows the Windows Charon and Aeneas match upstream's) and builds every `Rind.*` module, with `dalek` and the intrinsic vectors included, so no check is skipped. Proof quests can then run on a Windows agent host, which more than doubles the hosts the proof backlog can use at once.

Non-goals: `admin/prove hol-light`, `cosim`, `vg`, and `bytes` on Windows (HOL Light, qemu, and the Vale toolchain are separate ports); running hosted CI on Windows; matching Linux's `admin/prove key lean` key, which hashes the nix dev shell's derivation.

## Plan

Why (maintainer, 2026-12-09, on [kixel-ai/rind#1722](https://github.com/kixel-ai/rind/pull/1722#issuecomment-7569770333)): a Windows session claimed [reuse-cache-model](/quest/m1/tls-pq-proofs/reuse-cache-model.md), could not build its Lean refactor, and released it. The Windows rule forbids routing such checks over SSH, so the checks get fixed to run here. That quest's `## Hosts` restriction is a stopgap until this lands and so is the one [kixel-ai/rind#1448](https://github.com/kixel-ai/rind/pull/1448) adds to [hypothesis-witnesses](/quest/m4/verified/hypothesis-witnesses.md) for the same reason: delete both when this lands. [mldsa-loops](/quest/m1/tls-pq-proofs/mldsa-loops.md)'s, which [kixel-ai/rind#1723](https://github.com/kixel-ai/rind/pull/1723) added after a Windows session released it too, is the same stopgap: delete it too.

What Windows lacks today (the `prove` shell in `flake.nix` supplies each on Linux and macOS):

- **Charon and Aeneas.** `flake.nix` pins Aeneas's nightly release (`aeneas-release`, with Charon's `rust-charon` nightly), which ships only `linux-x86_64`, `linux-aarch64`, and `macos-aarch64` tarballs. Build Charon (a Rust driver linked to the pinned nightly's `rustc-dev`, `windows-msvc` host) and Aeneas (OCaml) at the revisions that pair names, in a fork under kixel-ai, and publish a `windows-x86_64` tarball beside upstream's as a release asset. `admin/prove` fetches and verifies it against a hash it pins, installs it under `~/.cache/rind/`, and sets the environment the nix wrapper sets for `charon` (`flake.nix`'s `CHARON_TOOLCHAIN_IS_IN_PATH`, `CHARON_MIRI_SYSROOTS`, and the pinned nightly's `PATH`). Offer the patches upstream, but do not wait on them.
- **The `dalek` pair.** `admin/prove dalek` runs a second Charon and Aeneas, Beneficial AI Foundation's pinned release (`aeneas-dalek-release`, linked to its own nightly), through `$DALEK_AENEAS`, and rejects any other Aeneas revision. Build and publish a Windows tarball for it the same way.
- **Charon's sysroots.** `charon-sysroots` builds the standard library's MIR for each target `admin/prove` translates with `cargo miri setup --target=<triple>`. Do the same on the Windows host for the Linux triples (and `armv7a-none-eabi`), cached under `~/.cache/rind/`.
- **Lean.** Install Lean through `elan`, which `proofs/lean-toolchain` pins and which supports Windows, and confirm Lake's Mathlib cache works there.
- **The rest of the `prove` shell.** The run also uses `python3` (not the Microsoft Store stub), `flock` (`hold`), llvm-tools, and the Linux Rust targets (`rind_isa`'s `build_asm`). Provision each in the documented Windows setup, or replace it where a portable form is smaller than installing it.
- **The `ledger` check.** `just check` selects `admin/ledger check` for Lean, `AUDIT.md`, `admin/prove`, and `rind/src/low/{aarch64,x86_64}/` changes, and it fails on Windows. First it reads with the locale's encoding, which on cp1252 fails on the `.lean` files' UTF-8 (such as `⁻`): export `PYTHONUTF8=1` once in `sh/dispatch.sh` rather than add per-call `encoding=` edits such as [kixel-ai/rind#1707](https://github.com/kixel-ai/rind/pull/1707)'s. Then it executes sibling scripts directly (`admin/proof-quotes`, `admin/prove`), which native CPython cannot: run them through `sys.executable` or `bash`, as `admin/apple-bytes` does. The same check runs `admin/lean-translations-test`, which needs to invoke `admin/lean-translations` through `sys.executable`. [kixel-ai/rind#1664](https://github.com/kixel-ai/rind/pull/1664)
- **`admin/prove` itself.** It is bash and assumes Linux or macOS in a few places: the `/proc/cpuinfo` and `uname -sm` AVX2 check that fills `skipped` (a partial run fails, so Windows must run the intrinsic vectors, not skip them), `has_cpu`'s `/proc/cpuinfo` greps (else AVX-512 vectors are silently skipped on an AVX-512 CPU), the `triple` helper and the `rustc` host's `lib/rustlib/<host>/bin` path, POSIX path handling for Charon's arguments, and GNU `sed -i`, `realpath -e`, and `sha256sum`, which Git for Windows's bash provides. `admin/simd-vectors.rs` already detects features with `is_x86_feature_detected!`. Change each assumption to detect the capability rather than the OS, and fail loud when the host cannot run something.
- **The result key.** `result_key` hashes the nix dev shell's derivation (`nix eval`), which a nix-free host cannot compute and whose Linux value it must not borrow, since CI skips verification on a key main saved. On Windows, hash the pinned tool hashes and versions it actually runs instead, so a Windows run prints a key of its own and never one a Linux run saved.
- **Byte-identical output.** Line endings and path separators must not reach a translation. `Funs.lean` and `Types.lean` are not committed, so translate one commit on Windows with the translation cache bypassed, fetch the Linux translation of the same commit from the artifact cache (never by SSH or a new Linux run from here), and compare them byte for byte; fail the check if they differ. A Charon or Aeneas that disagrees byte for byte (Charon already orders one map differently on macOS) means rethinking this Goal before any script work.

Order: the Charon and Aeneas builds, including `dalek`'s, with the byte comparison on one family first, then the script's portability, then the full `admin/prove lean` run. Finish by documenting the Windows setup in `proofs/README.md` and `CONTRIBUTING.md`, deleting the `## Hosts` sections the maintainer's note names, and running `quest check`.

## Hosts

- windows - this quest's checks run only on a native Windows host

## Related

- [ReuseCache has a quote-checked hand model](/quest/m1/tls-pq-proofs/reuse-cache-model.md) - its `## Hosts` (linux, macos) comes off when this lands
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - [kixel-ai/rind#1448](https://github.com/kixel-ai/rind/pull/1448) adds the same restriction, which comes off when this lands
- [ML-DSA's proofs hold without loop bounds](/quest/m1/tls-pq-proofs/mldsa-loops.md) - its `## Hosts` (linux, macos) comes off when this lands
- [Add --fast Lean proof driver](/quest/m0/nightly-green/prove-lean-time-limit.md) - the Lean driver and translation caches this port reuses
