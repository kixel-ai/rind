# [XL] A native Windows host runs the Lean proof chain

## Goal

`admin/prove lean`, rind's Charon, Aeneas, and Lean chain, passes on a native Windows x86_64 host with AVX2, with no WSL, nix, or SSH to another host. It translates the same Rust to the same `Funs.lean` and `Types.lean` as Linux (byte-identical, since `~/.cache/rind/` and the artifact cache share translations between hosts), builds every `Rind.*` module, and prints the same `admin/prove key lean` key. Proof quests can then run on a Windows agent host, which more than doubles the hosts the proof backlog can use at once.

Non-goals: `admin/prove hol-light`, `cosim`, `vg`, and `bytes` on Windows (HOL Light, qemu, and the Vale toolchain are separate ports); running hosted CI on Windows.

## Plan

Why (maintainer, 2026-12-09, on [kixel-ai/rind#1722](https://github.com/kixel-ai/rind/pull/1722#issuecomment-7569770333)): a Windows session claimed [reuse-cache-model](/quest/m1/tls-pq-proofs/reuse-cache-model.md), could not build its Lean refactor, and released it. The Windows rule forbids routing such checks over SSH, so the checks get fixed to run here. That quest's `## Hosts` restriction is a stopgap until this lands, and so is the one [kixel-ai/rind#1448](https://github.com/kixel-ai/rind/pull/1448) adds to [hypothesis-witnesses](/quest/m4/verified/hypothesis-witnesses.md) for the same reason: delete both when this lands.

What Windows lacks today (the `prove` shell in `flake.nix` supplies each on Linux and macOS):

- **Charon and Aeneas.** `flake.nix` pins Aeneas's nightly release, which ships only `linux-x86_64`, `linux-aarch64`, and `macos-aarch64` tarballs. Build Charon (a Rust driver linked to the pinned nightly's `rustc-dev`, `windows-msvc` host) and Aeneas (OCaml) from the pinned revisions that `proofs/lakefile.toml` names, in a fork under kixel-ai, and publish a `windows-x86_64` tarball beside upstream's as a release asset. Pin it by hash next to `aeneas-tarball` so `admin/prove` fetches it, with no build on the user's host. Offer the patches upstream, but do not wait on them.
- **Charon's sysroots.** `charon-sysroots` builds the standard library's MIR for each target `admin/prove` translates with `cargo miri setup --target=<triple>`. Do the same on the Windows host for the Linux triples (and `armv7a-none-eabi`), cached under `~/.cache/rind/`.
- **Lean.** Install Lean through `elan`, which `proofs/lean-toolchain` pins and which supports Windows, and confirm Lake's Mathlib cache works there.
- **`admin/prove` itself.** It is bash and assumes Linux or macOS in a few places: `/proc/cpuinfo` and `uname -sm` for the AVX2 check (`admin/prove`'s `skipped` list, which fails a partial run, so Windows must run the intrinsic vectors, not skip them), `admin/simd-vectors.rs`'s CPU detection, the `triple` helper and the `rustc` host's `lib/rustlib/<host>/bin` path, POSIX path handling for Charon's arguments, and GNU `sed -i`, `realpath -e`, and `sha256sum`, which Git for Windows's bash provides. Change each so it detects the capability rather than the OS, and fail loud when the host cannot run something.
- **Hash-identical output.** Line endings and path separators must not reach a translation or a key. Run `admin/prove key lean` and compare translations on Windows and Linux, and fail the check if they differ.

Order: Charon and Aeneas builds, then the script's portability, then the full `admin/prove lean` run, then a check that the committed `Funs.lean`s equal the Windows translation. Finish by documenting the Windows setup in `proofs/README.md` and `CONTRIBUTING.md`, deleting the `## Hosts` sections the maintainer's note names, and running `quest check`.

## Hosts

- windows - this quest's checks run only on a native Windows host

## Related

- [ReuseCache has a quote-checked hand model](/quest/m1/tls-pq-proofs/reuse-cache-model.md) - its `## Hosts` (linux, macos) comes off when this lands
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - [kixel-ai/rind#1448](https://github.com/kixel-ai/rind/pull/1448) adds the same restriction, which comes off when this lands
- [Add --fast Lean proof driver](/quest/m0/nightly-green/prove-lean-time-limit.md) - the Lean driver and translation caches this port reuses
