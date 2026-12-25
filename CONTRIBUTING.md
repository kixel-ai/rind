# Getting oriented

[docs/architecture.md](docs/architecture.md) covers the API and the layering,
[docs/platforms.md](docs/platforms.md) the CPU requirements,
[ALGORITHMS.md](ALGORITHMS.md) whose code runs on each path,
[Building and testing](#building-and-testing) the tests, and
[docs/audit/overview.md](docs/audit/overview.md#checks-and-their-limits) what each check establishes and its limits.
Agents should also read [AGENTS.md](AGENTS.md) and the instructions nested
under the files they change.

# Building and testing

`thirdparty/vectors` holds the aws-lc, BoringSSL, Wycheproof, CAVP, and CCTV
vector files the tests read, which `admin/sync-vectors` copies from the
revisions it pins, so a plain clone runs every test. `SLOW_TESTS=1` adds
the large sets, such as CCTV's million ML-KEM vectors, which the nightly
`build` workflow runs on every CPU tier.

`cargo bench` runs each benchmark once, as a check. The benchmarks are
[swole](https://github.com/kixel-ai/swole) `#[bench]` functions, and the swole
that `flake.nix` pins times them. From the dev shell, time a change's
benchmarks paired with main's, on any host:
```shell
nix run .#swole -- bench main -- -p rind-bench --bench sha2
```

On x86_64 Linux, count a change's instructions against main's under SwoleSim, as the weekly bench does ([Scheduled workflows](#scheduled-workflows) says what it counts):
```shell
sh/subshell.sh bench -- swole sim main -- -p rind-bench --bench sha2
```

For paired `bench` and `sim` runs, both checkouts must use the harness version
that matches the runner. If the pins differ, run `bench` in each checkout with
its own `nix run .#swole -- bench -- -p rind-bench --bench sha2`. For instruction
counts, run `sim` in each checkout with its own
`sh/subshell.sh bench -- swole sim -- -p rind-bench --bench sha2`.
Compare instruction counts only when their series labels match.

[docs/benchmarks.md](docs/benchmarks.md#updating-this-report) says how to refresh the benchmark report.

The local gate and self-hosted merge queue use [Quest](https://github.com/kixel-ai/quest/blob/main/SETUP.md)
from the host PATH. To match the locked version used by GitHub-hosted checks,
install `jq` on the host and run this before entering `nix develop` or direnv:

```shell
rev=$(jq -er '.nodes[.nodes.root.inputs.quest].locked.rev' flake.lock) &&
  test -n "$rev" &&
  nix shell "github:kixel-ai/quest/$rev"
```

[Nix](https://nixos.org) provides the rest of the toolchain.
`sh/subshell.sh <shell> -- <command>` runs a command in one of
`flake.nix`'s named shells: through `dev-shell-exec`, which caches the shell
per checkout, where the maintainers' hosts have it, and as
`nix develop .#<shell> --command <command>` otherwise. Neither collects
garbage: freeing the Nix store is the host operator's job, which the
maintainers' hosts leave to one collector under disk pressure. `just check` is the
local loop over what the branch changed: it
checks formatting (`just fix` applies it), builds the tests of the changed
crates and their dependents in one pass with clippy as the compiler wrapper,
runs them, and runs the repository lints that take a second.
Private tests live in `rind`. Public-API tests and differential oracles live
in the unpublished `rind-tests`, with public unit tests under `it::unit`.
`just check` selects the affected primitive families across both packages
for a change to `rind/src/{low,mid,high}/`, by the map in `admin/test-scope.toml`.
An unmapped file runs both suites in full. Private changes skip downstream
adapters. The dedicated `abi-check` task runs `rind`'s tests through assembly
trampolines on supported hosts (`sh/abi-check.sh --lib`), and the nightly
`abi-check-extended` both suites. An assembly call needs a test in `rind` that
reaches it. A test added to
`rind-tests/tests/`, or a primitive's new file, needs its entry there, which `just
check` checks. `just check` runs three modules at a time (`sh/dispatch.sh`
lists the `CHECK_*` variables that change that).
`just ci` runs the pre-PR gate over the same diff: the tasks in
[`quest.toml`](quest.toml) the diff reaches, through `quest test` (`sh/ci.sh`).
Its `pr` tier is the merge queue's set, which tests every crate the diff
changes and every dependent; `just ci` adds the Rust targets' other builds and
the docs (`rs-extended`), the site, and the semver marks. Quest keeps each
passing task's result on this host, keyed on what it reads, so a rerun on
unchanged inputs, such as the pre-push hook's after a `just ci`, takes
seconds. `just ci --all` runs every task over the whole tree with no reuse,
the cross, MSRV, wasm, no-std, adapter-API, constant-time, module-graph,
patch, and `admin/build-cost` fixture tasks among them. The
nightly run selects the same matrix and reuses public Quest passes, as does
the queue. Both Rust suites key passes on the host's CPU features. `CHECK_MODULES=cross just ci` runs one task over the
diff. The
scheduled workflows' tools are in [Running the tools](#running-the-tools),
including scoped Lean builds for proof development.

Both build their tests under the `test-fast` profile in `Cargo.toml`, a lightly
optimized dev build with assertions and overflow checks on, since the slowest
tests run minutes at `opt-level = 0`. For a bare test run, pass it as
`cargo nextest run --cargo-profile test-fast`; `admin/ctgrind` and the other
dev builds stay unoptimized.

Run Rust tests with `cargo nextest run`, never plain `cargo test`:
`.config/nextest.toml` ends a test that runs past its profile's hang bound,
about twice the slowest healthy test, so a deadlock fails the run instead of
holding it until the job's timeout. nextest runs no doc tests, so from the workspace
root run those with the same per-executable deadline as `rs-extended`:

```bash
MBX_SCHEDULER_TESTS=0 CARGO_ENCODED_RUSTDOCFLAGS=$'--test-runtool\x1f'"$PWD/sh/doctest.sh" cargo test --doc --profile test-fast
```

Each crate's integration test files are modules of one binary,
`tests/it/main.rs`, since every test binary compiles and links the crate's
dependencies again. A file keeps a `tests/NAME.rs` binary of its own when it
is its crate's only one, or when it cannot share a process with the others:
it installs a `#[global_allocator]` or a process-wide default, forks while no
other test may run, or changes a library's global state. An adapter's constant-time checks are `tests/it`'s
`ctgrind` module, whose marks are no-ops outside valgrind; `admin/ctgrind`
runs that module alone.

`cargo vet --locked` fails when the published rind crate's dependencies gain
a crate or version no audit covers, as [SECURITY.md](SECURITY.md#supply-chain)
describes. Plain `cargo vet` first fetches the imported audits and the
publishers of new versions into `supply-chain/imports.lock`, which may cover
it: a release by a publisher `supply-chain/audits.toml` trusts passes once
recorded, and `cargo vet trust` renews a trust whose `end` date has passed.
Otherwise review its code with `cargo vet diff` or `cargo vet inspect` and
record the review with `cargo vet certify`. A new exemption needs the
maintainer's approval.

## Running the tools

- **Cross and feature matrices**: `just armv7` builds, lints, and tests ARMv7
  tiers (crypto extension, NEON, and no-NEON, natively on AArch32-capable arm64
  or under qemu); `just qemu <shell>` tests `s390x` or `riscv64`; `just portable`
  tests the forced portable backend; `just wasm` tests `wasm32-wasip2` and the
  adapters on `wasm32-unknown-unknown`; `just powerset` runs clippy over Cargo
  feature combinations; `just miri [TARGET]` runs portable tests under Miri
  (`x86_64`, `s390x`, `i686`); `sh/subshell.sh kani -- sh/kani.sh` runs the
  bounded Kani panic-freedom harnesses on x86_64 Linux.
- **Constant time**: `sh/subshell.sh ctgrind -- admin/ctgrind` runs unit and
  adapter constant-time checks under Valgrind; `sh/subshell.sh sde -- admin/ct-sde`
  and `sh/subshell.sh ct-qemu -- admin/ct-qemu` (plus `ct-qemu-aarch64` and
  `ct-qemu-loongarch64`) compare two-secret traces for code Valgrind cannot run;
  `sh/subshell.sh binsec -- admin/ct-binsec [--exact] [test]` checks
  `ct_binsec_*` regions symbolically (`--check`, paired with
  `admin/check-vg-traces` in `just ci`, checks VG contracts and trace coverage).
  `sh/subshell.sh ct-vartime -- admin/ct-vartime` scans release builds across
  supported Linux targets and `thumbv6m-none-eabi` (including `+kernels`,
  `+mul16`, and `+branch` rows) for variable-time instructions, and
  `nix develop .#esp32s3 --command admin/esp32s3-poly1305` scans ESP32-S3's
  26-bit Poly1305. `sh/subshell.sh timing -- admin/timing marvin` runs the
  Marvin RSA-OAEP timing test on quiet hardware.
- **Proofs**: `just prove [ARGS]` runs `sh/subshell.sh prove -- admin/prove`
  under `quest gate` (do not double-gate it). On x86_64 Linux with AVX2 it runs
  HOL Light, `admin/prove bytes`, and Lean; aarch64 macOS and native x86_64
  Windows run `admin/prove lean` only (omitting Linux-only LRAT checks and, on
  macOS, AVX2 intrinsic vectors). On a PR, run `just prove lean --changed` to
  check changed Lean modules, their importers, and `benchmarks/lean-proofs.json`;
  `admin/prove lean <Module>...` builds selected modules, and
  `admin/prove lean --replay <Module>...` replays a module's import closure and
  LRAT certificates. Local Lean runs coordinate memory-capped slots across
  checkouts (`admin/memory-budget --lean-slot`) and cache per-module verdicts
  under `${XDG_CACHE_HOME:-$HOME/.cache}/rind/verdicts` (`--no-verdict-cache`
  forces a cold replay).
- **Lean spec fuzzing**: build `spec-server` and `model-check` in
  `nix develop .#prove` (`admin/prove spec-server`, `admin/prove model-check`),
  then run `cargo +nightly fuzz run --fuzz-dir admin/spec-fuzz lean_oracle` with
  `SPEC_FUZZ_SERVER` and `SPEC_FUZZ_MODELS` pointing to the built binaries.

## Scheduled workflows

- **`nightly.yml`** runs the daily release-gating suites on `main` (`build`,
  `check`, `kani`, `lints`, `regenerate`, `sanitizers`, and `prove` in
  `mode: push`, plus non-gating `coverage`), skipping suites already green at
  that head. `check` runs `quest test --tier nightly --all`.
- **`weekly.yml`** runs the longer suites (`fuzz`, `ctgrind`, `bench`, `miri`,
  `timing`, `x86-cpu`, `esp32s3-poly1305`, `spec-fuzz`, and full uncached
  `prove` on Sunday). `nanoda.yml`, `nix-cache.yml`, and `scorecard.yml` keep
  their own schedules.
- **On-demand dispatches**: each suite runs via
  `gh workflow run <name>.yml --ref <branch>`. Scope dispatches to what a
  change reaches: `bench` takes `-f benches='...'` (its `instructions` job
  counts instructions deterministically under SwoleSim, hiding AVX-512/RDRAND),
  `ctgrind` takes `-f jobs='...'` (`sh/select-jobs.sh`), `fuzz` takes
  `-f targets='...'`, and `prove` takes `-f jobs='...'` (branches only).
  `alert.yml` reports failed or timed-out scheduled runs.

## Benchmark proof marks

Pin the fully qualified Lean theorems for each Rind claim in
`benchmarks/verified.toml`, including target-specific copies. Roots always refer to the current tree, even for historical links.

Lean's kernel checks every proof, so `admin/lean_dependencies.py` reviews only
what it cannot. A ✓ needs all three:

- No unaudited axiom anywhere under the theorem, its proof included.
- No unaudited definition under a statement: the theorem's own, or that of any
  axiom its proof uses. Everything those definitions unfold to counts, and what
  only a proof mentions does not.
- No open assumption. A hypothesis that claims something of the code, such as a
  routine's contract, needs a theorem in the same entry that proves it outright.
  One about data, such as a well-formed key, needs one that establishes it, and
  may name anything the theorem's conclusion runs no code on. A condition inside
  a contract that a theorem concludes needs another that uses the contract.
  Only two lists in `admin/lean_foundations.py` are taken as given:
  `ENVIRONMENT`, the checks every call passes, and `INPUT_PRECONDITIONS`, the
  limits an API documents for its caller.

Review a module that defines what a statement rests on before adding it to
`admin/lean-reviewed`, which refuses any other, and list a Rind-authored spec's
definitions in `SPECS_AWAITING_GROUNDING` until a proof shows it equal to an
audited spec. Unknown sources block a ✓. Each line lists a module prefix
followed by individual module names. Axioms require separate review, and a ✓ the
[maintainer's signatures](#signed-foundations) too.

Two more lists there classify what else a reviewed module defines.
`COMPUTING_HAND_MODELS` holds each hand model that computes on data, which always
blocks a ✓, and `TRUSTED_API_POLICIES` each choice of which inputs an API accepts,
with the source and version of every limit. Routine contracts, and wrappers that
only pick a function, pass arguments, map errors or retry with fresh randomness,
go in none. Name a definition once, in the committed module that holds it: each
list covers the copies `admin/prove` makes for other targets, and a full replay
fails where a copy lacks a listed definition. If the copy renames it, add the rule
to `COPY_RENAMES`; if it drops its section, record that in `OMITTED_FROM_COPIES`.

Stage any tracked file deletions before refreshing evidence so the Git index
no longer lists the removed inputs. `just ci` checks the structure, checksum,
exact pinned theorem root set, and `✓` vs. `assumed` mark consistency of
`benchmarks/lean-proofs.json` without requiring a whole-tree `input_digest`
match, so ordinary Rust, proof, and script PRs do not need a local full
`admin/prove lean` run.

Before `admin/bench-report render --from` or `--strict-lean`, run
`admin/bench-report refresh-lean` with an authenticated `gh`. It downloads
the newest available Lean summary from a passing `prove.yml` run on upstream
`main` and checks the checksum, theorem roots, marks and input digest against
this checkout before replacing `benchmarks/lean-proofs.json`. Rendering
itself stays offline.

PRs run `just prove lean --changed`, which also checks
`benchmarks/lean-proofs.json`. Where a diff can change a verdict, it audits all
that a full run does and classifies every pinned theorem with the same code, so a
new, removed or renamed theorem needs no more. If a verdict differs, it fails
after the proofs have run and:

- lists the theorems, with what each loses and gains;
- says which changes need the maintainer: a mark, an assumption, a theorem's
  name, or blockers going to none or from none;
- keeps the dependency graphs that the commands below read;
- writes `.tmp/prove/changed-replay/lean-proofs.json`. Review it, copy it into
  `benchmarks/`, run `admin/bench-report render` and commit the updated files.

A verdict the diff cannot have changed was stale before it. The run lists it apart
and does not fail for it, but the file corrects it too. A diff that sets a ✓ the
verdicts do not bear out fails as well. Each theorem lists every
blocker (a module, or `module:name` for a listed spec or computing hand model)
and every assumption with the theorems that discharge it.
`python3 admin/lean_dependencies.py --reach .tmp/prove/changed-replay/dependencies <theorem>`
prints the path to each blocker, and `docs/benchmarks.md` ranks them by the rows
they hold back. Partial coverage still limits the mark.

Where a merge leaves `benchmarks/lean-proofs.json` in conflict,
`python3 admin/lean_dependencies.py --merge` takes each theorem from the side that
changed it and writes the digests, or names the theorems both sides changed. Then
check the merge with `just prove lean --changed`, since either side can change
what the other's theorems rest on.

Main's nightly run still decides. It checks what the scoped run leaves, fails where
a verdict differs, and uploads the right summary as `lean-proofs`. Only a change to
`proofs/lean-toolchain`, or to a package other than Kraken in
`proofs/lake-manifest.json`, or a strict render past the last artifact needs
`just prove lean`, which writes `.tmp/prove/kernel-replay/lean-proofs.json`. That
alone updates `inputs`, the digest of what the last full run read.
For Rust edits that leave translations unchanged, run
`PROVE_REFRESH_SUMMARY=1 just prove lean`
in the checkout of a previous complete replay to refresh `inputs` strictly.
This compares normalized translations and every saved dependency graph before
reusing that replay. A mismatch requires the full command above. Keep inputs
unchanged during either run.

A ✓ that reaches an upstream HOL Light theorem also needs a record of
`admin/prove hol-light` running its proof in `benchmarks/hol-replays.json`,
which `admin/bench-report` names the command for
([how it works](proofs/docs/hol-light.md#replayed-upstream-proofs)).

## Signed foundations

A ✓ still trusts some Lean that rind wrote: upstream theorems restated as axioms,
upstream specs rewritten in Lean, models of Rust's `core`, and dispatch shims.
The maintainer reads each one and signs it in `HUMAN_REVIEWED_FOUNDATIONS` in
`admin/lean_foundations.py`, which defines the eight categories. `admin/ledger`
and `admin/bench-report` refuse a ✓ without them.

- **What needs one:** every declaration that a ✓ theorem's statement, or an axiom
  its proof uses, rests on. Exempt are the libraries Lake pins, SymCrypt's
  vendored specs, pinned by file digest, and Aeneas's translations, which are the
  code being proven. So is an `opaque` stand-in for a function or type they leave
  out, while it claims nothing: the replay must find that Aeneas, in the same run,
  gives it exactly that type, with no definition of rind's in it or in its value.
- **What it covers:** a SHA-256 of the declaration and all it leads to, such as a
  helper's body, an inductive type's constructors, or, for an upstream theorem's
  axiom, its manifest entry or quote and the Rust and assembly it speaks for.
  Changing any of it voids the signature. Other comments, variable names and
  proofs are free to change. So a side proof Lean makes counts by what it states,
  and a function it makes of a `match` by what that does, not by the number in
  its name. One signature covers every target's identical copy of
  a definition, but never another target's axiom.
- **When it may land:** at any time, even before a ✓ needs it. `just ci` refuses
  one unless `benchmarks/lean-proofs.json` holds that declaration with that
  digest, which `just prove lean --changed` finds and writes there, with all
  under it.
- **When an edit voids it:** at once, in `just ci`, if the edit is to the text of a
  signed declaration or one under it, or to its Rust. A change to its meaning from
  outside those, such as an `open` above it, fails `just prove lean --changed`.
- **What it cannot cover:** `Rind.Der`, ISA models, vendored LLM-generated code,
  hand models that compute on data, or more lines than its category allows. Those
  need a proof against an audited source. The one exception is a `core-or-shim`
  signature on a declaration in `Rind.Der.FunsExternal` that states no DER rule: an
  `opaque` stand-in for an encoder, an encoded length or a `Debug` impl, or the
  shims `low::ct::into_public` and `low::ct::is_zero`.
- **What to compare it with:** `admin/foundation-sources.toml` names each one's
  source: a link to upstream at a full commit, the Rust it restates, or a
  standard's section. No proof or digest reads that file, so editing it voids
  nothing. `admin/ledger check` refuses a source that names nothing, one for a
  declaration that is gone, and a foundation of a signed ✓ that has none.
- **Quoted theorems:** a `quoted-upstream-axiom` signature covers only an axiom that
  `admin/proof-quotes list` names, whose quote of fiat-crypto, Vale, SAW or NSym
  `admin/prove quotes` checks. It must link the upstream theorem at a full commit.

`just foundations` lists what is left to sign under today's ✓s, each beside its
source, in the order that finishes whole entries soonest
([for the maintainer](quest/m1/foundations/maintainer-review-current-checkmarks.md)).

To add a ✓, set its entry's status to full and run `just prove lean --changed`. Then
`python3 admin/lean_dependencies.py --foundations .tmp/prove/changed-replay/dependencies`
prints each foundation's digest and size and whether it is signed, and `--json`
its text. Read each against its source and add it to
`admin/foundation-sources.toml`, or `unknown: <why>` if you can't confirm one.
Leave the entry `assumed` until the maintainer signs them all. Agents prepare the
list, but never sign, edit or re-hash an entry on their own judgment.

`.github/CODEOWNERS` lists the files that can change a mark or these rules, all
owned by `@kixelated`. GitHub lets nobody approve their own pull request, so a
bot account opens each one that edits them. The maintainer approves it, and
the merge queue's App gets no bypass. `main`'s ruleset does not require that
approval [yet](quest/m1/foundations/maintainer-review-current-checkmarks.md), so
until then ask for it before queueing one.

The theorems in `AWAITING_HUMAN_REVIEW` had their ✓ before this rule and keep it
until signed. Only remove from that list.

## Windows

The Lean proofs' chain, `admin/prove lean`, runs on a native Windows x86_64
host with AVX2, without nix or WSL, given:

- [Git for Windows](https://gitforwindows.org/), whose bash runs rind's
  scripts with its `perl`, `curl`, and GNU tools. `.gitattributes` checks
  every file out with the `\n` line ends those scripts need, whatever
  `core.autocrlf` says; a checkout made with `\r\n` before that rule keeps
  them until checked out again, by committing any edits and running
  `git rm -rq --cached . && git reset -q --hard`;
- [rustup](https://rustup.rs/), with the `x86_64-pc-windows-msvc` host and
  Visual Studio's C++ Build Tools, which link build scripts and the vector
  programs;
- [elan](https://github.com/leanprover/elan), which installs the Lean
  `proofs/lean-toolchain` pins;
- Python 3.11 or later as `python3` or `python` on `PATH`, such as
  python.org's, rather than the Microsoft Store's stub.

In Git for Windows' bash, `admin/prove lean` runs itself through
`admin/windows-shell`, which on first use installs the rest, the toolchains
through rustup and Charon and Aeneas under `~/.cache/rind/`, as
[Running the tools](#running-the-tools) describes.
It names the `bv_decide` certificate check as not run, since `flake.nix`
builds its checker, cake_lpr, only for Linux, and exits nonzero after
everything else passes.
`admin/windows-shell <command>` runs any other command with the same tools,
such as `cd proofs && ../admin/windows-shell lake build`, or, with
[just](https://github.com/casey/just) installed,
`ALLOW_HOST_TOOLCHAIN=1 admin/windows-shell just check`, whose Python needs
its `python3`.

# Commits

PRs land on `main` as squash commits, so the PR title becomes the commit subject in `git log`; the body keeps the PR's commit messages and co-author trailers, not the PR description.

- Use conventional-commit subjects (`feat(rustls): ...`, `fix: ...`, `chore: ...`, `docs: ...`)
- Never commit binaries or build artifacts.

# PRs

Keep the body short and structured, not narrated.
Have at least these sections:

- **Problem**: a summary of the problem and why this PR is needed.
- **Approach**: a summary of the approach taken to solve the problem.
- **Impact**: a bullet point for every public API change made. A breaking one says how to migrate, and the PR title marks it with `!` (`feat!: ...`).
- **Alternatives**: any alternative approaches considered.
- **Follow-ups**: any issues encountered or quests created.

For PRs you write, run `just check` before every push and `just ci` before opening a PR, marking it ready, or pushing to a ready PR. CI runs no checks on pull requests. The queue and `just release-check` cover release-plz's release PR.

For Dependabot PRs, inspect the lockfile diff and confirm the PR leaves the review tools and their configuration untouched. Run `sh/cooldown.sh <base>` and `cargo vet --locked` on the PR's head for local review. Run `just ci` only in the merge queue or in a disposable VM or container with a clean home, no tokens, and no SSH agent. Dependency updates can run new build scripts and tests.
Compare `just ci-select <base>` with `CHECK_QUEUE=1 just ci-select <base>` to see which applicable checks the queue omits (`rs-extended`, `semver`, and `site` are the only ones it can). If any are omitted, run `just ci <base>` in the disposable runner before picking the PR.

Never run an outside contributor's PR (its author lacks write access) on your own host: its `justfile`, build scripts, and tests run with your credentials. Its first run is the merge queue's, after the maintainer has read it and picked it. To test trusted code on another platform, such as macOS, run the checks on a host that has it over SSH.

`nightly.yml` and `weekly.yml` run the suites that [Scheduled workflows](#scheduled-workflows) lists. Each suite is a workflow of its own, which also runs on demand with `gh workflow run <name> --ref <branch>`, a `bench` or `ctgrind` dispatch naming only what the change reaches. None of them runs on a pull request: dispatch the ones your change reaches on your branch before review. `prove` checks everything every Sunday at 18:00 UTC, and every night whatever main has not passed on the same inputs. It checks a push to main only when it lands a release PR; a PR checks the Lean proofs it affects with `just prove lean --changed`. Fix a failed night before other proof work. Its proofs gate no merge: a failure on main alerts, and a release waits for them (see [Releases](#releases)). One quick check does: where a change moves the machine code of rind's release drops, `just ci` and the queue fail until [`just prove drop-listings`](proofs/docs/release-rust.md#after-a-change-to-the-drop-code) updates the proofs' copy of it.
PRs land on `main` through Kixel Quest's queue (`quest-queue/main/candidate`), as squash commits.
Queue the reviewed head with `quest merge <pr> --land <sha>` (`/quest-merge` does this).
Pull requests run no CI stub: `queue.yml` runs only on pushes to the protected `quest-queue/main/candidate` branch (leaving `quest-queue/stable/candidate` untouched). The candidate build runs `just ci` against `main` on the self-hosted runner, reporting `Queue build / Build`.
It runs `quest.toml`'s `pr` tier with no pass reused from an earlier job on the runner's disk (`CHECK_QUEUE` in `sh/ci.sh`), and records its passes in Quest's remote task cache for `check.yml`'s nightly run: the host's Rust tests of every crate the candidate changes and their dependents, and the quick repository lints. Changes under `admin/wasm-fixture/` also lint the fixture and published adapters for `wasm32-unknown-unknown`, where the fixture's dependencies are enabled (`wasm-fixture`). A change to the ESP32-S3's 26-bit Poly1305 (`rind/src/low/generic/poly1305_32.rs` and the helpers it inlines) or its scan (`admin/esp32s3-poly1305`) also runs the scan on both ESP32-S3 targets (`esp32s3-poly1305`), in `nix develop .#esp32s3`, whose esp toolchain `flake.nix` pins by hash. The rest of `rs` (`rs-extended`: the other targets' builds, rind's feature sets, the doc tests, and the docs) and the slower nightly tasks run locally in `just ci` before the PR and again in `check.yml`'s nightly run, where a break two PRs make only together shows and alerts. The remaining checks, including the Intel SDE models, `regenerate`, and `prove`, run on schedule.
Beside it, `Queue build / Build aarch64 Linux` runs the candidate's tests natively on aarch64, on the `public-linux-arm64` runner (`azure-arm`'s `kx-arm64` slot, which kixel-ai's dotfiles sets up); `main`'s ruleset requires its context too, so it fails the candidate as `Build` does.
These builds live in `.github/workflows/queue-build.yml`, which `queue.yml` calls from `main`, so a PR's edit to it runs only after the PR lands.
A PR the queue drops for a failed build or a conflict gets a Codex fixer, which requeues it or hands it back with a diagnosis.
The admin bypass of `main`'s ruleset is for emergencies.

# AI

AI-assisted issues, pull requests, reviews, and comments are welcome.
Prefer a quest for work needing durable scope or coordination.

# Vulnerabilities

Report a vulnerability privately, as [SECURITY.md](SECURITY.md) says, never in
an issue, pull request, or quest.

# Reviews

The maintainer reviews the full release batch before approving a release-plz
PR, including the version of each crate set by hand. See
[Releases](#releases).

# Upstream

rind began as a fork of [ctz/graviola](https://github.com/ctz/graviola) and no longer tracks it: graviola's changes are not merged in, and rind is reshaped freely.
Report bugs in graviola or any other upstream rind imports, depends on, or works around as you find them, with the maintainer's OK on the text where [AGENTS.md](AGENTS.md#development) asks for it, and link each report from its `UPSTREAM.md` entry where it has one; never block on the fix.
Report a vulnerability privately, through the upstream's security policy, and link it from `UPSTREAM.md` only once it is public.
Each `Written for Graviola by ...` header is attribution; keep it on files that carry one.
When copying code under narrower terms, put the upstream copyright notice and
SPDX expression on each copy, including proof files that embed its instructions.
Add the paths to [the license manifest](admin/upstream-licenses.toml) and put
the same notices in any generator that writes them. `just check` and `just ci`
check those declarations.

When rind needs an upstream changed, by its own fix or an unmerged upstream pull request, it patches its own fork: it forks that upstream and vendors the fork's whole tree in this repository, in place of a submodule, and takes upstream's later commits by merging them into it.
Never vendor an upstream file unchanged from an older base, or only the changed files over a pinned upstream: the first reverts every later upstream commit to that file, and the second silently shadows them.
[UPSTREAM.md](UPSTREAM.md#forks) names each fork and where its list of rind's changes lives, so they can be offered upstream.
A tool rind only runs or builds, never compiling it into what it ships, is the exception: its fork lives in its own kixel-ai repository, one commit per change on a `rind/<base>` branch, and `flake.nix` pins it by hash, either that branch's head revision, as for nanoda, or the release binaries the fork publishes, as for Charon and Aeneas on Windows.

[UPSTREAM.md](UPSTREAM.md) lists every workaround for a bug or gap in a tool or dependency rind doesn't own.
A PR that adds such a workaround adds its entry there and names the entry in the workaround's comment; a PR that drops one removes it from its entry, and deletes the entry once it lists no workaround.

# Releases

`just ci` runs `sh/semver.sh` over each published crate a PR changes ([docs/stability.md](docs/stability.md#checked-before-every-release)): a breaking change to `rind` needs `!` in the PR title, and an adapter's needs `!` with the adapter's name as the scope, as in `fix(rind-ring)!:`, or a move to its upstream's next breaking release.
A PR with any `!` also sets the next version of every adapter it changes by hand (its next patch, or its upstream's next breaking release), even when the adapter only follows a rind rename; a version already newer than the adapter's latest release tag stands.

`release-pr.yml` has release-plz open or refresh a release PR from `main` once a day, and publishing happens only when that PR merges. To refresh it sooner, run `gh workflow run release-pr.yml --ref main`.
release-plz manages crate versions, with the manual bumps described below.
Correct a release's notes on `main`, never with a commit on the release PR's branch: release-plz force-pushes a PR it alone wrote, but closes one carrying a commit of anyone else's and opens a new PR without it, which happens on each refresh after `main` changes a crate, so every correction would be pushed again and `just release-check` rerun.
Release-plz regenerates the notes from commit titles on every run, so a correction is input to that: a pattern in `.release-plz.toml`'s `[changelog]` that rewrites an entry's title (release-plz runs each twice, so a pattern must not match its own output), a `commit_parsers` entry that skips one, or a migration note in its `body` template, keyed on the crate and version. Setting any of those keys replaces release-plz's default for it, so restate the default's own entries beside the correction.
Delete an entry once its release ships.
It creates a GitHub Release for each tag it pushes, with its changelog entry as the body, and only rind's marked latest.
If creating one fails, the release job stops there and alerts, leaving later crates undone. Rerun the failed `Release` run, which finishes them but skips the tag already pushed, then create that tag's Release by hand with `gh release create <tag> --verify-tag --latest=false --title <tag> --notes-file <its CHANGELOG.md entry>`, passing `--latest` for rind's.
A rerun uses the workflow and scripts as of the release's commit, so when one of them caused the failure, land the fix, then run `gh workflow run release.yml --ref main -f before=<the release commit's parent>`. That run publishes any crate the release left undone.
The publish job hashes the `cargo package` archive and uses that digest to check the crates.io download immediately after Cargo succeeds. It attests the verified archives in the same job, including on a partial release. A missing attestation fails the job after release-plz has finished creating tags and GitHub Releases for its successful publishes.
Rerunning the job cannot sign a crate an earlier attempt published, since release-plz skips that version and the publisher's digest stayed in that attempt's runner, so the rerun passes with it unsigned.
If a crate published but its attestation failed transiently (an index timeout, a download or signing failure, or a cancellation before signing), dispatch `gh workflow run crate-attest.yml --ref main -f crate=<crate>@<version>`. That separate workflow verifies the already-published archive against its crates.io index checksum, refuses one built from a commit off `main`'s first-parent history, and attests it under a registry-verification predicate, which records the check and claims nothing about who built the archive.
If the error says the crates.io checksum differs from the publisher's archive, crates.io holds bytes the release did not package: investigate before attesting anything.

A release PR merges only after `just release-check` passes at its head, so nothing publishes that the full suite has not passed.
It dispatches every suite `nightly.yml` and `weekly.yml` call except `bench` on the PR's branch, so each runs its whole scheduled matrix on the head, and waits for them all, which takes as long as the slowest.
An agent merging a release PR, as `/quest-merge` does, runs it first.
It records the result as the `release-check` status on the head the runs tested, so a release-plz update to the PR needs a new run.
A release PR that raises rind's minor version also waits for a refresh of the benchmark report (maintainer, 2026-11-09), planned as a quest from the `bench-report-refresh` quest's last version in git history and run as [Updating this report](docs/benchmarks.md#updating-this-report) describes, so the report measures what ships.
`just ci` fails a scheduled suite that a dispatch would not run whole.
Before a release PR's commit publishes, `release.yml`'s Proofs job waits for a `prove` run on `main` with the commit's inputs to pass (`sh/release-proved.sh`): that run checked the bytes, the cosimulation, and every Lean and HOL Light proof of the released code that main had not passed on the same inputs, and its `lean` job passed. The release push's `lean` job reuses a scheduled run's verdict when no Lean input changed since then, and otherwise checks strictly for about two hours (four with a cold Lake build). If the matching run passed without `lean`, or the Proofs job timed out first, dispatch `prove` on `main` while its prove inputs are still the release's, then dispatch `Release` with `-f before=<the failed run's BEFORE>`. A rerun keeps the failed run's commit, so it never sees the new `prove` run. A failure there stops the release and alerts. After a flake, rerun that `prove` run's failed jobs, then the failed `Release` run; a real failure needs a fix on main and a new release PR.

Each published `rind-<consumer>` adapter's version begins with the breaking part of the upstream version it adapts (major.minor below 1.0, major from 1.0 on), so rind-rustls 0.23.x adapts rustls 0.23; the rest of the version is the adapter's own.
`sh/adapter-versions.sh`, in `just ci`, fails when the two drift.
An adapter's API is its upstream's, so it changes only with upstream's; the PR that moves an adapter to upstream's next breaking release sets the adapter's version to match.
release-plz cannot cap a bump: a breaking change it finds in an adapter, by cargo-semver-checks or a `!` commit that touches the adapter's files, makes its release PR propose the next breaking version, which that check then fails. `sh/semver.sh` catches the `!` in the PR that carries it.
A change that restores upstream's API fixes a bug: set its patch version by hand, and the maintainer yanks the divergent releases if needed. Hold or revert any other breaking change.
A version set by hand ahead of the published one is kept as is, and the next release PR publishes it.

Before approving a release PR, review the full batch of changes since
each crate's last release tag. If the batch has a breaking change and a
pending version is too low, set the required version on `main` under the
crate's version policy. Check the regenerated release PR.

The release job publishes through crates.io trusted publishing, so no registry token is stored: crates.io issues a short-lived token only to `release.yml` running in the `publish` environment, which only `main` can deploy to.
Trusted publishing cannot create a crate, so the maintainer publishes a new crate's first version by hand from `main` before the release PR that would publish it merges.
Use a crates.io token scoped to `publish-new` for that crate name with a short expiry, never stored as a secret, and revoke it afterwards.
Push the tag release-plz would have made, `<crate>-v<version>` at the commit it was published from, since release-plz diffs the crate's next release, and links its notes, from that tag.
Then add the crate's trusted publisher for `release.yml` and the `publish` environment, so release-plz publishes every later version, and turn on its crates.io "require trusted publishing" setting, as every published rind crate has, so no API token can publish it.
