# Getting oriented

[docs/README.md](docs/README.md) indexes all project documentation.
[docs/architecture.md](docs/architecture.md) covers the API and the layering,
[docs/platforms.md](docs/platforms.md) the CPU requirements,
[ALGORITHMS.md](ALGORITHMS.md) whose code runs on each path,
[Building and testing](#building-and-testing) the tests, and
[the audit guide](docs/audit/overview.md#checks-and-their-limits) what each check covers.
Agents should also read [AGENTS.md](AGENTS.md) and the instructions nested
under the files they change.

# Building and testing

`thirdparty/vectors` holds the aws-lc, BoringSSL, Wycheproof, CAVP, CCTV, and
ring vector files the tests read, which `admin/sync-vectors` copies from the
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

On x86_64 Linux, count a change's instructions against main's under SwoleSim, as the weekly bench does:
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

`just check`, `just fix`, `just ci` and the self-hosted merge queue use [Quest](https://github.com/kixel-ai/quest/blob/main/SETUP.md)
from the host PATH. To match the locked version used by GitHub-hosted checks,
install `jq` on the host and run this before entering `nix develop` or direnv:

```shell
rev=$(jq -er '.nodes[.nodes.root.inputs.quest].locked.rev' flake.lock) &&
  test -n "$rev" &&
  nix shell "github:kixel-ai/quest/$rev"
```

[Nix](https://nixos.org) provides the rest of the toolchain.
`sh/subshell.sh <shell> -- <command>` runs a command in one of
`flake.nix`'s named shells as `nix develop .#<shell> --command <command>`.
It never collects garbage: freeing the Nix store is the host operator's job, which the
maintainers' hosts leave to one collector under disk pressure. `just check` is the
local loop over what the branch changed: it
checks formatting (`just fix` applies it), builds the tests of the changed
crates and their dependents in one pass with clippy as the compiler wrapper,
runs them, and runs the repository lints that take a second.
Private tests live in `rind`. Public-API tests and differential oracles live
in the unpublished `rind-tests`, with public unit tests under `it::unit`.
What several crates' tests share, such as the vector file readers, lives in the
unpublished `rind-test-support`, which never depends on `rind`.
`just check` selects the affected primitive families across both packages
for a change to `rind/src/{low,mid,high}/`, by the map in `admin/test-scope.toml`.
A change to one of `rind-tests`' test binaries runs that binary, and one to a file the
map lists as `full` runs both suites. Private changes skip downstream
adapters. The dedicated `abi-check` task runs `rind`'s tests through assembly
trampolines on supported hosts (`sh/abi-check.sh --lib`) for a change to the
assembly or its wrappers, and the nightly `abi-check-extended` both suites for
any change to `rind`. `just abi-check` runs the changed families' part of it. An
assembly call needs a test in `rind` that reaches it. A test added to
`rind-tests/tests/`, or a primitive's new file, needs its entry in the map,
which the `scope` and `structure-source` tasks check. So does an algorithm `rind`
newly exports: the map's `[oracles]` name each primitive's Wycheproof, aws-lc,
and independent tests and its fuzz target. `just check` runs three modules at a time (`sh/dispatch.sh`
lists the `CHECK_*` variables that change that).

A primitive `rind` newly exports, or a new module of `rind/src/high` or
`rind/src/aead`, needs an entry in `COVERED` in `admin/constant_time.py` naming
its constant-time check, such as a `ct_binsec_...` harness in
`rind/src/test/binsec.rs`, or that it takes no secret. The `vg-traces` task
fails without one, or once the harness is gone. It runs no harness: nightly
does, so run the ones your change reaches, such as
`sh/subshell.sh binsec -- admin/ct-binsec mlkem`.

For one part of the code while you edit it:

| Command | Runs |
|---|---|
| `just test aes rsa` | both packages' tests of those families, whatever the branch changed |
| `just abi-check aes` | their unit tests through the assembly trampolines |
| `just parse-asm p256` | the driver that writes those s2n-bignum routines, or every driver |
| `just regenerate --only aws-lc` | one upstream's importers, or with no option every upstream's |
| `just prove-bytes --routine bignum_add` | the comparison of one imported routine with its proof's code, and of the axioms about it with its theorems, which needs the statements a full `just prove-bytes` caches |
| `just ctgrind unit aes` | the constant-time checks whose names match |

None replaces `just check` or `just ci`.
`just ci` runs the pre-PR gate over the same diff: the tasks in
[`quest.toml`](quest.toml) the diff reaches, through `quest test` (`sh/ci.sh`).
Its `pr` tier is the merge queue's set, which tests every crate the diff
changes and every dependent; `just ci` adds the Rust targets' other builds and
the docs (`rs-extended`), the site, and the semver marks. Quest keeps each
passing task's result on this host, keyed on what it reads, so a rerun on
unchanged inputs, such as the pre-push hook's after a `just ci`, takes
seconds. `just ci --all` runs every task over the whole tree with no reuse,
the cross, MSRV, wasm, no-std, adapter-API, module-graph,
patch, and `admin/build-cost` fixture tasks among them. The
nightly run covers the same checks, running the browser fixture once in
`wasm` and the drop checks once in `drop-listings-full`. It reuses public Quest
passes, as does the queue. Both Rust suites key passes on the host's CPU features. `CHECK_MODULES=cross just ci` runs one task over the
diff, and `CHECK_MODULES=-vartime just ci` leaves one out. The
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

Use `just --list` for cross-target, feature and test recipes. For the
[constant-time checks](docs/audit/overview.md#checks-and-their-limits), run
the relevant command on Linux from the repository root.

```shell
sh/subshell.sh ctgrind -- admin/ctgrind --release
sh/subshell.sh sde -- admin/ct-sde
sh/subshell.sh ct-qemu-i686 -- admin/ct-qemu --target i686-unknown-linux-gnu
sh/subshell.sh binsec -- admin/ct-binsec
sh/subshell.sh ct-vartime -- admin/ct-vartime
```

`sh/dispatch.sh task vg-traces` checks the constant-time coverage of what
`rind` exports, VG trace coverage and BINSEC contracts without running the
emulators. See [ctgrind.yml](.github/workflows/ctgrind.yml)
for target-specific shells and [the proof guide](proofs/README.md) for
host requirements and individual proof commands.

## Benchmark proof marks

`benchmarks/verified/` pins the Lean theorems behind each claim, by fully
qualified name and with every target's copies. Each name must exist in the
current tree, even where `link` points to an older commit. Its [policy header](benchmarks/verified/README.md) says what
each mark means, and `admin/lean_foundations.py` what a ✓ may rest on: no
unaudited axiom under the theorem, no unaudited definition under a statement,
and no open assumption, besides the [maintainer's
signatures](#signed-foundations).

For a new theorem, prove `hypotheses_of% theoremName` and add
`#check_witness rind.target.theoremName using witnessName` in the family's
`proofs/Rind/<Arch>/Checks/<Family>Witnesses.lean`. Use the fully qualified
theorem name at the start of the command. List any additional contracts outside
the benchmark pins in `proofs/required-witnesses.txt`. The [witness
checks](proofs/docs/ledger.md) also reject VG specifications in statements.
Kernel replay records each theorem's generated HOL Light dependencies in
`benchmarks/lean-proofs/`. Review changes there against the proof.

The site builds the [ledger](https://rind.kixel.me/rigor/ledger) and
[benchmark report](https://rind.kixel.me/benchmarks) from source with
`admin/ledger render --site` and `admin/bench-report render --site`.
Like `admin/bench-report check`, it checks the canonical shards and checksums,
pinned roots, HOL replays and marks without requiring a full replay of every
Rust or docs edit. Each target and family has its own JSON file. The checksum
in `shared.json` covers shared declarations and the last full replay's
`inputs` digest in `meta.json`.

Refresh the committed `docs/benchmarks.md` with `admin/bench-report render`
when updating benchmark or build-cost data and for a release refresh.
Ordinary proof changes can leave those tables at the previous snapshot.
`admin/bench-report check` still checks the README and SVGs. If those change,
run `render` and stage just the affected outputs. `render --check` also checks
the Markdown snapshot.

Check a change's proofs, and the verdicts it can change, with:

```shell
just prove lean --changed
```

The `prove` shell pins [slean](https://github.com/vjeux/slean) for the
`Rind` and `RindGenerated` proof libraries. Stock Lean builds their dependencies
and every checker, and replays the compiled declarations. A plain `lake build`
uses stock Lean, so use `just prove lean <Module>` to exercise the proof build
and add `--replay` before the module to check its local import closure.
[Proofs](proofs/README.md) describes the separate outputs and caches.

Stage any file deletions first. If a verdict that the change can affect differs,
it fails once the proofs have run. It says what each theorem gains and loses and
which changes need the maintainer, and writes the new verdicts. Review them,
then commit what this updates:

```shell
rm -rf benchmarks/lean-proofs && cp -a .tmp/prove/changed-replay/lean-proofs benchmarks/
admin/bench-report check
just prove lean --changed
```

To print the path from a theorem to each thing that blocks its ✓:

```shell
python3 admin/lean_dependencies.py --reach .tmp/prove/changed-replay/dependencies <theorem>
```

After a merge, run `just prove lean --changed` even if Git merged the
shards cleanly. Either branch can change what the other's proofs rest on.
For a conflict within a shard, start with the base branch's copy and use
the replay to regenerate it. Always replace the whole output directory
so a retired family's old file cannot survive.

- **A new module or spec:** review a module that defines what a statement rests
  on before adding it to `admin/lean-reviewed`. List a Rind-authored spec in
  `SPECS_AWAITING_GROUNDING`, and a hand model that computes on data in
  `COMPUTING_HAND_MODELS`. The comments in `admin/lean_foundations.py` say what
  each list takes.
- **When to run it all:** main's nightly run checks what `--changed` leaves and
  uploads its summary, which `admin/bench-report refresh-lean` downloads before
  a `render --from` or `--strict-lean`. Run the full `just prove lean` only for
  a change to `proofs/lean-toolchain` or to a package other than Kraken in
  `proofs/lake-manifest.json`, or for a strict render past the last summary. It
  alone updates `inputs`. For Rust edits that leave the translations unchanged,
  `PROVE_REFRESH_SUMMARY=1 just prove lean` does so from an earlier full run in
  the same checkout.
- **HOL Light:** a ✓ that reaches an upstream HOL Light theorem also needs a
  record of its proof running in `benchmarks/hol-replays.json`.
  `admin/bench-report` names the command
  ([how it works](proofs/docs/hol-light.md#replayed-upstream-proofs)).

## Signed foundations

A ✓ still trusts some Lean that rind wrote. The maintainer reads each such
declaration and signs it in `HUMAN_REVIEWED_FOUNDATIONS` in
`admin/lean_foundations.py`, which says what needs a signature, what one covers,
and what none can. Editing a signed declaration, or anything under it, voids its
signature, unless its recorded digest stays the same, as when only a comment or
a variable's name changes. Agents prepare the list, but never sign, edit or
re-hash an entry on their own judgment. The theorems in `AWAITING_HUMAN_REVIEW`
had their ✓ before this rule, and keep it until signed: only remove from that
list.

List what is left to sign under today's ✓s, each beside its source:

```shell
just foundations
```

To add a ✓:

1. Set its entry's status to full and run `just prove lean --changed`.
2. Print each foundation's digest and size and whether it is signed. `--json`
   adds its text:

   ```shell
   python3 admin/lean_dependencies.py --foundations .tmp/prove/changed-replay/dependencies
   ```

3. Read each against its source and name that source in
   `admin/foundation-sources.toml`: a link to upstream at a full commit, the
   Rust it restates, or a standard's section. Write `unknown: <why>` if you
   can't confirm one.
4. Leave the entry `assumed` until the maintainer signs them all. A signature
   can land once `benchmarks/lean-proofs/` holds the declaration with that
   digest.

A bot account must open any PR that adds, edits or re-hashes an entry in
`HUMAN_REVIEWED_FOUNDATIONS` or extends `AWAITING_HUMAN_REVIEW`. GitHub does
not let authors approve their own PRs. **The maintainer's signature is
`@kixelated`'s recorded GitHub approval** of the proposed changes. Verify it
before queueing the PR. The queue cannot substitute for that approval.
The ledger still rejects additions to `AWAITING_HUMAN_REVIEW`. Ordinary edits
to proof tooling, proofs and benchmark evidence need no signature.

Rind's ✓ covers functional correctness and panic freedom only. What checks an
operation's constant time goes in `benchmarks/constant-time.toml`, whose
entries name test harnesses through `admin/constant_time.py`, Lean files and
imported routines in [the theorem table](ALGORITHMS.md#s2n-bignums-constant-time-theorems).
Review which routines each operation calls. Omitted rows show as unchecked.

After each scheduled run of `weekly.yml` or `nightly.yml` on main,
`site-deploy.yml` reads its proof jobs and rebuilds the site. One run that didn't pass marks Rind's ✓s
stale, and two show them as ?, until a later scheduled check passes what failed.
A cached night clears only a nightly failure. A Sunday failure clears after a
Sunday replay, or after a nightly `keys`, Lean upload, or Bytes check actually
runs. Pushes and dispatches don't count.
`admin/replay_status.py` states the whole rule, and prints the current state.
To clear a failure that wasn't the proofs' fault, rerun the run's failed jobs.

## Proof hosts

`admin/prove` runs on Linux. Its `lean` target also runs on aarch64 macOS.
The proof runner does not support Windows, although the Windows library builds
and unit or integration tests remain supported by their workflows.

# Commits


## Commit format

PRs land on `main` as squash commits, so the PR title becomes the commit subject in `git log`; the body keeps the PR's commit messages and co-author trailers, not the PR description.

- Mark a breaking change with `!` (`feat!: ...`), which `sh/semver.sh` checks.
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

## Scheduled workflows

[Nightly](.github/workflows/nightly.yml) runs checks, lints,
proofs, regeneration and the nightly legs of build, ctgrind and sanitizers. [Weekly](.github/workflows/weekly.yml)
runs fuzzing, benchmarks, the weekly legs of build, ctgrind and sanitizers,
Miri, x86 CPU tests and a full proof run. ctgrind's nightly legs are valgrind
and BINSEC on native x86_64 and aarch64 Linux; its weekly ones are the denied CPU
tiers, the portable backend, SDE, QEMU, 32-bit ARM, and the LTO and size
profiles. The 32-bit Windows build runs weekly
and at release. Both 64-bit Windows targets and macOS run nightly.

Each suite is a workflow of its own, which also runs on demand with `gh workflow run <name> --ref <branch>`, a `bench`, `ctgrind`, `prove`, or `fuzz` dispatch naming only what the change reaches: off `main` it fails if it names nothing, unless passed `-f all=true`. A `prove` dispatch naming `lean` off `main` is refused because PRs use `just prove lean --changed` locally. An off-`main` `-f all=true` Lean run restores read-only verdicts and Lake artifacts from `main`, while main and scheduled runs keep their uncached soundness policies. None of them runs on a pull request: dispatch the ones your change reaches on your branch before review. `prove` checks everything every Sunday at 18:00 UTC, and every night whatever main has not passed on the same inputs. It checks a push to main only when it lands a release PR; a PR checks the Lean proofs it affects with `just prove lean --changed`. Fix a failed night before other proof work. A `prove` run gates no merge: a failure on main alerts, and a release waits for it (see [Releases](#releases)). The [merge queue](#merge-queue) checks the Lean proofs each candidate affects itself. One quick check gates merges too: where a change moves the machine code of rind's release drops, `just ci` and the queue fail until [`just prove drop-listings`](proofs/docs/release-rust.md#after-a-change-to-the-drop-code) updates the proofs' copy of it.

On `kixel-ai/rind`'s `main`, the Nix-backed x86_64 Linux jobs in `prove`, `check`, `miri`, `x86-cpu`, `sanitizers`, `build` (stable glibc and portable) and `fuzz` use the `public-async` runners. `prove`'s `lean` job needs more memory than `desktop`'s has, so it takes only `azure-x64`'s. `build`'s `wasm` job and `prove`'s `spec-server-build`, `spec-tests` and `model-check` jobs use `azure-arm`'s `public-async-arm64` runners. So do `prove`'s aarch64 `vg` row, `build`'s aarch64 glibc job and `lints`' aarch64 clippy. Branch and fork dispatches use GitHub-hosted runners.

### Benchmark runners

On upstream `main`, `bench` pins x86_64 timing (including dispatch-only
legacy rows) to `azure-x64` in `public-async` to keep runs off desktop's
hybrid cores. It uses `public-async-arm64` for aarch64. Each job on Azure’s
Xeon 6973P-C or Cobalt 200 exports the `bench-native` shell once.
The guard and scheduled gate stay on GitHub-hosted
Ubuntu. Branches and forks run every job on GitHub-hosted runners.

Keep `instructions` on `ubuntu-24.04` so dispatches and the weekly
`kixel-metrics` artifact use the same runner pool. At
[`d9770c8f9`](https://github.com/kixel-ai/rind/commit/d9770c8f9ce37783beb20b0a2b4b1619ac95576d),
`swole sim` on azure-x64's Xeon and the
[hosted weekly run](https://github.com/kixel-ai/rind/actions/runs/51984721209)
shared 564 benchmark IDs across `aes_gcm`, `chacha20poly1305` and `sha2`.
Their instruction series differed (`x86_64-1fcd172d73bb` on Azure,
`x86_64-45572f149328` on hosted), and 264 raw counts differed. This rules
out using the two sets interchangeably without isolating the cause.

### Proofs on public-async-arm64

`build`'s `wasm` job and `prove`'s `spec-server-build`, `spec-tests`, and
`model-check` jobs run on `public-async-arm64`. Because `spec-tests` and
`model-check` compare Lean with rind built for the host, their Rust side
exercises the aarch64 backend there rather than the x86_64 backend.

## Merge queue

PRs land on `main` through Kixel Quest's queue (`quest-queue/main/candidate`), as squash commits.
Queue the reviewed head with `quest merge <pr> --land <sha>` (`/quest-merge` does this).
Pull requests run no CI. The queue builds each candidate against `main` on x86_64 and aarch64 Linux, and `main`'s ruleset requires both. [`quest.toml`](quest.toml) lists the tasks, of which the queue runs the `pr` tier, and `CHECK_QUEUE=1 just ci-select <base>` prints the ones a diff reaches. `just ci` before the PR adds `rs-extended`, `semver` and `site`. The nightly and weekly suites run the rest, and alert on a break that two PRs make only together.
These builds live in `.github/workflows/queue-build.yml`, which `queue.yml` calls from `main`, so a PR's edit to it runs only after the PR lands.

Two proof-side tasks gate merges when their paths change. `vartime` looks for variable-time instructions in rind's release builds. `prove-bytes`, which the queue runs on aarch64 alone, compares imported assembly with its proofs' code on Linux and Apple, and the generated Lean axioms with their HOL Light theorems. It takes two minutes with the theorems' statements cached. The queue starts from those main's last nightly saved and prints any a candidate changes, some 23 minutes for all of them. `just ci` fails instead when this host has not cached them: run `just prove-bytes` once, which does.

The queue also runs `just prove lean --changed` on the Lean proofs a candidate affects (the `Prove changed` job). A broken proof, a stale quote, or a verdict that differs from `benchmarks/lean-proofs` fails that job, which reports without blocking the landing until `main`'s ruleset requires `Queue build / Prove changed`. A diff that reaches no proof skips it in seconds. `sh/queue-prove.sh select <base>` prints which check a diff gets.

A PR the queue drops for a failed build or a conflict gets a Codex fixer, which requeues it or hands it back with a diagnosis.
The admin bypass of `main`'s ruleset is for emergencies.

### Lean toolchain and Mathlib bumps

`--changed` refuses a change to `proofs/lean-toolchain`, or to a package other than Kraken in `proofs/lake-manifest.json`, since every proof depends on them. The queue has no time to replay everything, so it asks for a full replay that already passed on the PR's head:

1. Merge `main` into the PR, so its pins are the ones the candidate will have.
2. Have a writer run `gh workflow run prove.yml --ref <branch> -f all=true` on that head. A fork's head needs a branch in this repository, which a writer pushes once they have reviewed the code. The run uses GitHub-hosted runners, since the self-hosted ones take no branch dispatch.
3. Once the whole run passes, its `lean` job included, queue the same head. A later push needs another run.

The queue accepts only a dispatched run on the head of the PR that last changed those files, and only while both files match the candidate's. It does not replay what `main` gained since the PR last merged it: the nightly run does.

# AI

AI-assisted issues, pull requests, reviews, and comments are welcome.
Prefer a quest for work needing durable scope or coordination.

# Vulnerabilities

Report a vulnerability privately, as [SECURITY.md](SECURITY.md) says, never in
an issue, pull request, or quest.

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

When rind needs a non-TCB upstream changed, by its own fix or an unmerged upstream pull request, it patches its own fork: it forks that upstream and vendors the fork's whole tree in this repository, in place of a submodule, and takes upstream's later commits by merging them into it. Trusted verifiers, specs, and ISA foundations are excluded ([AGENTS.md](AGENTS.md#development)); do not expand the existing `thirdparty/s2n-bignum` fork with new ISA-model or spec edits.
Never vendor an upstream file unchanged from an older base, or only the changed files over a pinned upstream: the first reverts every later upstream commit to that file, and the second silently shadows them.
[UPSTREAM.md](UPSTREAM.md#forks) names each fork and where its list of rind's changes lives, so they can be offered upstream.
A tool rind only runs or builds, never compiling it into what it ships, is the exception: its fork lives in its own kixel-ai repository, one commit per change on a `rind/<base>` branch, and `flake.nix` pins it by hash.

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
