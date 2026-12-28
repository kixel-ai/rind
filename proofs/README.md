# Proofs of rind's Rust

Lean proofs that rind's own Rust computes its specified result, composed with
the published proofs of the routines it imports, so that an operation's whole
computation is proven. [Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust to Lean, and
the theorems are about that translation.

`just prove`, which needs x86_64 Linux with AVX2, translates the Rust and checks
every proof against the translation, after the HOL Light proofs below and
`admin/prove bytes`, which checks that each imported routine those proofs
build on, from s2n-bignum, Vale, and aws-lc, is in rind's build the object
code its own proof is about.
`admin/prove lean` also runs on aarch64 macOS.
The `prove` workflow checks every proof on Sundays at 18:00 UTC, and every night
those that main has not passed on the same inputs. A push to main checks
them only when it lands a release PR. Nights and pushes reuse matching passes. On a miss, the
self-hosted Lean job replays each module that changed, or imports one that did,
through a fresh kernel, and audits every module's axioms. A failure alerts and
blocks publication of the affected release. A PR runs `just prove lean --changed`, which
[CONTRIBUTING.md](../CONTRIBUTING.md#benchmark-proof-marks) describes. While editing a proof, `admin/prove lean
Rind.X86_64.AesGcm` (any Lean modules) builds only those modules and what they
import. It runs the translation and copy checks for the selected architectures.
The special target `RindIsa.Rust` runs [all RindIsa ELF checks](docs/release-rust.md#release-rust).
The weekly `admin/prove external-kernels` checks Rind roots with nanoda,
excluding the VG registration audits and their importers. Vendored modules
and ArmPilot are never roots. Exports include dependencies of the selected roots.
The same job checks each export whose axioms are a subset of `propext`,
`Classical.choice` and `Quot.sound` with [con-leche](https://github.com/leanprover/con-leche)
in verified mode. This includes axiom-free exports. Each must pass both kernels.
The audit and nanoda still check every export containing a reviewed pin or
a `bv_decide` certificate. Eligibility is per batch, including extra roots
and batches split after a resource limit. Proof marks are unchanged.
See the [external kernel evaluation](../admin/kernel-bench/README.md) for the
fixture and root-group results for con-leche and lean4lean.

For a branch, run `RIND_PROVE_BUDGET_MINUTES=650 just prove external-kernels`
on Linux. The weekly job runs on `public-async-arm64` on main. A hosted branch
dispatch has only 16 GB, while nanoda has peaked at 19.06 GiB, on proofs
since deleted. The local four-hour default can also stop the run early. The budget
above leaves time for setup within `just prove`'s twelve hours.

`lakefile.toml` turns on Lake's artifact cache, which lives in the Lean
toolchain's directory under `~/.elan` and every checkout of a user shares, so
a new worktree hard-links, or across filesystems copies, the Mathlib and
Aeneas builds and the unchanged modules another checkout already fetched or
built rather than unpacking or building its own, `spec-server`'s compiled
objects and binary included. Lake finds that directory through elan, as in
the `prove` dev shell: a toolchain's `lake` run without elan on `PATH` keeps
a second cache in `~/.cache/lake` instead, unless `LAKE_CACHE_DIR` names the
first. The cache outlives the worktrees: uninstalling the old toolchain
after a bump with `elan toolchain uninstall` drops it, and `lake cache clean`
in `proofs/` empties it at any time, since each checkout keeps its own links
and its next build puts them back. `admin/prove` likewise keeps the Git directories
of the repositories Lake checks out in `~/.cache/rind/lake-packages`.

## What is proven

The x86_64 and aarch64 curve proofs use their own NIST or Curve25519
translation. The `*Agreement` and `*AgreementKeyLoad` modules apply them
through the shared Curves translation, whose `match` on the algorithm Aeneas
translates.

The Lean files say what each theorem proves and assumes, and
[`benchmarks/verified.toml`](../benchmarks/verified.toml) lists the theorems behind
each mark. [Panic freedom](docs/panic-freedom.md) lists the entry points proven never
to panic.

| Directory | What it holds |
|---|---|
| `Rind/` | Specs, and proofs that every target shares |
| `Rind/<Arch>/` | Proofs for `X86_64`, `Aarch64`, `Armv7`, `Portable` and `Mcu` (32-bit microcontrollers). `{Types,Funs}External.lean` model what Aeneas cannot translate |
| `.generated/` | What `admin/prove` writes and Git ignores: Aeneas's translations, `{Types,Funs}.lean`, and [the copies](#copies) of one target's proofs for another |
| `copies.toml` | Every generated module, and how each copy differs from its source |
| `Rind/<Arch>/Generated/` | Axioms and bindings that tools write from [HOL Light](docs/hol-light.md#axioms-generated-from-hol-light) and [verified-garbage](docs/vg.md) theorems |
| `Rind/Exec/`, `Rind/SpecTest/`, `spec/` | Specs that run, and [the tests](docs/spec-tests.md) that run them |
| `Rind/Drop/`, `Rind/Rust/` | [Release code and drop glue](docs/release-rust.md) |
| `verified-garbage/` | [verified-garbage's models and proofs](docs/vg.md), rind's extension of them in `RindIsa/`, their cosimulation in `Cosim/`, and [refinement against Rind's unaudited AArch64 model](docs/aarch64-sail.md) in `ArmPilot/` |
| `hol-light/` | [Rind's HOL Light proofs](docs/hol-light.md) of assembly, by target |
| `Foundations/` | [Checks of the x86_64 instruction model](Foundations/Isa/README.md) against Kraken |
| `ledger/` | The [axiom ledger](#axiom-ledger), which `admin/ledger` writes |
| `upstream-statements/` | [Excerpts of the upstream theorems](upstream-statements/README.md) that axioms quote |

## Copies

Most targets' proofs differ only in names, so one target's file serves the
others. [`copies.toml`](copies.toml) says which files are copied where and what
each copy changes, and markers in a source say which targets a line is for:

```lean
-- COPY-BEGIN x86_64
public import Rind.X86_64.Buffer
-- COPY-END x86_64
-- armv7: public import Rind.Armv7.WordRecip
```

[`admin/lean_copies.py`](../admin/lean_copies.py) lists every form. `just check`
and every proof run refuse, in about a second, a marker that matches nothing and
a rule that changes nothing.

```shell
admin/lean-copies                         # Check the markers and rules.
admin/lean-copies --print Rind.Mcu.Mont   # Read a copy.
admin/lean-copies --fix                   # List a new copy for Lake.
```

A checkout from before `.generated/` has old copies among the sources, which
these commands refuse: `admin/lean-copies --prune` moves them to `.tmp/`. It leaves
files that nothing generates any more, such as the SLH-DSA proofs', which
`git clean -n proofs/Rind` lists.

## What the proofs trust

- [Trust base](docs/trust-base.md): everything a theorem here rests on.
- [TCB & Axiom Ledger](docs/ledger.md): what checks each trusted item, `bv_decide`'s certificates included.
- [Hand models](docs/hand-models.md) of the Rust Aeneas cannot translate, and why each stays.
- [The spec tests](docs/spec-tests.md): how `admin/spec-tests` tests the specs.

### Axiom ledger

`admin/ledger fix` writes these from the Lean files, and `admin/ledger check` fails when one is stale:

- axioms and hand models for [x86_64](ledger/x86_64.md), [AArch64](ledger/aarch64.md), [armv7](ledger/armv7.md), [the portable backend](ledger/portable.md), [microcontrollers](ledger/mcu.md), and [code they share](ledger/shared.md);
- [specs awaiting external grounding](ledger/specs.md);
- [API policies](ledger/policies.md), with the source of each limit;
- [hand models that compute on data](ledger/computing-hand-models.md), which block a ✓;
- [second-source matches](ledger/second-sources.md) and their test evidence
- [what the maintainer signed](ledger/reviews.md);
- [overrides of compiled code](ledger/compiled-code.md).
