# [M] Parallelize HOL Light proofs with proof_batch and per-unit verdicts

## Goal

`admin/prove hol-light` compiles each architecture's HOL Light base once and executes independent proofs concurrently across CPU cores using native OCaml Dynlink plugins and `Unix.fork()`, with per-unit verdicts beneath the per-architecture cache key (reused on pushes, ignored by scheduled and dispatched runs). On hosted 4-core `ubuntu-24.04`, `hol-light-armv7` drops well below its 75-minute limit (superseding raising the timeout to 150 minutes), `hol-light-aarch64` and `hol-light-x86_64` drop to the single slowest proof plus build overhead, and pushes touching one routine skip every unchanged proof.

Non-goals: changing any theorem statement or axiom set, weakening strict uncached checks, or refactoring `mldsa_pointwise_acc_l{4,5,7}` tactics (owned by [mldsa-pointwise-acc-tactics](/quest/m0/proof-speed/mldsa-pointwise-acc-tactics.md)).

## Plan

Decided 2026-12-09 (maintainer, /quest-run): adopted the pre-start advisor's plan, which replaces the 2026-12-07 plan's per-proof keys in `result_key`, release-gate reuse, and 6-hour batch scope. Still decided 2026-12-07: reuse `thirdparty/s2n-bignum/tools/proof_batch/` instead of raising `hol-light-armv7`'s timeout, keep bare `admin/prove` strict with `--fast` opting into cached verdicts, and keep the proofs on hosted `ubuntu-24.04`.

1. **Coarse key plus per-unit verdicts.** `result_key "hol-light-$arch"`, the `keys` job, and `.github/actions/prove`'s key-equality check stay as they are. `admin/prove` also writes one verdict file per unit, `$out/keys/hol-light-$arch.d/<unit>`, holding that unit's key, for every unit whose child exited cleanly. `--fast` skips a unit whose verdict already holds its current key; bare runs ignore verdicts but still write them. On a coarse miss for a push, `.github/actions/prove` restores the newest main entry with `restore-keys: hol-light-<arch>-` into `.tmp/prove/keys`, runs `admin/prove --fast hol-light <arch>`, and saves under the coarse key as today. No per-proof cache steps and no new permissions.
2. **`--fast` is a global flag** parsed before the subcommand, so it composes with [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md). For HOL Light it changes only cache reads.
3. **Each unit's read set is enforced.** Each child runs in its own directory holding only the extracted files its key hashed, so an unhashed `load_file`/`define_assert_from_elf` fails the proof. `objects.txt` declares the read set: a proof line's own file (plus its `.offset` and `.symbols` for a `first..last` range) and `reads` lines for cross-reads, such as armv7 vpaes_* reading `vpaes_ctr32.symbols` and `x86_64/mldsa_pointwise.ml` reading `mldsa_pointwise_qdata.bin`. A canary unit reading an undeclared file must fail, and one adding an axiom must fail, on every run.
4. **Workflow scope is today's triggers.** `push` runs `--fast`; `schedule` and `workflow_dispatch` run bare and read no verdicts. No `mode` input, and `release-checks.yml` and Quest's task cache are untouched ([one-nightly](/quest/m0/nightly-green/one-nightly.md) and [release-gate](/quest/m0/release-checks/release-gate.md) own those). Validate with a cold dispatch and a push with one proof edited.
5. **Units and order.** A unit is a root of the `needs` graph among `objects.txt` proof files, built by inlining that file (the vpaes chain is one unit under `vpaes_encrypt_key_to_bsaes`, and `affinex` covers `affine`). `Proof_base` is exactly `hol_light_base[$arch]`. Units launch longest first, in `objects.txt` order, so the `mldsa_pointwise_acc_l7` unit starts at time zero.
6. **Supervision.** A small driver calls upstream's `compiler.split_prefix`/`build_exporter` and `runner.build_worker`/`run_batch`, so each plugin prints upstream's `Running time:` footer and a verdict needs a clean exit, an error-free log, and `Proof batch plugin returned`.
7. **Extras.** `admin/prove hol-light <arch> <proof>...` is a plain filter that writes no coarse key. `hol_light_fork` stays sequential, as one more unit (`s2n-bignum`) in the verdict directory.
8. **Measurement.** The RAM cap on `RIND_PROVE_HOL_JOBS`, the `OCAMLRUNPARAM` choice, and plugin eligibility for every proof are untested: measure them on dispatched hosted runs (cold, and a push with one proof edited) and update `prove.yml`'s timing comments and `timeout-minutes`.

## Closes

- [#1630](https://github.com/kixel-ai/rind/issues/1630)

## Related

- [mldsa-pointwise-acc-tactics](/quest/m0/proof-speed/mldsa-pointwise-acc-tactics.md) - cuts the 60 to 76 minute single-proof floor left after parallelization
- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - adds `--fast` for Lean proofs and hosted caching
- [hol-light-fork-dependents](/quest/m2/confidence/hol-light-fork-dependents.md) - rerunning fork-dependent s2n-bignum proofs
