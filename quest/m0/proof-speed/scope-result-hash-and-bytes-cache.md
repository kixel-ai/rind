# [M] Scope admin/prove result_hash per check and cache main push bytes passes

## Goal

Scope `admin/prove`'s `result_hash` to each check's structurally test-verified per-check transitive inputs (per-architecture `proofs/hol-light/objects.txt` entries, transitive shell helper functions, and check-specific `.github/workflows/prove.yml` job definitions) and add a `main`-only push pass cache for `prove / bytes` (hashing all `prove-bytes`, `apple-bytes`, and `hol-axioms` inputs without unrelated `vg-bytes` checker inputs), backed by negative invalidation tests while keeping nightly and dispatched runs uncached.

Non-goals: caching nightly or branch-dispatched full verdicts, relaxing strict release verification, or merging [dispatched-bytes-cache](/quest/m0/proof-speed/dispatched-bytes-cache.md)'s read-only statement-printer cache into whole-verdict reuse.

## Plan

Decided 2026-12-15 (maintainer, `/quest-import` of [kixel-ai/rind#2067](https://github.com/kixel-ai/rind/issues/2067)):
- ✅ Scope `result_hash` per check AND add a `main`-only push pass cache for `bytes` in one quest with structural transitive-dependency verification and negative invalidation tests (rejected: staging `bytes` push cache later, or keeping conservative global over-hashing).

- Replace bare `declare -f` in `admin/prove`'s `result_hash` (`admin/prove:799-819`) with per-check helper function groups for `hol-light`, `cosim`, `bytes`, and `lean` (grouping shared vs. check-specific Bash helpers or verifying explicit allowlists structurally in `check:ledger`, accounting for indirect calls such as `admin/prove:2421` and `admin/translation-cache.sh:67`).
- Replace whole-file `.github/workflows/prove.yml` in `result_files` with the active check's specific job YAML definition plus shared action/runner inputs (`.github/actions/nix`, `.github/actions/prove`), so edits to unrelated jobs, timeouts, or comments do not bust other checks' keys.
- Scope `hol_light_proofs`, `hol_light_data`, and `hol_light_reads` in `result_hash` to the active `$arch` for `hol-light-*` and omit them from `cosim` and `lean`. Also verify `result_key lean`'s transitive validation inputs (including files loaded by `admin/hol-axioms` such as `admin/hol-axioms.toml`, `admin/prove-bytes`, `admin/apple-bytes`, `admin/hol-axioms-{aarch64,x86_64}`, and `admin/import-mlkem-native`).
- Add `admin/prove key bytes` and a `main`-only `push` pass lookup/save in `.github/workflows/prove.yml` for `prove / bytes`, hashing every input `bytes()` actually executes and reads (`admin/prove-bytes`, `admin/hol-axioms*`, `admin/apple-bytes` and the VG inputs `admin/apple-bytes` reads, `proofs/hol-light/objects.txt`, `thirdparty/s2n-bignum`, `rind` assembly/source inputs, and shell derivations) while excluding `admin/vg-bytes` (invoked only by `vg()`, which does not run on pushes) and keeping nightly and dispatched `bytes` runs uncached and [dispatched-bytes-cache](/quest/m0/proof-speed/dispatched-bytes-cache.md)'s read-only statement-printer cache separate.
- Add automated negative invalidation tests proving that relevant changes (a transitive helper body, active-arch `objects.txt` entry, check job YAML, or wrapper/checker input) invalidate the target key while unrelated edits (another check's function, another architecture's `objects.txt` entry, or an unrelated `prove.yml` job) preserve it.

## Closes

- [#2067](https://github.com/kixel-ai/rind/issues/2067)

## Related

- [Uncached bytes jobs print their HOL Light statements in under an hour](/quest/m0/proof-speed/bytes-printer-wall-time.md) - speeds up cache-miss and uncached `bytes` runs
- [A dispatched prove bytes run reuses main's HOL Light statements](/quest/m0/proof-speed/dispatched-bytes-cache.md) - read-only statement-printer cache for branch dispatches
