# [M] Rerun upstream HOL Light proofs for every HOL axiom under ✓

## Goal

`admin/prove hol-light` runs the real HOL Light proof (not `prove`-admitting statement printing) for every upstream `s2n-bignum` or `mlkem-native` HOL Light axiom reached by any `✓` entry in `benchmarks/verified.toml`—starting with the six axioms under aarch64 X25519, aarch64 SHA-3, and x86_64 SHA-3 (`aarch64` `curve25519_x25519`, `curve25519_x25519base`, `bignum_eq`, `sha3_keccak_f1600`, `sha3_keccak_f1600_alt`, and `x86_64` `sha3_keccak_f1600`)—and `admin/bench-report` refuses a `✓` whose reached HOL Light axioms lack a locally checked proof replay record.

Non-goals: replaying all 248 upstream HOL Light proofs unconditionally on every PR, or importing HOL Light proofs into Lean's kernel (ruled out by [docs/hol-light-replay.md](/docs/hol-light-replay.md)).

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ rerun upstream HOL Light proofs locally for every HOL axiom reached by a `✓` entry instead of trusting upstream's CI via `prove`-admitting loads (rejected: leaving upstream HOL Light proofs unchecked here).

- **Replay upstream proofs for `✓` axioms (`admin/prove`, `admin/hol-axioms`):**
  - Currently `admin/hol-axioms` loads upstream `s2n-bignum` proof files with `prove` admitting every goal, and `admin/prove hol-light` only runs Rind-authored and fork-changed proofs (`proofs/docs/generated-axioms.md`).
  - Derive the set of upstream HOL Light proof files reached by `status = "full"` entries in `benchmarks/verified.toml` (initially the six aarch64 X25519, aarch64 SHA-3, and x86_64 SHA-3 theorems) and run each through real HOL Light in `admin/prove hol-light` (and the `prove.yml` workflow), asserting that the proved conclusion matches the committed statement snapshot byte-for-byte.
  - Cache each upstream proof replay by the digest of the pinned `hol-light` shell, `thirdparty/s2n-bignum` (or `mlkem-native`) proof file + dependencies, and assembled object bytes so unchanged pins hit cache immediately without repeating multi-minute replays.
- **Enforce on `✓` (`admin/lean_dependencies.py`, `admin/bench-report`):**
  - Record the checked upstream HOL Light proof theorems and their input digest in the checked-in proof evidence (alongside `benchmarks/lean-proofs.json` or a sibling manifest under `.github/CODEOWNERS`).
  - Make `admin/bench-report` refuse `status = "full"` (`✓`) if any HOL Light axiom reached by that entry lacks a recorded real-proof replay.
  - Add negative tests verifying that an un-replayed or mismatched upstream HOL Light axiom blocks `✓`.

## Hosts

- linux - HOL Light replays run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Add trust-boundary CODEOWNERS, s2n-bignum fork guard, upstream metadata, and hash-pinned human review for all non-upstream ✓ foundations](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md) - hash-pins the generated Lean axiom statements so `admin/hol-axioms` leaves the `✓` TCB
- [Add end-to-end ✓ red-team mutation tests and run axiom-consistency and Sail-Keccak spikes](/quest/m1/foundations/checkmark-red-team-and-spikes.md) - spikes proving aarch64 Keccak directly on Arm Sail to eliminate its HOL bridge
- [Maintainer reviews and hash-pins the foundations of today's live ✓ entries](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - signs off the six generated HOL Light axioms replayed here
- [Generate readable per-✓ audit pages on the website](/quest/m1/foundations/checkmark-audit-pages.md) - displays the local HOL Light replay status per `✓`
