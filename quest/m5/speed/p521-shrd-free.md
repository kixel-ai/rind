# [S] Adopt upstream shrd-free x86_64 P-521 routines from s2n-bignum#527

## Goal

Once upstream [`awslabs/s2n-bignum#527`](https://github.com/awslabs/s2n-bignum/issues/527) lands `shrd`-free x86_64 P-521 routines and HOL Light proofs, bump `s2n-bignum` and regenerate the 13 x86_64 P-521 routines in `rind/src/low/x86_64/` (`bignum_inv_p521`, `bignum_mul_p521`, `bignum_sqr_p521`, `p521_jadd`, `p521_jdouble`, `p521_jmixadd`, `p521_jscalarmul`, and their `_alt` forms), closing the `p521-*` `desktop E-cores` gap in `benchmarks/gaps.toml` without regressing P-cores or maintaining custom P-521 bisimulation proofs.

Non-goals: hand-writing 13 custom Kraken bisimulation proofs for 88 `shrd` sites solely for `desktop E-cores`, expanding `thirdparty/s2n-bignum` locally, or shipping unproven fast paths.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ ship one unified `shrd`-free P-521 rewrite across all x86_64 CPUs proven equivalent to s2n-bignum's HOL Light bytes (rejected: runtime-dispatching `shrd`-free only on Skymont/hybrid Intel cores, which duplicates 13 large P-521 assembly files for a 0-2% P-core difference; dropping).

Amended 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit): ✅ `bignum_mul_p521`'s `RindIsa` peephole (2 hand-written axioms) went back to unmodified audited upstream `s2n-bignum` in [kixel-ai/rind#2820](https://github.com/kixel-ai/rind/pull/2820).

Amended 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ wait strictly on upstream [`awslabs/s2n-bignum#527`](https://github.com/awslabs/s2n-bignum/issues/527) rather than hand-writing 13 custom Kraken bisimulation proofs solely for P-521 on `desktop E-cores` (rejected: keeping the custom 13-routine Kraken bisimulation route; dropping the quest outright).

- Once `awslabs/s2n-bignum#527` merges upstream, bump `s2n-bignum`'s pin, regenerate via `admin/parse-asm` / `admin/hol-axioms`, verify with `admin/prove bytes`, `just prove lean --changed`, `ctgrind`, `ct-binsec`, `ct-vartime`, and Wycheproof/differential P-521 tests, re-benchmark `p521-*` on `desktop` (E-cores and P-cores) and `nixos`, and remove the `p521-*` entry from `benchmarks/gaps.toml`.

## Waiting

- awslabs/s2n-bignum: upstream issue [#527](https://github.com/awslabs/s2n-bignum/issues/527) lands `shrd`-free x86_64 P-521 routines and proofs on `main`. Check with `gh issue view 527 -R awslabs/s2n-bignum --json state` (open on 2027-01-01).

## Hosts

- linux - runs `admin/parse-asm`, `admin/prove bytes`, `just prove lean --changed`, and `desktop` benchmarks

## Related

- [Take what rind's upstreams changed since their pins](/quest/m1/upstream-updates.md) - periodic `s2n-bignum` pin checks
