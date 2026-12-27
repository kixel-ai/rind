# [S] Exclude 1024-bit RSA prime generation from Miri test_hosed_rng

## Goal

Weekly `miri (i686-unknown-linux-gnu)` passes without exhausting 32-bit virtual address space in `mid::rsa_priv::generate::tests::test_hosed_rng`, and Miri `x86_64` / `s390x` stop burning 14–29 minutes on 40 rounds of 1024-bit Miller-Rabin, while non-Miri tests continue covering the full first-prime failure branch in `generate_key`.

Non-goals: removing coverage of the "candidate RNG fails after first prime" path on native targets, weakening Miller-Rabin rounds, or changing `rind`'s production RSA key generation.

## Plan

Root cause: [PR #2492](https://github.com/kixel-ai/rind/pull/2492) (`1bdf1e81f`) added a 1024-bit prime `p` fed through `SliceRandomSource(&p)` alongside `SystemRandom` in `rind/src/mid/rsa_priv/generate.rs:384-398` (originally for the now-deleted coverage gate). Under Miri, `generate_key` executes 40 rounds of 1024-bit Miller-Rabin (`PosInt::<64>::mont_exp`), inflating `test_hosed_rng` from 170s to 4,001s + address-space exhaustion on `i686` ([weekly run #52066640719](https://github.com/kixel-ai/rind/actions/runs/52066640719)) and regressing x86_64 26.2× (31.6s → 828.6s) and s390x 68.3× (25.7s → 1,756.2s).

Implementation steps:
1. Split the "candidate RNG fails after the first prime" sub-case (`rind/src/mid/rsa_priv/generate.rs:384-398`) into its own unit test (e.g., `test_hosed_rng_after_first_prime`) while keeping the fast empty-RNG and MR-base-RNG checks in `test_hosed_rng`.
2. Add `mid::rsa_priv::generate::tests::test_hosed_rng_after_first_prime` to the `slow=()` exclusion list in `sh/miri.sh:122-128` with a brief comment citing the 40-round 1024-bit Miller-Rabin cost under Miri.
3. Verify `just ci` passes and run `test_hosed_rng` under Miri (`i686` and `x86_64`, or dispatch `miri.yml` on the branch) confirming `test_hosed_rng` completes in seconds and `miri (i686-unknown-linux-gnu)` passes cleanly.

## Closes

- [#3005](https://github.com/kixel-ai/rind/issues/3005)
