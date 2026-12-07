# [M] RFC 9497's P521-SHA512 OPRF and VOPRF are proven

## Goal

`high::oprf`'s `P521` group meets `proofs/Rind/X86_64/OprfGroup.lean`'s `Lawful` contract against RFC 9497 section 4.5's P521-SHA512 on x86_64 and aarch64, so the OPRF and VOPRF public APIs (`ServerKey::derive`, `blind_evaluate`, `evaluate`, `PublicKey::new`, `Blind::new`, `finalize_batch`, `finalize`) are proven end to end for that suite, as they already are for ristretto255-SHA512, P256-SHA256, and P384-SHA384.

Non-goals: adding P-521 OPRF benchmark or `admin/bench-report` `OPERATIONS` rows, so this quest adds no `benchmarks/verified.toml` entry (none exists to earn the ✓; P-256's OPRF is proven without one too).

## Plan

Narrowed 2026-12-06 (maintainer, `/quest-run`): ✅ ECVRF (RFC 9381), FROST (RFC 9591), and the ristretto255, P-256, and P-384 OPRF/VOPRF suites are proven on main (`proofs/Rind/X86_64/{Vrf,VrfEdwards,VrfP256,Frost*,OprfRistretto,OprfP256,OprfP384}.lean`), so this quest keeps only P-521's suite. ECVRF-P256's infinity encoding and FROST's wire constructors are their own quests (Related).

- Add `proofs/Rind/X86_64/OprfP521.lean` (and the aarch64 copy `admin/prove` writes by renaming the target, as for `OprfP384.lean`), modelled on `OprfP384.lean`: the element as affine coordinates with (0, 0) for the identity (`P521Msm.lean`'s `P521.as_affine_spec` covers finite points only, so prove the infinity-to-(0, 0) case as `P384.lean`'s `as_affine_spec` does for P-384), the scalar below the order, and P-521's field direct rather than Montgomery.
- Discharge `Lawful` from what exists and from [P-521 is proven](/quest/m4/verified/p521.md):
  - Hash to the group: `NistSuites.lean`'s `P521.Swu.hash_to_curve` (P521_XMD:SHA-512_SSWU_RO_) and `NistScalars.lean`'s `hash_to_scalar`.
  - Public sums for VOPRF verification: `mid::p521::JacobianPoint::public_sum_pass` and `P521Msm.lean`, composed through the hand model of `mid::sum_passes` the P-384 suite uses.
  - Scalar multiplications and the scalar draw: `admin/prove` keeps `mid::p521`'s `random`, `base_multiply`, `multiply`, and `public_twin_multiply` opaque (the draw goes through `&mut dyn RandomSource`); replace each opaque with the P-521 quest's theorems (or translate it, if its theorem is stated over the Rust), then prove `random_from`'s `FirstDraw`. P-521's draw is `mid::p521::PrivateKey::generate`, which keeps the leftmost 521 bits of each 66-byte draw (RFC 6979's `bits2int`) before its range check, unlike P-384's whole-draw reading, so state the sampler that way.
- Pin the top-level theorems in both `Axioms.lean` ledgers, replace `proofs/README.md`'s "P521-SHA512 waits on P-521 is proven" with P-521 in the list of proven suites, drop the P-521 opaque comment in `admin/prove`'s OPRF block, and verify with `admin/prove lean`.

## Required

- [P-521 is proven](/quest/m4/verified/p521.md) - its scalar multiplication, comb, and scalar theorems are what `Lawful` needs beyond hash to curve and the public sums
