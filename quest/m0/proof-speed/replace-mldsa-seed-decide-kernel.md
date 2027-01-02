# [M] Replace slow decide +kernel reductions in MlDsaSeed and top replay hotspots

## Goal

Eliminate the `~1,900` CPU-second `decide +kernel` evaluation bottleneck in full `kernel-replay` (out of `~11,600` total replay CPU seconds measured on `azure-x64` in [PR #3294](https://github.com/kixel-ai/rind/pull/3294)) by replacing slow `BitVec 64` `decide +kernel` reductions in `proofs/Rind/MlDsaSeed{44,65,87}/` (24 files: 3 `Expanded.lean`, 18 `Row*.lean`, and 3 `Secret.lean`, with 21 `Row*`/`Secret` entries at 3,000,000 heartbeats in `admin/lean-heartbeats-allowlist:78-98`)—and any other top-wall-time `decide +kernel` modules in `proofs/Rind/`—with fast kernel-checked proofs (such as the GMP-backed `Nat`-lane Keccak equivalence proof identified in `#3294`) while preserving identical exported witness theorem statements and zero new axioms.

Exit criteria: `Rind.MlDsaSeed{44,65,87}` and every other `decide +kernel` hotspot dominating `kernel-replay` wall time drop from 59–143 s per module (~1,900 CPU-s total) to single-digit seconds per module in uncached `kernel-replay` (with `admin/lean-heartbeats-allowlist` tightened accordingly), zero `native_decide` or new axioms are introduced, and `just prove lean --changed` + `just ci` pass.

Non-goals: using `native_decide` (forbidden by `AGENTS.md`), weakening `enoughA` / `MlDsaSeed*` witness theorem statements or removing non-vacuity checks, forking Lean 4's C++ kernel, or duplicating the non-evaluation proof-term profiling (`ChaCha20Poly1305Rounds4`, `VgAes`, `Rsaz*`, 16M-heartbeat bignum proofs) owned by [profile-kernel-replay-term-blowup](/quest/m0/proof-speed/profile-kernel-replay-term-blowup.md).

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit): ✅ split `MlDsaSeed*` / `decide +kernel` evaluation speedups out of [profile-kernel-replay-term-blowup](/quest/m0/proof-speed/profile-kernel-replay-term-blowup.md) as a parallel quest targeting the measured ~1,900 CPU-s evaluation cost at its root so nightly `prove / lean` does not rely on partial-verdict timeout checkpointing (`#3294`) (rejected: leaving `MlDsaSeed*` at 59–143 s/module and working around it with partial-verdict caches; duplicating `MlDsaSeed*` across two quests).

Verified post-`#3294` baseline in `main` (from [profile-kernel-replay-term-blowup](/quest/m0/proof-speed/profile-kernel-replay-term-blowup.md) and `#3294` measurements on `azure-x64`):
- `proofs/Rind/MlDsaSeed{44,65,87}/` holds **24 files** (3 `Expanded.lean`, 18 `Row*.lean`, and 3 `Secret.lean`), plus 4 top-level umbrella files (`MlDsaSeed{44,65,87}.lean`, `MlDsaSeedWitnesses.lean`). The 21 `Row*` + `Secret` files carry `maxHeartbeats 3000000` (`admin/lean-heartbeats-allowlist:78-98`).
- In post-`#3294` per-module replay on `azure-x64`, `MlDsaSeed*` accounts for **~1,900 of 11,600 total replay CPU seconds**: 59–143 s per `Row*`/`Secret` module (~15 s per `decide +kernel` over `enoughA`), because each Keccak permutation takes ~2 s in the kernel on `BitVec 64` lanes.
- **Already-tested dead end (do not repeat):** `#3294` tested forcing `BitVec 64` Keccak lanes to literals between rounds and confirmed it did **not** help.
- **Promising recorded lead:** running Keccak over `Nat` lanes (which Lean's C++ kernel computes with GMP) paired with a single equivalence theorem proving `Nat`-lane Keccak/SHAKE128 matches the `BitVec 64` spec model—or an equivalent fast structural/reflective proof.
- `proofs/Rind/` contains 306 files matching `rg -l -F 'decide +kernel' proofs/Rind` (including `Vpaes*`, `X86_64/Kraken/*`, `Portable/Curve25519/*`, `X86_64/Boundary/*`).

Implementation steps:

1. **Rank all `decide +kernel` modules from post-`#3294` per-module replay:**
   - Capture per-module uncached `kernel-replay` timings across `Rind.MlDsaSeed{44,65,87}.*` and the other `decide +kernel` modules in `proofs/Rind/` on `azure-x64` to confirm any non-`MlDsaSeed` evaluation modules taking >5 s.
2. **Replace slow `BitVec 64` `decide +kernel` in `MlDsaSeed{44,65,87}`:**
   - Prototype and measure the GMP-backed `Nat`-lane Keccak/SHAKE128 computation + one-time equivalence proof against the `BitVec 64` spec (avoiding `#3294`'s dead-end intermediate-literal approach) or a faster reflective/structural proof for `expanded` and `enoughA`.
   - Keep the exact exported witness theorem signatures (`expanded*`, `row*`, `secret*` checked by `MlDsaSeedWitnesses` and `#check_witness`) with zero `native_decide`, zero `sorry`, and zero new axioms.
   - Tighten or delete the 21 `MlDsaSeed*` entries in `admin/lean-heartbeats-allowlist`.
3. **Fix any other `decide +kernel` module taking >5 s in uncached `kernel-replay`:**
   - Apply the same speedup to any other `decide +kernel` module ranked >5 s in Step 1 (e.g., `Vpaes*` or `Boundary/*`) and tighten its `admin/lean-heartbeats-allowlist` entry.
4. **Verify and report:**
   - Record before/after per-module and total uncached `kernel-replay` CPU-seconds, wall time, peak RSS, and heartbeat allowlist reductions on `azure-x64` in the PR body.
   - Run `python3 admin/lean-modules`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - runs uncached `kernel-replay` and `python3 admin/lean-modules`
- x86_64 - profiles and validates `MlDsaSeed*` and top `decide +kernel` replay times on `azure-x64`

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - parent proof-speed epic
- [Profile per-module kernel-replay term blowups after per-module replay lands](/quest/m0/proof-speed/profile-kernel-replay-term-blowup.md) - sibling quest owning non-evaluation proof-term blowups (`ChaCha20Poly1305Rounds4`, `VgAes`, `Rsaz*`, bignum proofs)
- [Retire temporary proof/CI caches, timeout checkpoints, and thread/memory caps once root causes are fast](/quest/m0/proof-speed/retire-proof-caches-and-caps.md) - downstream deletion trigger
