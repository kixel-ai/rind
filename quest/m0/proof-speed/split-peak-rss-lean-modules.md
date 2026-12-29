# [M] Split peak-RSS outlier Lean proof modules

## Goal

Bring single-worker Lean elaboration and kernel-replay peak RSS down from `~15 GiB` toward `<= 8 GiB` by splitting the 2–3 outlier proof modules that dominate the memory ceiling — `proofs/Rind/X86_64/MlDsaRoutines.lean` (`1,019` lines; `15 GiB` elaboration / `11.3 GiB` replay), `proofs/Rind/X86_64/MlKemDecapKey.lean` (`1,079` lines; `8.5 GiB` / `7 GiB`), and `proofs/Rind/X86_64/MlKemKeygen.lean` (`1,539` lines; `5 GiB` replay), along with any `Aarch64` counterparts hitting comparable peaks — into smaller helper sub-modules while keeping all pinned theorem names, statement definitions, module-keyed foundation entries, and soundness guarantees intact.

Non-goals: weakening any proof or axiom allowlist, raising `maxHeartbeats` in `admin/lean-heartbeats-allowlist`, editing maintainer-signed `HUMAN_REVIEWED_FOUNDATIONS` entries, changing `admin/kernel-replay.lean`'s checking semantics, or rewriting `MlDsa`/`MlKem` Rust code.

## Plan

Evidence from the 2026-12-28 resource-waste and concurrency audit:

- `admin/prove_lib/lake.py` (`build`) and `admin/prove_lib/replay.py` (`workers`) document that almost all Lean modules peak under `3 GiB`, while `Rind.X86_64.MlDsaRoutines` alone peaks at `15 GiB` during elaboration and `11.3 GiB` (`14 GiB` with imported Mathlib environment) during kernel replay, followed by `MlKemDecapKey` (`8.5 GiB` / `7 GiB`) and `MlKemKeygen` (`5 GiB`).
- Those 2–3 modules alone force a `14–15 GiB` base memory floor per worker and a `32–40 GiB` cgroup cap per Lean run, directly capping how many agents can run `just prove lean` concurrently on every host.

Implementation guidance:

1. **Profile per-module peaks first:**
   - Measure standalone `lake build +<Module>` and `admin/prove lean --replay <Module>` peak RSS (`/usr/bin/time -v`) for `Rind.X86_64.MlDsaRoutines`, `Rind.{X86_64,Aarch64}.MlKemDecapKey`, and `Rind.{X86_64,Aarch64}.MlKemKeygen` (and check if any other module now exceeds `6 GiB`). Record the before table in the PR body.
2. **Split heavy proof modules along natural lemma boundaries without moving statement definitions:**
   - Keep **every definition referenced in pinned theorem statements or module-keyed policy records** in its original module (for example, `Rind.X86_64.MlKemDecapKey:rind.x86_64.MlKemDecapKey.Accepted` in `admin/lean_foundations.py` and entries in `admin/lean-reviewed`), moving only internal helper lemmas and proofs into sibling sub-modules.
   - Keep each extracted helper file under `~300–500` lines with clean `module` headers and minimal imports, respecting `proofs/copies.toml` for copied modules so `Aarch64`/`Portable` copies also benefit.
   - Keep the original top-level module importing and composing the final pinned theorems so `benchmarks/verified/` names, statements, and foundation digests remain unchanged.
   - Where `decide +kernel` or huge single-declaration proof terms drive the spike rather than file size alone, factor large monolithic proofs into separate helper lemmas so the kernel and elaborator free intermediate state between declarations.
3. **Re-measure and validate:**
   - Re-run the exact same peak-RSS measurements after splitting and record before/after peak RSS and wall time for each module and for 4-worker replay.
   - Verify with `admin/lean-copies`, `admin/lean-modules`, `admin/ledger check`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - profiles Lean elaboration and kernel-replay peak RSS on Linux (`azure-x64` or `azure-arm`)

## Related

- [Tighten Lean host-slot admission, memory caps, and lock lifetime](/quest/m0/proof-speed/tighten-lean-slot-admission-and-lifetime.md) - can lower per-slot memory caps further once these outlier peaks drop
- [Update Lake and kernel replay memory sizing from measured 4-worker peaks](/quest/m0/proof-speed/kernel-replay-memory-admission.md) - tracks worker-sizing formulas against measured peaks
