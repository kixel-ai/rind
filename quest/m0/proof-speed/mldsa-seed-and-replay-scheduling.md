# [M] Shard MlDsaSeed witnesses and sort kernel-replay chunks by .olean size

## Goal

`proofs/Rind/MlDsaSeed{44,65,87}.lean` evaluate `expanded` once per parameter set and shard their 136 polynomial rejection witnesses across per-row modules so `lake build` and `kernel-replay` parallelize them, and `admin/kernel-replay.lean` sizes and schedules chunks by `.olean` byte size (isolating heavy modules into singleton chunks) instead of `constants.size` alone — eliminating the 34-minute single-core `kernel-replay` barrier and 38.2 core-min `lake build` tail while preserving the exact proven `key44`/`key65`/`key87` theorems and the current 32 GiB / 4-worker cap.

Non-goals: raising `RIND_PROVE_MAX_MEMORY_GIB=32`, `LEAN_NUM_THREADS=3`, or `RIND_PROVE_BUILD_THREADS=4` above the 4-worker cap (held pending [kernel-replay-memory-admission](/quest/m0/proof-speed/kernel-replay-memory-admission.md)'s 1–4 worker RSS curve); weakening `decide +kernel` to `native_decide` or adding any axioms; duplicating per-hash verdict cache fixes in PR #2800.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` CI & proof-speed audit): ✅ hoist `expanded`, split `MlDsaSeed{44,65,87}` into per-row modules, and sort `kernel-replay` chunks by `.olean` size now while keeping the settled 4-worker / 32 GiB cap until PR #2791 (`kernel-replay-memory-admission.md`) lands (rejected: queueing a >4-worker follow-up before PR #2791's measurements; keeping `MlDsaSeed*` as 3 monolithic files).

Observed Dec 24 baseline (`51653317889` `prove / lean` on `kx-async`, `admin/kernel-replay.lean:1051-1058`, `proofs/Rind/MlDsaSpec.lean:110`):
- Top 3 slowest `lake build` targets across all 4,620 modules are `Rind.MlDsaSeed87` (`1,188s`), `Rind.MlDsaSeed65` (`696s`), and `Rind.MlDsaSeed44` (`407s`) = `38.2 core-min` (next slowest is `365s`).
- `interval_cases ... <;> decide +kernel` runs `884` Keccak-f[1600] permutations in kernel reduction (`minBounds`: `rejNTT=894`, `rejBounded=481`), including `133` redundant evaluations of `expanded`.
- Because each `MlDsaSeed*` file exports only 1 constant, `admin/kernel-replay.lean:1053-1058` (`chunkCost := sum constants.size`) packed `MlDsaSeed44`, `MlDsaSeed65`, and `MlDsaSeed87` into **one 16-module chunk** scheduled late in the `Aarch64` group (`L14471–L14472`), stalling 1 core for `~2,039s` (`~34.0m`) while all other workers sat idle.

Implementation guidance:
1. **Hoist `expanded` and shard `MlDsaSeed{44,65,87}` (`proofs/Rind/MlDsaSeedWitnesses.lean`, `MlDsaSeed{44,65,87}.lean`)**:
   - Prove `have hexp : expanded mlDsaXX seed = <literal bytes> := by decide +kernel` once per parameter set (e.g., in a tiny shared `MlDsaSeedXX.Expanded` module or lemma) and add a helper in `MlDsaSeedWitnesses.lean` letting `enoughA`/`enoughS` rewrite via `hexp` so each polynomial goal evaluates only `G`/`H` on the concrete `ρ`/`ρ'` prefix (eliminating `133 / 884 = 15%` Keccak permutations).
   - Split `MlDsaSeed87` (`8` matrix rows + `S`), `MlDsaSeed65` (`6` matrix rows + `S`), and `MlDsaSeed44` (`4` matrix rows + `S`) into per-row submodules imported by `Rind.MlDsaSeed{44,65,87}` so `key44`, `key65`, and `key87` keep their exact names, types, and zero new axioms while building and replaying in parallel (`~19.8m` single-module tail -> `~2.5–3.5m` per row).
   - Check `benchmarks/lean-proofs.json` and `admin/lean-reviewed`: `MlDsaSeed*` are proof witnesses (not trusted specs/foundations), so verify `admin/lean_dependencies.py` verdicts remain unchanged (no `HUMAN_REVIEWED_FOUNDATIONS` edits).
2. **Weight and isolate heavy chunks in `admin/kernel-replay.lean:1049-1060`**:
   - Replace `chunkCost` (`sum constants.size`) with `.olean` file size (or `.olean` + `.olean.private` byte size from `findOLean`, which directly reflects serialized proof-term size even for 1-theorem `decide +kernel` modules).
   - Place modules above a heavy-size threshold into singleton chunks before packing remaining modules into `chunkSize` chunks, and sort all chunks descending by weight (true LPT) so the heaviest modules start immediately at `t=0` of each replay group rather than stalling the group barrier.
3. **Verify**: Run `just prove lean --changed` on `azure-x64` or `azure-arm`, measure before/after `lake build` and `kernel-replay` times for `MlDsaSeed{44,65,87}` and the `Aarch64` group, confirm `proofs/KernelReplayFixture.lean` and `admin/prove` replay fixtures still pass, and run `just ci`.

## Hosts

- linux - builds and replays Lean proofs on `azure-x64` or `azure-arm`

## Related

- [Measure Lake and kernel replay memory with 1 to 4 workers](/quest/m0/proof-speed/kernel-replay-memory-admission.md) - owns the 1–4 worker memory curve before considering >4 workers
- [Cache per-module kernel-replay verdicts via main-only actions/cache](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) - complementary per-module replay cache
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
