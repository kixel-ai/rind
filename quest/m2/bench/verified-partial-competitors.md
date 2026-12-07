# [S] Audit verified-garbage and libcrux ML-KEM for partial proof marks

## Goal

Every timed `verified-garbage` and `libcrux` ML-KEM row in `benchmarks/verified.toml` carries the strongest proof mark (`◐` partial or none) that published proofs earn for the exact library revision timed in `benchmarks/data/*.json` under [kixel-ai/rind#1635](https://github.com/kixel-ai/rind/pull/1635)'s rubric, with every gap or reasoned blank documented.

Non-goals: re-benchmarking hosts, bumping competitor crate versions, or inferring constant-time coverage from functional proofs.

## Plan

Follow-up from [kixel-ai/rind#1635](https://github.com/kixel-ai/rind/pull/1635), which added `partial` (`◐`) marks under the rule that proof marks apply to every library alike. `benchmarks/report.json` currently times 56 to 64 `verified-garbage` rows across five hosts and 9 `libcrux` ML-KEM rows, all showing blank while `graviola` and `libcrux` XChaCha20-Poly1305 already carry `◐`.

- Apply `benchmarks/verified.toml`'s header rule strictly: mark `status = "partial"` only where a machine-checked proof covers a whole routine or all its glue matching the timed path, actual dispatched CPU tier, and exact library revision recorded in `benchmarks/data/*.json` (pieces such as an NTT lemma alone, or proofs of an unused fallback tier or a different revision whose implementation changed, earn no mark).
- **verified-garbage**: `benchmarks/data/*.json` currently records `verified-garbage` `0.0.0 (0aa40d6c)` on every timed host, whereas `proofs/verified-garbage/` on `main` is pinned at `7768cb5e` (for example, SHA-3's update routine changed between `0aa40d6c` and `7768cb5e`). Inspect `rind-bench`'s timed `verified-garbage` calls and audit the published proofs at the timed revision (`0aa40d6c`, or `7768cb5e` only after the saved host data is refreshed to `7768cb5e`) per dispatched CPU tier (baseline vs AVX-512 IFMA on x86_64; NEON vs SVE2 on aarch64). Add `[[verified]]` entries with `library = "verified-garbage"`, `status = "partial"`, and a `note` naming what stays outside the proof (for example, the unverified Rust wrapper or unchecked CPU dispatch), leaving any row blank if no proof at the timed revision covers the timed implementation. Also list `verified-garbage` in `benchmarks/verified.toml`'s header comment (line 41), which `admin/bench-report`'s `COLUMNS` already accepts.
- **libcrux ML-KEM**: inspect the timed `libcrux-ml-kem` `0.0.11` crate recorded in `benchmarks/data/*.json` and its published hax/F* proofs (portable and AVX2). Mark `partial` only for timed rows where a whole routine's proof matches the dispatched code path at that revision, recording every unproven gap in `note`; leave a reasoned comment in `benchmarks/verified.toml` for any timed row whose proof covers only sub-components or cannot be verified against `0.0.11`.
- Re-render `BENCHMARKS.md`, the overview SVGs, and `benchmarks/report.json` with `admin/bench-report render` (no new host collection needed) and verify `admin/bench-report render --check` passes.

## Closes

- [#1650](https://github.com/kixel-ai/rind/issues/1650)
