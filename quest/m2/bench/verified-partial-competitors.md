# [S] Audit verified-garbage and libcrux ML-KEM for partial proof marks

## Goal

Every timed `verified-garbage` and `libcrux` ML-KEM row in `benchmarks/verified.toml` carries the strongest proof mark (`◐` partial or none) its pinned library's published proofs earn under [kixel-ai/rind#1635](https://github.com/kixel-ai/rind/pull/1635)'s rubric, with every gap or reasoned blank documented.

Non-goals: re-benchmarking hosts, bumping competitor crate versions, or inferring constant-time coverage from functional proofs.

## Plan

Follow-up from [kixel-ai/rind#1635](https://github.com/kixel-ai/rind/pull/1635), which added `partial` (`◐`) marks under the rule that proof marks apply to every library alike. `benchmarks/report.json` currently times 56 to 64 `verified-garbage` rows across five hosts and 9 `libcrux` ML-KEM rows, all showing blank while `graviola` and `libcrux` XChaCha20-Poly1305 already carry `◐`.

- Apply `benchmarks/verified.toml`'s header rule strictly: mark `status = "partial"` only where a machine-checked proof of the pinned revision covers a whole routine or all its glue matching the timed path and actual dispatched CPU tier (pieces such as an NTT lemma alone, or proofs of an unused fallback tier, earn no mark).
- **verified-garbage**: inspect `rind-bench`'s timed `verified-garbage` calls and map each timed operation and dispatched CPU tier (baseline vs AVX-512 IFMA on x86_64; NEON vs SVE2 on aarch64) to the Lean proofs vendored under `proofs/verified-garbage/` at the pinned revision. Add `[[verified]]` entries with `library = "verified-garbage"`, `status = "partial"`, and a `note` naming what stays outside the proof (for example, the unverified Rust wrapper or unchecked CPU dispatch). Also list `verified-garbage` in `benchmarks/verified.toml`'s header comment (line 41), which `admin/bench-report`'s `COLUMNS` already accepts.
- **libcrux ML-KEM**: inspect the pinned `libcrux` ML-KEM crate revision in `rind-bench` and its published hax/F* proofs (portable and AVX2). Mark `partial` only for timed rows where a whole routine's proof matches the dispatched code path, recording every unproven gap in `note`; leave a reasoned comment in `benchmarks/verified.toml` for any timed row whose proof covers only sub-components or cannot be verified against the pinned revision.
- Re-render `BENCHMARKS.md`, the overview SVGs, and `benchmarks/report.json` with `admin/bench-report render` (no new host collection needed) and verify `admin/bench-report render --check` passes.

## Closes

- [#1650](https://github.com/kixel-ai/rind/issues/1650)
