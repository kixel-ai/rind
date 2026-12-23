# [L] Classify proof marks from statement-level dependencies and publish full blocker burndown

## Goal

Split `admin/kernel-replay.lean`'s dependency graph into statement-type vs. proof-body edges so `admin/lean_dependencies.py` trusts kernel-checked proof bodies while still flagging every unaudited axiom reachable anywhere (statement or proof) AND every unaudited definition/spec reachable from either a theorem's statement OR the statement type of any reachable axiom (trusted axioms included), enforce hypothesis-discharge checking on `benchmarks/verified.toml`, shrink `admin/lean-reviewed` to real statement foundations, exclude `rustls-*` integration rows and `Without a DIT guard` repeats from the published primitive `✓`% in `site/src/lib/verified.ts` (keeping `quic-header-protection/` and the full benchmark tables), and publish a full per-row unaudited blocker burndown prioritized around TLS 1.3 session primitives.

Non-goals: weakening axiom propagation through proof bodies, relaxing `kernel-replay` soundness, or changing which upstream projects count as audited foundations (human-reviewed tiny specs and minimal ABI axioms are handled in [codeowners-and-human-reviewed-foundations](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md)).

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ adopt statement-level trust classification (axioms propagate through both statement types and proof bodies; non-axiom definitions/specs block when reachable from a benchmark theorem's statement closure OR from the statement type of any reachable axiom, trusted ones included), exclude `rustls-*` integration rows and `Without a DIT guard` repeats from the primitive `✓`% denominator (while keeping full benchmark tables), and publish every unaudited blocker per row prioritized around TLS 1.3 session primitives (AES-GCM, ChaCha20-Poly1305, SHA-256/384/512 + HMAC/HKDF, X25519, P-256/P-384, Ed25519, RSA-2048 verify/PSS, ML-KEM-768) (rejected: continuing to block `✓` on kernel-checked proof-only helpers/lemmas; counting third-party `rustls` rows and DIT-guard repeats in primitive `✓`%).

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit):
- ✅ Drop the arbitrary `≥50% ✓` quota while keeping the TLS 1.3 primitive priority order, so nothing pressures widening the human-reviewed TCB to chase a percentage (rejected: keeping a `≥50%` pre-announcement quota).
- ✅ Confirm `admin/kernel-replay.lean`'s `type_deps` follows `inductInfo → constructors → ctor.type` for every inductive predicate referenced in an axiom's statement (such as `*Linked` in `aapcs64_call.*` / `sysv_x86_64_call.*`), with a regression test in `admin/test-lean-dependencies`, so an unaudited binding inside a constructor cannot bypass statement-level classification.

Measured 2026-12-21 baseline on `main` (post-[kixel-ai/rind#2428](https://github.com/kixel-ai/rind/pull/2428)): `0/116` (0.0%) primitive-only on `x86_64` and `7/116` (6.0%) on `aarch64`; minimal ABI axioms (`Rind/Abi.lean`, `{X86_64,Aarch64}/Abi.lean`, `BytesLayout.lean`) are ~155 statement LOC (255 total lines), excluding their `*Linked` / `*Binding` constructors, and ISA models (`RindIsa` + `VG/TCB` + `Observer`) are ~7,900 non-comment LOC (11,177 total lines).

- **Emit statement vs. proof dependencies in `admin/kernel-replay.lean`:**
  - For each replayed declaration in `--dependencies=<dir>`, separate `type_deps` (`ci.type.getUsedConstantsAsSet`, plus mutual inductive siblings/constructors) from `value_deps` (for definitions: `value.getUsedConstantsAsSet`; for theorems: `proof.getUsedConstantsAsSet`).
  - Keep auditing all safe declarations, rejecting `sorryAx`, unpermitted axioms, and `unsafe`/`partial` declarations as before.
- **Sound two-channel propagation in `admin/lean_dependencies.py`:**
  - **Axiom channel (statement and proof):** collect every `axiom` reachable through ANY edge (`type_deps` or `value_deps`, including inside theorem proof terms). Any unaudited axiom blocks every theorem that reaches it.
  - **Definition/spec channel (theorem statement AND reachable-axiom statements):** seed the traversal with **both** the root benchmark theorem's `type_deps` **and the `type_deps` of every axiom reached by the axiom channel (trusted axioms included)**—preventing a trusted/reviewed ABI axiom such as `aapcs64_call.vgrsa` whose statement mentions an unaudited ISA model (`VG.AArch64.isa`) from silently bypassing both channels and earning a false `✓`. From those seeds, traverse transitively through `type_deps` and `value_deps` of **definitions/inductives/opaques only**, never traversing into a `theorem`'s proof body (`value_deps`). Flag any unaudited module, hand-model, `EllipticCurve`, or `SPECS_AWAITING_GROUNDING` definition reached in this closure.
  - **Close the hypothesis-hiding loophole:** verify in `admin/lean_dependencies.py` / `admin/bench-report` that any non-trivial assembly/model hypothesis on a pinned `verified.toml` theorem (e.g. `RunsSha512`, `GcmReady`, outside CPU-feature/entry preconditions) has a corresponding discharge theorem pinned in the same `verified.toml` entry's `theorems` list, so omitting `runsSha512` from `verified.toml` cannot silently turn an unaudited path into `null` (`✓`).
  - Delete the `EQUATIONS` workaround in `admin/lean_dependencies.py:55-69`, add `EllipticCurve` explicitly to `excluded()` (`admin/lean_dependencies.py:117-129`), shrink `admin/lean-reviewed` to modules contributing statement-level definitions, and tighten `validate_reviewed_sources`.
- **Full per-row blocker burndown and primitive `✓`% denominator (`admin/lean_dependencies.py`, `admin/bench-report`, `site/src/lib/verified.ts`):**
  - Record the complete set of unaudited foundation blockers per theorem/row (not just the single lexicographically first blocker), and emit a concise per-architecture `✓`% and top-blocker burndown table highlighting TLS 1.3 session primitives first.
  - Update the published percentage calculation in `site/src/lib/verified.ts:116-143` (`progress` and `site/src/lib/verified.test.ts`, plus any shared filter emitted by `admin/bench-report`) to exclude `rustls-*` integration rows and `Without a DIT guard` repeat rows when counting primitive proof coverage—keeping `quic-header-protection/` in the primitive denominator and preserving all integration and DIT rows in the benchmark tables themselves.
- **Regression tests & refresh:**
  - Extend `admin/test-lean-dependencies` with fixtures verifying: (1) an unaudited axiom inside a deeply nested proof helper still blocks `✓`; (2) a **trusted** axiom used inside a proof body whose statement type names an unaudited definition (e.g., an ungrounded ISA model) still blocks `✓`; (3) a kernel-checked lemma or proof-only helper definition in an unreviewed/VG module using no unaudited axioms does NOT block `✓`; (4) an ungrounded spec or unaudited definition in a theorem's statement blocks `✓`; and (5) a theorem hiding an unaudited dependency behind an undischarged hypothesis fails classification.
  - Replay Lean proofs on Linux (`admin/prove lean`), refresh `benchmarks/lean-proofs.json`, `benchmarks/verified.toml`, `docs/benchmarks.md`, and `benchmarks/report.json`, and run `admin/test-lean-dependencies`, `admin/bench-report-test`, `admin/ledger-test`, `site` tests, and `just ci`.

## Role

- advice - sound two-channel dependency propagation in CIC, hypothesis-discharge checking, and shrinking `admin/lean-reviewed` require careful judgment

## Hosts

- linux - `admin/prove lean` and `admin/kernel-replay.lean` run on Linux (`azure-x64` or `azure-arm`)

## Closes

- [#2159](https://github.com/kixel-ai/rind/issues/2159)

## Related

- [Add trust-boundary CODEOWNERS, s2n-bignum fork guard, upstream metadata, and hash-pinned human review for all non-upstream ✓ foundations](/quest/m1/foundations/codeowners-and-human-reviewed-foundations.md) - protects `admin/lean-reviewed`, `admin/lean_foundations.py`, and evidence files and upgrades module-level `admin/lean-reviewed` to per-declaration `HUMAN_REVIEWED_FOUNDATIONS`
- [Classify per-target spec glue and computing hand models under the unified inventory](/quest/m1/foundations/per-target-spec-glue.md) - classifies statement-level definitions in `Rind.<arch>.*`
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - isolates statement-level definitions from proof scripts on disk
