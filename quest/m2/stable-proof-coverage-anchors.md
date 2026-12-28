# [M] Give proof coverage rows stable explicit IDs and direct audit links

## Goal

Give every Rind proof entry in `benchmarks/verified.toml` an explicit, position-independent `id` emitted by `admin/bench-report` and consumed by `site/` and `docs/benchmarks.md`, link `✓` rows in `docs/benchmarks.md` and `site/src/lib/benchmarks.ts` directly to `/verified/<slug>` (matching `site/src/lib/verified.ts`) and non-audit / `?` / `◐` rows to `/verified#<id>`, and cut over cleanly before the correctness announcement without retaining legacy `#proof-N` aliases. Add tests proving that inserting or reordering rows keeps coverage links bound to the same record without disrupting existing `/verified/<slug>` audit routes.

Non-goals: retaining a frozen `#proof-N` alias map for pre-announcement links, deriving anchor keys from mutable display text or operation labels, changing any proof status (`✓` / `?` / `◐`), `HUMAN_REVIEWED_FOUNDATIONS`, or `AWAITING_HUMAN_REVIEW`, or renaming existing `/verified/<slug>` audit URLs.

## Plan

Decided 2026-12-27 (maintainer, issue [#3013](https://github.com/kixel-ai/rind/issues/3013) triage):
- ✅ Add an explicit, position-independent `id` to every Rind entry in `benchmarks/verified.toml` (emitted by `admin/bench-report` and consumed by `site/` and `docs/benchmarks.md`), and link `✓` rows in `docs/benchmarks.md` and `site/src/lib/benchmarks.ts` directly to `/verified/<slug>` (consistent with `site/src/lib/verified.ts`), while non-audit / `?` / `◐` rows link to `/verified#<id>` (rejected: deriving anchor keys from display text or operation names without an explicit `id` in `benchmarks/verified.toml`, which couples URLs to naming and risks collisions across CPU-feature variants and historical entries).
- ✅ Cut over cleanly pre-announcement to canonical stable anchors without retaining a frozen legacy `#proof-N` alias map (rejected: maintaining a permanent ~200-entry frozen `#proof-N` alias table before [the correctness announcement](/quest/m2/correctness-announcement.md) has launched).
- ✅ Decouple visual list numbering (`<ol class="proofs">` / `proofNumber`) from URL fragments (`proofId` / explicit `id`), keeping compact numbered cells (`✓ 7`, `? 7`) readable on `/verified` while every URL fragment and DOM anchor uses the explicit stable `id`.

Evidence:
- `admin/bench-report` (`itertools.count(1)`) and `site/src/lib/benchmarks.ts` (`rindNumbers` / `proofId`) currently compute `#proof-N` from Rind entry position. In commit `b0cd77698` ([kixel-ai/rind#3008](https://github.com/kixel-ai/rind/pull/3008)), inserting 5 portable AES rows shifted portable `x25519-ecdh` from `#proof-164` to `#proof-169`, with portable AES-GCM taking `#proof-164`.
- Once [shard-lean-proofs-and-decouple-derived-docs](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) (open PR [#2886](https://github.com/kixel-ai/rind/pull/2886)) stops regenerating `docs/benchmarks.md` on ordinary proof PRs, ordinal `#proof-N` link drift becomes live on `main` between benchmark refreshes.

Implementation steps:
1. **`benchmarks/verified.toml` schema and backfill**:
   - Document `id` in `benchmarks/verified.toml`'s header comment: required for `library = "rind"` only; immutable, position-independent lowercase kebab-case slug (`^[a-z0-9]+(?:-[a-z0-9]+)*$`); never renumbered or reused when inserting, reordering, or removing rows.
   - Assign explicit, descriptive `id` values to every Rind entry (currently 205 entries: 5 `✓` and 200 `?`), encoding operation family, architecture, and distinguishing CPU/OS/historical qualifier (e.g., `x25519-x86-64-s2n`, `x25519-x86-64-avx512ifma`, `x25519-x86-64-avxifma`, `x25519-aarch64`, `x25519-portable`, `aes-gcm-portable`, `mlkem768-x86-64-avx512vl-legacy`).
   - Give `✓` entries explicit `id`s too so every item in `/verified`'s `<ol class="proofs">` carries a stable anchor and upgrading an entry from `?` to `✓` keeps saved `/verified#<id>` bookmarks valid.
   - Leave all proof statuses, `theorems`, `HUMAN_REVIEWED_FOUNDATIONS`, and `AWAITING_HUMAN_REVIEW` untouched.
2. **`admin/bench-report` validation and rendering**:
   - In `load_verified()`, allow `"id"`, require it on every `library == "rind"` entry, and reject it on non-Rind entries. Validate lowercase kebab-case `^[a-z0-9]+(?:-[a-z0-9]+)*$`, reject legacy ordinal shapes (`^proof-\d+$`) so a new entry can never claim an old numeric anchor, reject static `/verified` page section IDs (`coverage`, `legend`, `summary`, `operations`, `proofs`), and fail loudly on duplicate `id`s (across all shards if `benchmarks/verified/*.toml` lands first).
   - Extract a shared `audit_slug(entry)` helper from `proof_audit()` so `proof_audit()` and `report()` produce identical `/verified/<slug>` paths without changing existing audit URLs (`x25519-aarch64`, `md5-any-architecture`, `sha-3-x86-64`, `sha-3-aarch64`, `sha-3-portable`).
   - In `site_data()`, emit `"id": e["id"]` on each Rind entry in `data["verified"]` while keeping `data["audits"]` (`slug` and `index`) unchanged.
   - In `report()`'s `## Verified code` table, remove `itertools.count(1)`: link `✓` Rind entries with an audit slug to `https://rind.kixel.me/verified/<slug>` and non-audit Rind entries (`?`, `◐`, or synthetic entries without an audit) to `https://rind.kixel.me/verified#<id>`. Because committed `docs/benchmarks.md` never sees replay state (`render` rejects `--replay` without `--site`), this depends on [preserve-verified-audit-urls-on-demotion](/quest/m2/preserve-verified-audit-urls-on-demotion.md) keeping `/verified/<slug>` pages alive on demotion so committed links never 404.
   - Run `admin/bench-report render` to cut `docs/benchmarks.md` over cleanly to the new links.
3. **`site/` consumers and anchor-collision guard**:
   - `site/src/lib/benchmarks.ts`: add `id?: string` to `Report["verified"][number]`; change `proofId(index)` to read `report.verified[index].id` (throwing if missing/non-Rind); build `auditFor(index)` from `report.audits` and update `proofHref(index)` so audited `✓` entries link to `/verified/${audit.slug}`, non-audit Rind entries link to `/verified#${proofId(index)}`, and non-Rind entries link to `report.verified[index].link`.
   - Keep `proofNumber(index)` strictly for visual `<ol class="proofs">` numbering on `/verified` (`site/src/lib/verified.ts`, `site/src/pages/verified.astro`), decoupled from URL fragments (`proofId`).
   - Verify every consumer inherits the stable links cleanly: `site/src/lib/verified.ts` (`proofId`, `proofNumber`, `proofHref`, `markdown()` `<a id="...">`), `site/src/pages/verified.astro` (grid links, `<li id={v.proofId(p.index)}>`, audit link), `site/src/lib/matrix.ts` (and `site/src/components/Matrix.svelte`), `site/src/components/Times.astro`, and `site/src/lib/pages.ts`'s `twin()` link rebasing (`/verified#<id>` → `/verified.md#<id>`, `/verified/<slug>` → `/verified/<slug>.md`).
   - In `site/scripts/check.ts`, fail if any built HTML or Markdown page defines duplicate `id` attributes (preventing future `verified.toml` `id`s from colliding with static `/verified` headings or section anchors).
4. **Tests and validation**:
   - `admin/bench-report-test`: update synthetic Rind fixtures (`VERIFIED` and existing `#proof-1` assertion) to provide explicit `id`s; add unit tests for `load_verified()` validation (missing Rind `id`, forbidden non-Rind `id`, duplicate `id`, invalid characters, `proof-<digits>` rejection, reserved anchor rejection) and stability tests verifying that inserting a row before an existing entry or reordering entries keeps both `docs/benchmarks.md` links and `site_data()`'s `verified[*]["id"]` / `audits[*]["slug"]` bound to the exact same record (covering both `✓` → `/verified/<slug>` and `?`/`◐` → `/verified#<id>`).
   - `site/src/lib/verified.test.ts` and `site/src/lib/benchmarks.test.ts`: assert `proofId` returns the explicit `id` (never `proof-N`), `proofHref` in both `benchmarks.ts` and `verified.ts` routes `✓` rows to `/verified/<slug>` and non-audit Rind rows to `/verified#<id>` / `#<id>` while external libraries still use `link`, visual `proofNumber` stays decoupled from `proofId`, existing `/verified/<slug>` audit pages stay intact, and demoted replays keep `/verified/<slug>` links valid (falling back to `/verified#<id>` / `#<id>` only if no audit entry exists).
   - Run `admin/bench-report-test`, `admin/bench-report check` (and `render`), `sh/site.sh`, and `just ci`.
5. **CODEOWNERS approval**:
   - Both `/admin/bench-report` and `/benchmarks/verified.toml` are owned by `@kixelated` in `.github/CODEOWNERS`. Per [CONTRIBUTING.md#signed-foundations](/CONTRIBUTING.md#signed-foundations), a bot account must open the implementation PR (since GitHub does not permit self-approval) and `@kixelated`'s approval must be requested before queueing it.

## Required

- [Keep verified audit pages alive with a DEMOTED or STALE banner on replay failures](/quest/m2/preserve-verified-audit-urls-on-demotion.md) - committed `docs/benchmarks.md` renders without replay state and links `✓` rows directly to `/verified/<slug>`, so those audit pages must stay live during replay demotion to avoid 404s

## Closes

- https://github.com/kixel-ai/rind/issues/3013

## Related

- [The correctness post and rind.kixel.me are announced](/quest/m2/correctness-announcement.md) - clean pre-announcement cutover without legacy `#proof-N` aliases should land before the announcement publishes coverage links
- [Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) - decoupling `docs/benchmarks.md` from proof PRs makes ordinal `#proof-N` link drift live between refreshes (independent; can land in either order)
- [Shard benchmarks/verified.toml by family and inline hand-model quotes](/quest/m0/proof-ergonomics/shard-verified-foundations-and-inline-quotes.md) - also touches `benchmarks/verified.toml` and `load_verified()` (independent; if sharded first, enforce `id` uniqueness across `benchmarks/verified/*.toml`)
