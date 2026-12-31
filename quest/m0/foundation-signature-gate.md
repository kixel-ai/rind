# [M] Delete dead AWAITING_HUMAN_REVIEW machinery and enforce cryptographic foundation signatures

## Goal

Remove all dead `AWAITING_HUMAN_REVIEW` code left behind after [#3194](https://github.com/kixel-ai/rind/pull/3194) signed all 122 live-`✓` foundations and emptied the list, and replace the prose-only `HUMAN_REVIEWED_FOUNDATIONS` / `AUDITED_FOUNDATIONS` / `VENDORED_UPSTREAM` / `PINNED_UPSTREAM` guard with an offline-verifiable cryptographic maintainer signature checked mechanically by `admin/ledger` in `just ci` and from the trusted merge base in `queue-build.yml`:

- Delete `AWAITING_HUMAN_REVIEW` and all code, tests, ratchet logic, and site rendering that read it (`admin/lean_foundations.py`, `admin/bench-report`, `admin/bench-report-test`, `admin/lean_dependencies.py`, `admin/ledger`, `admin/ledger-test`, `sh/tasks/ledger-ratchet.sh`, `site/src/pages/rigor/reviews.astro`, `CONTRIBUTING.md`, and `quest/m0/release-gate.md`).
- Verify a committed offline `@kixelated` SSH signature (`admin/foundations.sig`, `ssh-keygen -Y verify` against a pinned `admin/foundations.allowed_signers`) over a canonical payload containing a strictly monotonic `epoch` counter plus `AUDITED_FOUNDATIONS`, `HUMAN_REVIEWED_FOUNDATIONS`, `VENDORED_UPSTREAM`, and `PINNED_UPSTREAM` in `admin/ledger check` (PR-tier `[tests.ledger]`), `sh/tasks/ledger-ratchet.sh` (`[tests.ledger-ratchet]`), and a base-pinned step in `.github/workflows/queue-build.yml`.
- Fail loud in CI and the merge queue whenever any PR adds, edits, or re-hashes `HUMAN_REVIEWED_FOUNDATIONS`, `AUDITED_FOUNDATIONS`, `VENDORED_UPSTREAM`, or `PINNED_UPSTREAM` without a valid signature at a strictly higher `epoch` (blocking replay of older revoked signatures), modifies `admin/foundations.allowed_signers` without a key-rotation signature valid under the merge-base's key, or edits the candidate's copy of the verifier to bypass the check—with negative tests proving every forgery, replay, and tampering case is rejected.

Non-goals: reintroducing `.github/CODEOWNERS` (dropped in [#3081](https://github.com/kixel-ai/rind/pull/3081) to eliminate routine PR ceremony), requiring a separate GitHub bot token to open signing PRs (waived on `#3194`), or signing additional unaudited foundations (owned by [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)).

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` vision/agents audit): ✅ delete dead `AWAITING_HUMAN_REVIEW` code, close the completed `maintainer-review-current-checkmarks` quest, and add an offline cryptographic maintainer-signature gate (`ssh-keygen -Y verify` in `admin/ledger` + `queue-build.yml`) protecting `HUMAN_REVIEWED_FOUNDATIONS`, `AUDITED_FOUNDATIONS`, `VENDORED_UPSTREAM`, and `PINNED_UPSTREAM` without `.github/CODEOWNERS` or bot-PR token ceremony (rejected: GitHub API approval check keeping bot-PR flow; leaving `HUMAN_REVIEWED_FOUNDATIONS` prose-only; dropping).

Amended 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ pause this quest behind [PR #3224](https://github.com/kixel-ai/rind/pull/3224) via `## Waiting` so no agent builds the rejected SSH-signing machinery while `#3224` is open (PR `#3224` retires `HUMAN_REVIEWED_FOUNDATIONS` signing, removes dead `AWAITING_HUMAN_REVIEW` code, and deletes this quest; only build this gate if `#3224` is closed unmerged).

Implementation steps:

1. **Delete dead `AWAITING_HUMAN_REVIEW` machinery:**
   - Remove `AWAITING_HUMAN_REVIEW`, `check_awaiting()`, and its comment from `admin/lean_foundations.py`, and remove all `awaiting` handling in `admin/bench-report`, `admin/bench-report-test`, `admin/lean_dependencies.py`, `admin/ledger`, `admin/ledger-test`, and `site/src/pages/rigor/reviews.astro`.
   - Remove `AWAITING_HUMAN_REVIEW` mentions from `CONTRIBUTING.md` and `quest/m0/release-gate.md`.
2. **Add offline cryptographic signature verification (`ssh-keygen -Y verify`) with anti-replay epoch and base-pinned queue check:**
   - Write a standalone verifier `admin/verify_foundations_sig.py` that reads `AUDITED_FOUNDATIONS`, `HUMAN_REVIEWED_FOUNDATIONS`, `VENDORED_UPSTREAM`, and `PINNED_UPSTREAM` without executing candidate Python—either by moving the four tables into a pure data file (`admin/foundations.toml`/JSON) loaded by `admin/lean_foundations.py` or by extracting them via Python `ast` while rejecting any rebinding, augmented assignment (`+=`), or mutation of those names anywhere in `admin/lean_foundations.py`—and serializes them deterministically alongside a monotonic integer `epoch` (in `admin/foundations.meta.json`, ignoring comments/whitespace so formatting-only edits never void signatures while any trust-base edit changes the signed bytes).
   - Commit `@kixelated`'s pinned SSH signing public key in `admin/foundations.allowed_signers` (namespace `rind-foundations`), `admin/foundations.meta.json` (`epoch: 1`), and the detached signature in `admin/foundations.sig`; ensure `openssh` is present in `devShells.default` in `flake.nix` if not already guaranteed on every Linux/macOS runner.
   - Wire `admin/ledger check` (PR-tier `[tests.ledger]`) to call `admin/verify_foundations_sig.py`, and wire `admin/ledger ratchet <base>` (`[tests.ledger-ratchet]`) to enforce: (a) whenever any signed table differs from `<base>`, the candidate's signed `epoch` is strictly greater than `<base>`'s signed `epoch` (and `>=` when unchanged), preventing replay of older revoked `(tables, sig)` pairs; and (b) any change to `admin/foundations.allowed_signers` carries a key-rotation signature over the new `allowed_signers` and strictly higher `epoch` that verifies under `<base>`'s `allowed_signers`.
   - Add a dedicated step in `.github/workflows/queue-build.yml` (which executes from `main`) that extracts and runs `$BASE`'s copy of `admin/verify_foundations_sig.py` (`git show "$BASE:admin/verify_foundations_sig.py"`) against the candidate tree and `$BASE`'s `allowed_signers` + `epoch`, so no candidate PR can weaken or edit away the verifier.
   - Add a `just sign-foundations` helper (`ssh-keygen -Y sign -n rind-foundations`, incrementing `epoch` automatically) for `@kixelated` to sign locally after reviewing `just foundations`, and update `CONTRIBUTING.md#signed-foundations` and `quest.toml` (`[tests.ledger]` / `[tests.ledger-ratchet]` `paths` and `inputs`).
3. **Negative tests and bootstrap:**
   - Extend `admin/ledger-test` with ephemeral SSH key fixtures verifying that: (a) adding, editing, re-hashing, or mutating/rebinding (e.g., `+=` if Python-hosted) any `HUMAN_REVIEWED_FOUNDATIONS`, `AUDITED_FOUNDATIONS`, `VENDORED_UPSTREAM`, or `PINNED_UPSTREAM` entry without updating `admin/foundations.sig` fails; (b) a signature from an unpinned key or wrong namespace fails; (c) replaying an older valid `(tables, sig)` pair at a lower/equal `epoch` after a revocation fails the ratchet; (d) swapping `admin/foundations.allowed_signers` without base-key authorization fails the ratchet; and (e) running `$BASE`'s extracted verifier still catches tampering even if the candidate modifies `admin/ledger` or `admin/verify_foundations_sig.py`.
   - On the implementation PR, have `@kixelated` supply/verify the pinned key in `admin/foundations.allowed_signers` and run `just sign-foundations` once to sign the live baseline before landing.
   - Verify with `admin/ledger check`, `admin/ledger-test`, `admin/bench-report-test`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - verifies `ssh-keygen -Y` and runs `admin/ledger-test` and `just ci`

## Waiting

- kixel-ai/rind: [PR #3224](https://github.com/kixel-ai/rind/pull/3224) is resolved on `main` (it retires manual `HUMAN_REVIEWED_FOUNDATIONS` signing, removes dead `AWAITING_HUMAN_REVIEW` code, and deletes this quest; only implement this signing gate if PR `#3224` is closed unmerged). Check with `gh pr view 3224 --repo kixel-ai/rind --json state`.

## Related

- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - uses `just sign-foundations` for subsequent signing batches
- [Add end-to-end ✓ red-team mutation tests](/quest/m1/foundations/checkmark-red-team-mutation-suite.md) - exercises signature rejection end-to-end
- [Gate stable with release-checks.yml and publish from it daily](/quest/m0/release-gate.md) - back-syncs inherit the mechanical signature check automatically
