# Stability

Versioning, MSRV, release checks, and what 1.0 waits on.

## Versioning and MSRV

- **`rind` below 1.0.** A minor release (such as 0.5 to 0.6) may break the API;
  a patch release adds API and fixes bugs. Each breaking change is noted in the
  changelog and [docs/migrating/guide.md](migrating/guide.md).
- **Minimum supported Rust version.** `rind` targets Rust 1.90. The MSRV rises
  only in a minor release, and only to a Rust release at least about a year old.
  An adapter whose upstream requires a newer Rust declares that version instead.
- **Adapter crates.** Each published `rind-<consumer>` crate tracks the
  breaking version of the upstream crate it adapts (for example, `rind-rustls`
  0.23.x adapts `rustls` 0.23), as [CONTRIBUTING.md](../CONTRIBUTING.md#releases)
  details.

## Checked before every release

- **A break needs a mark.** `sh/semver.sh`, in `just ci` over a PR's diff, runs cargo-semver-checks on each published crate whose source or manifest a branch changes, comparing it with the same crate at the branch's merge-base, not with crates.io, since `main` holds every breaking change the next minor release batches. A break in `rind` fails unless the PR title or a commit subject carries `!` (`feat!: ...`); a break in an adapter fails even then, since an adapter's API is its upstream's, unless the change sets its version to its upstream's next breaking release or carries `!` with the adapter's name as the scope (`fix(rind-ring)!: ...`), as a fix that restores parity with its upstream does. A branch carrying any `!`, whatever its scope, also sets the next version of every adapter it changes by hand, tests or config alone included, whether or not the adapter's API breaks: release-plz reads the `!` as breaking for each crate the commit touches and would otherwise propose a version `sh/adapter-versions.sh` refuses. The gate fails such an adapter unless its version is newer than its latest release tag. A crate new in the branch has no baseline and is skipped. Locally, `PR_TITLE='feat!: ...' just ci` counts a PR title's mark too; the merge queue leaves the check to `just ci` before the PR, and the release review covers the full batch since the last tag.
- **Releases.** release-plz runs cargo-semver-checks when it opens a release PR and proposes the next breaking version for automatically versioned crates when it finds a break. It keeps an unreleased version set by hand. Before approving a release PR, review the full batch since the last release tag and verify any manually set versions cover its breaking changes. `sh/adapter-versions.sh` fails an adapter version that drifts from its upstream's, and `admin/adapter-api` fails an adapter whose API differs from its upstream's. [CONTRIBUTING.md](../CONTRIBUTING.md#releases) has the rest.
- **Rust version.** `rind` and each crate that shares its `rust-version` is built and linted on its declared MSRV in CI (`msrv`). An adapter whose upstream needs a newer Rust is checked on that version instead.

## Before 1.0

1.0 waits on five conditions:

- **One API shape.** The per-algorithm signature modules landed in [kixel-ai/rind#781](https://github.com/kixel-ai/rind/pull/781), and the remaining pre-1.0 / `0.6.0` API cleanup wave is tracked in [quest/m0/verify-pre-1-0-api.md](../quest/m0/verify-pre-1-0-api.md).
- **Consistent key types.** Every key type loads, exports, and names operations the same way ([quest/m0/verify-pre-1-0-api.md](../quest/m0/verify-pre-1-0-api.md)).
- **No planned breaking changes.** Remaining pre-1.0 breaking changes are tracked in [quest/m0/verify-pre-1-0-api.md](../quest/m0/verify-pre-1-0-api.md).
- **An outside audit.** Someone outside the project audits the Phase 1 scope of [docs/audit/scope.md](audit/scope.md), and the report is published. FIPS 140-3 validation is not a requirement.
- **One full minor release without a break.** `rind` ships one full minor release with no breaking change (no change marked `!` that `sh/semver.sh` lets through). 1.0 is that line re-tagged.

## Security backports

Below 1.0, only the latest release gets a security fix. From 1.0, the last minor of the previous major also gets security fixes for 6 months after the new major ships, on a `release/<major>.<minor>` branch that release-plz opens its release PR from. [SECURITY.md](../SECURITY.md#supported-versions) has the policy as users read it.

The automated checks a release already passes—constant time (ctgrind and `ct-vartime`), fuzzing, and the proofs a release waits for—are summarized in [the audit guide](audit/overview.md#checks-and-their-limits).
