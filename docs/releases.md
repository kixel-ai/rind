# Releases

`just ci` runs `sh/semver.sh` over each published crate a PR changes ([docs/stability.md](stability.md#checked-before-every-release)): a breaking change to `rind` needs `!` in the PR title, and an adapter's needs `!` with the adapter's name as the scope, as in `fix(rind-ring)!:`, or a move to its upstream's next breaking release.
A PR with any `!` also sets the next version of every adapter it changes by hand (its next patch, or its upstream's next breaking release), even when the adapter only follows a rind rename; a version already newer than the adapter's latest release tag stands.

`release-pr.yml` has release-plz open or refresh a release PR from `main` once a day, and publishing happens only when that PR merges. To refresh it sooner, run `gh workflow run release-pr.yml --ref main`.
release-plz manages crate versions, with the manual bumps described below.
Correct a release's notes on `main`, never with a commit on the release PR's branch: release-plz force-pushes a PR it alone wrote, but closes one carrying a commit of anyone else's and opens a new PR without it, which happens on each refresh after `main` changes a crate, so every correction would be pushed again and `just release-check` rerun.
Release-plz regenerates the notes from commit titles on every run, so a correction is input to that: a pattern in `.release-plz.toml`'s `[changelog]` that rewrites an entry's title (release-plz runs each twice, so a pattern must not match its own output), a `commit_parsers` entry that skips one, or a migration note in its `body` template, keyed on the crate and version. Setting any of those keys replaces release-plz's default for it, so restate the default's own entries beside the correction.
Delete an entry once its release ships.
It creates a GitHub Release for each tag it pushes, with its changelog entry as the body, and only rind's marked latest.
If creating one fails, the release job stops there and alerts, leaving later crates undone. Rerun the failed `Release` run, which finishes them but skips the tag already pushed, then create that tag's Release by hand with `gh release create <tag> --verify-tag --latest=false --title <tag> --notes-file <its CHANGELOG.md entry>`, passing `--latest` for rind's.
A rerun uses the workflow and scripts as of the release's commit, so when one of them caused the failure, land the fix, then run `gh workflow run release.yml --ref main -f before=<the release commit's parent>`. That run publishes any crate the release left undone.
The publish job hashes the `cargo package` archive and uses that digest to check the crates.io download immediately after Cargo succeeds. It attests the verified archives in the same job, including on a partial release. A missing attestation fails the job after release-plz has finished creating tags and GitHub Releases for its successful publishes.
Rerunning the job cannot sign a crate an earlier attempt published, since release-plz skips that version and the publisher's digest stayed in that attempt's runner, so the rerun passes with it unsigned.
If a crate published but its attestation failed transiently (an index timeout, a download or signing failure, or a cancellation before signing), dispatch `gh workflow run crate-attest.yml --ref main -f crate=<crate>@<version>`. That separate workflow verifies the already-published archive against its crates.io index checksum, refuses one built from a commit off `main`'s first-parent history, and attests it under a registry-verification predicate, which records the check and claims nothing about who built the archive.
If the error says the crates.io checksum differs from the publisher's archive, crates.io holds bytes the release did not package: investigate before attesting anything.

A release PR merges only after `just release-check` passes at its head, so nothing publishes that the full suite has not passed.
It dispatches every suite `nightly.yml` and `weekly.yml` call except `bench` on the PR's branch, so each runs its whole scheduled matrix on the head, and waits for them all, which takes as long as the slowest.
For Lean, `release_check=true` keeps full verification on a cache miss. A cold hosted run can exceed six hours and a timeout fails the release check.
An agent merging a release PR, as `/quest-merge` does, runs it first.
It records the result as the `release-check` status on the head the runs tested, so a release-plz update to the PR needs a new run.
A release PR that raises rind's minor version also waits for a refresh of the benchmark report (maintainer, 2026-11-09), planned as a quest from the `bench-report-refresh` quest's last version in git history and run as [Updating this report](benchmarks.md#updating-this-report) describes, so the report measures what ships.
`just ci` fails a scheduled suite that a dispatch would not run whole.
Before a release PR's commit publishes, `release.yml`'s Proofs job waits for a `prove` run on `main` with the commit's inputs to pass (`sh/release-proved.sh`): that run checked the bytes, the cosimulation, and every Lean and HOL Light proof of the released code that main had not passed on the same inputs, and its `lean` job passed. The release push's `lean` job reuses a scheduled run's verdict when no Lean input changed since then, and otherwise checks strictly for about two hours (four with a cold Lake build). If the matching run passed without `lean`, or the Proofs job timed out first, dispatch `prove` on `main` while its prove inputs are still the release's, then dispatch `Release` with `-f before=<the failed run's BEFORE>`. A rerun keeps the failed run's commit, so it never sees the new `prove` run. A failure there stops the release and alerts. After a flake, rerun that `prove` run's failed jobs, then the failed `Release` run; a real failure needs a fix on main and a new release PR.

Each published `rind-<consumer>` adapter's version begins with the breaking part of the upstream version it adapts (major.minor below 1.0, major from 1.0 on), so rind-rustls 0.23.x adapts rustls 0.23; the rest of the version is the adapter's own.
`sh/adapter-versions.sh`, in `just ci`, fails when the two drift.
An adapter's API is its upstream's, so it changes only with upstream's; the PR that moves an adapter to upstream's next breaking release sets the adapter's version to match.
release-plz cannot cap a bump: a breaking change it finds in an adapter, by cargo-semver-checks or a `!` commit that touches the adapter's files, makes its release PR propose the next breaking version, which that check then fails. `sh/semver.sh` catches the `!` in the PR that carries it.
A change that restores upstream's API fixes a bug: set its patch version by hand, and the maintainer yanks the divergent releases if needed. Hold or revert any other breaking change.
A version set by hand ahead of the published one is kept as is, and the next release PR publishes it.

Before approving a release PR, review the full batch of changes since
each crate's last release tag. If the batch has a breaking change and a
pending version is too low, set the required version on `main` under the
crate's version policy. Check the regenerated release PR.

The release job publishes through crates.io trusted publishing, so no registry token is stored: crates.io issues a short-lived token only to `release.yml` running in the `publish` environment, which only `main` can deploy to.
Trusted publishing cannot create a crate, so the maintainer publishes a new crate's first version by hand from `main` before the release PR that would publish it merges.
Use a crates.io token scoped to `publish-new` for that crate name with a short expiry, never stored as a secret, and revoke it afterwards.
Push the tag release-plz would have made, `<crate>-v<version>` at the commit it was published from, since release-plz diffs the crate's next release, and links its notes, from that tag.
Then add the crate's trusted publisher for `release.yml` and the `publish` environment, so release-plz publishes every later version, and turn on its crates.io "require trusted publishing" setting, as every published rind crate has, so no API token can publish it.
