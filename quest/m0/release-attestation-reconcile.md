# [S] Fail Release when release-plz publishes a crate the CARGO wrapper missed

## Goal

`sh/release.sh` and `.github/workflows/release.yml` fail closed whenever `release-plz release` publishes a crates.io crate that `sh/cargo-publish.sh` did not stage for attestation, without failing on no-op or Git-only releases and while still attesting already-verified subjects on partial failures.

## Plan

- Today `sh/release.sh` stages crate attestations solely through `CARGO=$publish_dir/cargo` (`sh/cargo-publish.sh`, from [kixel-ai/rind#1501](https://github.com/kixel-ai/rind/pull/1501)), and `.github/workflows/release.yml`'s `Fail on missing crate attestations` step checks only for `.missing.*` markers. A `release-plz` update that invokes `cargo` from `PATH` instead of honoring `CARGO` would publish crates unattested while the workflow stays green.
- Prepend `PATH="$publish_dir:$PATH"` alongside `CARGO="$publish_dir/cargo"` in `sh/release.sh` (safe because `sh/release.sh` already resolves `CARGO_PUBLISH_BIN` to an absolute path and `sh/cargo-publish.sh` invokes `"$CARGO_PUBLISH_BIN"` directly), preventing a `PATH`-invoked `cargo` from publishing unattested in the first place.
- As an independent post-run backstop, pass `--output json` to `release-plz release` in `sh/release.sh` and capture its exit status so `set -e` does not exit before recording missing-attestation markers:
  - On a successful `release-plz release`, reconcile the reported published `(name, version)` pairs for each checked-out release commit against the staged subjects in `$CRATE_SUBJECTS`. Filter against the commit's registry-publishable package set (`cargo metadata`'s `publish` field as in `sh/cargo-publish.sh`, plus `.release-plz.toml`'s `git_only`), so Git-only packages (`rind-python`, `rind-openssl`) and no-op commits do not trigger false failures.
  - On missing or unparseable JSON output, on any published registry crate lacking a staged verified archive, or on a mid-run failure where `release-plz` produces no partial JSON (`UPSTREAM.md`), record a `.missing.*` marker in `$CRATE_SUBJECTS` so `.github/workflows/release.yml`'s `Attest published crates` step still attests already-verified subjects before `Fail on missing crate attestations` fails the job.
- Keep existing archive digest and `.cargo_vcs_info.json` source-commit checks unchanged, and never treat crates.io registry presence as build provenance.
- Extend `sh/test-release-attestation.sh` with fixtures for synthetic unaccounted publication (bypassing both `CARGO` and `PATH` wrappers), legitimate Git-only and no-op runs, missing or unparseable JSON output, and partial-failure batches confirming verified subjects are still attested before the job fails.

## Related

- [Verify the Rust package set before publishing its first crate](/quest/m0/release-checks/package-preflight.md) - pre-upload package verification (separate concern)

## Closes

- [#1694](https://github.com/kixel-ai/rind/issues/1694)
