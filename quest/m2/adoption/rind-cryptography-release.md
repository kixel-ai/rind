# [S] Publish rind_cryptography to pub.dev

## Goal

[rind_cryptography](/rind-dart/cryptography/README.md), the `cryptography`
package's `Cryptography` on rind, is on pub.dev at 0.1.0, and CI publishes its
later versions as [dart-release.yml](/.github/workflows/dart-release.yml) does
rind's.

## Plan

- Its AES-CBC, AES-CTR, and ChaCha20 use rind API newer than rind 0.1.0, so
  it requires rind ^0.1.1, which pub.dev lists since 2026-11-29, published by
  the `rind-dart-v0.1.1` tag's
  [dart-release run](https://github.com/kixel-ai/rind/actions/runs/46233992029).
- Decided 2026-11-24 (maintainer, /quest-run): ✅ the first publish of
  rind_cryptography 0.1.0 and enabling its automated publishing are the
  maintainer's.
- `dart-release.yml` publishes rind_cryptography on a
  `rind-cryptography-v{{version}}` tag, staged as pub.dev receives it,
  without its `pubspec_overrides.yaml` or `hooks` user-define, tested against
  rind from pub.dev, with the run's OIDC token in the `pub.dev` environment.
- Checked 2026-11-29: rind_cryptography 0.1.0, staged that way outside the
  checkout, passes `dart test` and `dart run tool/upstream_test.dart` against
  rind 0.1.1 from pub.dev, and `dart pub publish --dry-run` reports 0
  warnings. Staged inside the checkout, pub skips every file, since the
  repository's `.gitignore` hides the staging directory.

## Waiting

- Maintainer (PC): publish rind_cryptography 0.1.0 to pub.dev by hand, since
  pub.dev creates a new package only from an uploader's account, as it did
  for rind, and its automated publishing works only for a package that
  already exists, so no workflow can take this step. From the repository
  root on `main`, stage the package outside the checkout as
  `dart-release.yml` does: `d=$(mktemp -d) && cp -R rind-dart/cryptography
  "$d/rind_cryptography" && cd "$d/rind_cryptography" && rm -rf
  pubspec_overrides.yaml .dart_tool && yq -i 'del(.hooks)' pubspec.yaml &&
  dart pub publish`. Then, on https://pub.dev/packages/rind_cryptography/admin,
  enable automated publishing from `kixel-ai/rind` for
  `rind-cryptography-v{{version}}` tags in the `pub.dev` environment, and in
  the repository's `pub.dev` environment settings let
  `rind-cryptography-v*` tags deploy (it allows only `rind-dart-v*` as of
  2026-11-29), a change to which refs reach its GitHub
  App key that is the maintainer's to make. Done when
  https://pub.dev/packages/rind_cryptography lists 0.1.0 and its admin page
  shows automated publishing enabled.
