# [XS] Publish rind 0.2.0 and rind_cryptography 0.1.1 to pub.dev

## Goal

pub.dev lists [rind](https://pub.dev/packages/rind) 0.2.0, rind-dart's
per-algorithm libraries, and
[rind_cryptography](https://pub.dev/packages/rind_cryptography) 0.1.1, which
requires it. Until then an app can't depend on both packages: rind_cryptography
0.1.0 requires rind ^0.1.1.

## Plan

- [dart-release.yml](/.github/workflows/dart-release.yml) publishes each
  package from its tag: push `rind-dart-v0.2.0` at the `main` commit that
  made rind-dart 0.2.0, and once pub.dev lists rind 0.2.0, push
  `rind-cryptography-v0.1.1` at the same commit, since that run tests
  rind_cryptography against rind from pub.dev.
- Done when both versions are on pub.dev and both runs passed.

## Waiting

- Maintainer: may an agent push the two release tags, which publish to pub.dev and can't be unpublished?
  - Agent tags both (Recommended) - in order, checking pub.dev between them; as it did for rind-dart-v0.1.1.
  - Maintainer tags both - the agent only checks pub.dev afterwards.
