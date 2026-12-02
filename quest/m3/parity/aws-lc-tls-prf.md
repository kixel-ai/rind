# [S] rind-aws-lc-rs offers the TLS 1.2 PRF

## Goal

rind-aws-lc-rs offers aws-lc-rs's `tls_prf` module, so rustls's `aws_lc_rs`
provider with its default `tls12` feature builds on the aws-lc-rs patch.
rustls enables both by default, so today most trees that reach rustls's
aws-lc-rs provider (found 2026-12-01 through sigstore 0.14, tough 0.24, and
instant-acme 0.8) fail to build on the patch with
``unresolved import `aws_lc_rs::tls_prf` ``.

## Plan

- Port the PRF (RFC 5246 section 5, plus the extended master secret label)
  onto rind's HMAC, offering exactly aws-lc-rs's `tls_prf::{Secret, Algorithm, P_SHA256,
  P_SHA384, P_SHA512}` items, wiping `Secret` on drop.
- Test against aws-lc-rs differentially and against the PRF vectors that
  exist; add `tls12` to `patch/fixture`'s rustls features, and remove
  `tls_prf` from rind-aws-lc-rs's README and MIGRATING.md.
- Then build sigstore, tough, and instant-acme 0.8 on the aws-lc-rs patch
  and update their MIGRATING.md rows, which still read Unsupported.

## Waiting

- Maintainer: rustls's aws-lc-rs provider with its default `tls12` feature
  needs aws-lc-rs's `tls_prf`, which rind-aws-lc-rs leaves out, so a binary
  that patches aws-lc-rs fails to build wherever a dependency enables
  rustls's defaults. Should rind-aws-lc-rs offer it?
  - Offer `tls_prf` (Recommended) - rustls's defaults then build on the patch, at the cost of one more legacy KDF in the adapter
  - Leave it out - MIGRATE.md tells such trees to turn off rustls's `tls12` or move to its `ring` feature with the ring patch, which many dependencies do not expose
