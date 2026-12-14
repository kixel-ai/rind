# [M] Close the X448 agreement gap on Apple silicon and Arrow Lake

## Goal

Bring X448 agreement, used by HPKE’s `DHKEM_X448_HKDF_SHA512`, within 10% of OpenSSL on the M5 Pro and Arrow Lake E-cores without slowing the other report hosts, or document the measured trade-off that prevents it.

## Plan

Two quiet collections of [the same commit](https://github.com/kixel-ai/rind/commit/c3a8e49407fc0ef33262c8c6e7d8115958852cc1) measured 126.5 and 126.9 µs against OpenSSL's 83.2 and 82.9 µs on `mini`, and 383 and 376 µs against 332 and 331 µs on `desktop` E-cores. The P-cores were within 6% in both runs.

- Profile the whole RFC 7748 ladder alongside OpenSSL. [The original field comparison](/ALGORITHMS.md) measured individual products, so check the cost of carrying into fiat-crypto's tight bounds and the generated code around the ladder steps.
- Compare the fastest constant-time candidate against OpenSSL and the current path on both core types and Apple silicon. Keep the field bounds, differential tests, ctgrind coverage and [proof work](/quest/m2/verified/x448.md) in sync.
