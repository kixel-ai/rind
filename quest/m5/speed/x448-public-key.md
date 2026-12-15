# [M] Speed up X448 public-key derivation on Apple silicon

## Goal

Bring the full X448 exchange within 10% of OpenSSL on the M5 Pro without slowing agreement or the other report hosts, or document the measured trade-off that prevents it.

## Plan

[Agreement measurements](https://github.com/kixel-ai/rind/pull/1969) put the full exchange at 114.8 µs against OpenSSL's 82.7 µs on the M5 Pro, even though agreement with prepared keys took 57.0 against 62.3 µs. The full row includes key generation. Rind derives the public key with the variable-base ladder at u = 5.

- Profile public-key derivation separately. Compare specializing the constant product with a fixed-base implementation, considering table size and reuse with Ed448.
- Check the full exchange on Apple silicon and both Arrow Lake core types. Keep RFC 7748 clamping, independent differential tests, ctgrind and the proof scope in sync.

## Related

- [Ed448](/quest/m4/adoption/curve448/ed448.md) - shares the field
- [X448 proof](/quest/m2/verified/x448.md) - covers the ladder
