# [S] Advance mlkem-native's compression proof pin

## Goal

The aarch64 and x86_64 ML-KEM compression proof bindings agree with mlkem-native's proof inputs at `e03f864b` or later.

## Plan

The aarch64 importer reproduced the same routines and table in [the December 12 audit](https://github.com/kixel-ai/rind/pull/1882). Upstream moved s2n-bignum and HOL Light underneath the proof traces, including [the HOL Light pin update](https://github.com/pq-code-package/mlkem-native/commit/dca975de). Check the compression theorems with upstream's proof environment, regenerate the x86_64 axiom declarations, synchronize the source links and importer pin, then run `admin/prove bytes` and ML-KEM tests on both architectures.
