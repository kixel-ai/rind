# [S] armv7's HOL Light proofs share one copy of the code-read lemmas

## Goal

`proofs/hol-light/armv7/vpaes_encrypt.ml`, `sha1_armv4.ml`, `sha256_armv4.ml`, and `sha512_armv4.ml` reuse `proofs/hol-light/armv7/lib.ml`'s shared code-read lemmas instead of maintaining duplicate copies, with identical exported theorem statements and passing `admin/prove hol-light armv7`.

## Plan

Follow-up from [kixel-ai/rind#1294](https://github.com/kixel-ai/rind/pull/1294), which creates `proofs/hol-light/armv7/lib.ml` with shared 128-bit, block, flag, and code-read helpers (`LOADED_BYTES64`). Currently `vpaes_encrypt.ml`, `sha1_armv4.ml`, `sha256_armv4.ml`, and `sha512_armv4.ml` each define their own copies (`VPAES_LOADED_BYTES64`, `SHA256_LOADED_BYTES64`, `SHA512_LOADED_BYTES64`, `SHA1_LOADED_BYTES32`, `SHA256_LOADED_BYTES32`, and `*_READ_BYTELIST_EQ_BYTES`).

- Add `needs "armv7/lib.ml";;` to `vpaes_encrypt.ml`, `sha1_armv4.ml`, `sha256_armv4.ml`, and `sha512_armv4.ml`, move `SHA256_LOADED_BYTES32` and the shared `READ_BYTELIST_EQ_BYTES` lemmas into `lib.ml` as single copies, replace duplicate uses, and delete the local copies (retaining any local corollary where a caller needs a distinct premise).
- In `sha1_armv4.ml`, also replace `SHA1_MEMACCESS_NIL`, `SHA1_MEMACCESS_TAC`, and `SHA1_MEMACCESS_WIDEN_TAC` with `lib.ml`'s `MEMACCESS_INBOUNDS_NIL`, `AARCH32_LOOP_MEMACCESS_TAC`, and `AARCH32_MEMACCESS_WEAKEN_TAC`, keeping the rewrite that discharges the NEON routine's skipped zero-length load.
- Replay `admin/prove hol-light armv7` in a clean session and confirm exported theorem statements and `check_axioms ()` are unchanged.

## Closes

- [#1466](https://github.com/kixel-ai/rind/issues/1466)
