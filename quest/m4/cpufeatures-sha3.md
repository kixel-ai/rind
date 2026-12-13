# [XS] ctgrind builds the oracle's Keccak with its default backend

## Goal

`admin/ctgrind` no longer passes `--cfg keccak_backend="soft"`, and the aarch64 release ctgrind jobs pass `high::kem::tests::crosscheck`. The `UPSTREAM.md` entry "cpufeatures reports SHA3 from SHA-512 alone" goes.

## Plan

cpufeatures reports `sha3` on aarch64 Linux from `HWCAP_SHA512` alone through 0.3.1 ([RustCrypto/utils#1627](https://github.com/RustCrypto/utils/issues/1627)); [RustCrypto/utils#1565](https://github.com/RustCrypto/utils/pull/1565) fixed it on master. [cpufeatures 0.3.2](https://github.com/RustCrypto/utils/pull/1633) carries the fix. The workspace locks cpufeatures 0.3.2. Drop the flag and its comment, and run the entry's reproduction on an arm64 Linux host.
