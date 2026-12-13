# [XS] AArch64 tests compile without ML-DSA

## Goal

`CHECK_MODULES=rs-extended just ci` passes on AArch64 with and without default features. During [the ARMv7 AES review](https://github.com/kixel-ai/rind/pull/1858), the no-default-features test build failed with E0433 at `rind/src/low/tests.rs:258`. The AArch64 `rej_uniform` test added in [the wrapper split](https://github.com/kixel-ai/rind/pull/1732) calls `mldsa_rej_uniform_vartime` unconditionally. Gate that case on `ml-dsa` just like its module in `rind/src/low/aarch64/mod.rs`, keeping the other wrapper checks active in both builds.
