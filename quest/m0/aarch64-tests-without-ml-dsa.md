# [XS] Build rind's aarch64 tests without the ml-dsa feature

## Goal

`cargo test -p rind --no-default-features` compiles on aarch64, so `just ci`'s `rs-extended` task passes on aarch64 hosts. Today `rind/src/low/tests.rs`'s aarch64 case list calls `mldsa_rej_uniform_vartime::mldsa_rej_uniform_vartime`, whose module `rind/src/low/aarch64/mod.rs` declares only under `feature = "ml-dsa"`, so the lib test fails with E0433 (found by `just ci` on an aarch64 host in [kixel-ai/rind#1902](https://github.com/kixel-ai/rind/pull/1902), which touches no Rust code).

## Plan

Gate that case on `feature = "ml-dsa"` as the module is, checking the x86_64 list for the same pattern, and run `rs-extended` on an aarch64 host.
