# [M] Trim and deduplicate workspace dev, bench, and test dependencies

## Goal

Eliminate ~35 duplicate and dead crate entries from `Cargo.lock`, `proofs/lakefile.toml`, `deny.toml`, and `supply-chain/config.toml` by aligning `libcrux-*` versions across dev/bench/fuzz crates, removing dead `rind-bench` dependencies, replacing single-use dev-dependencies (`x509-parser`, `flate2`) with already-present workspace crates (`x509-cert`, `ruzstd`), trimming `proptest` default features in two adapters, and cleaning up stale audit/Lakefile entries.

Non-goals: touching `fips205 0.5` (left to draft PR [kixel-ai/rind#2739](https://github.com/kixel-ai/rind/pull/2739), `feat!: remove SLH-DSA`), removing `shake 0.1` from `admin/spec-tests` (`sha3 0.12` moved `Shake128`/`Shake256` into `shake`, and `hpke`/`ml-dsa`/`ml-kem`/`slh-dsa`/`x-wing` pull `shake` anyway), modifying published runtime dependencies (covered by [delete-libcrux-and-cfg-if-from-rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) and [trim-published-adapter-deps](/quest/m4/trim-published-adapter-deps.md)), or changing `rind`'s public API.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` dependency audit): ✅ bundle workspace dev/bench/test duplicate cuts and audit/Lakefile hygiene together while leaving `fips205` to [kixel-ai/rind#2739](https://github.com/kixel-ai/rind/pull/2739) (rejected: dropping `fips205` independently before `#2739` resolves).

Implementation:

1. **Align `libcrux-*` versions across `rind-bench`, `rind-tests`, and `fuzz`**:
   - Align `libcrux-chacha20poly1305`, `libcrux-ed25519`, `libcrux-ecdh`, `libcrux-ml-kem`, `libcrux-ml-dsa`, `libcrux-sha2`, `libcrux-sha3`, and related `libcrux-*` dev/bench/fuzz dependencies to the current releases already pulled by `hpke-rs 0.8.2` (cutting ~25 duplicate crate versions in `Cargo.lock`, including duplicate `crabgrind 0.3.1`, `bindgen 0.72.1`, `itertools 0.13.0`, and `shlex 1.3.0`).
2. **Delete dead `rind-bench` dependencies**:
   - Remove unused `proptest`, `serde`, and `serde_json` from `rind-bench/Cargo.toml`, and drop `hex`'s `serde` feature (only 2 const hex strings in `rind-bench/benches/p521.rs:37,41` use `hex`).
3. **Replace single-use dev/test dependencies with existing workspace crates**:
   - `rind-str0m`: replace `x509-parser 0.18` (`rind-str0m/tests/rtc.rs:424`) with `x509-cert` (already in `Cargo.lock`), dropping `asn1-rs*`, `der-parser`, `oid-registry`, `rusticata-macros`, and duplicate `nom 7`, `num-bigint 0.4`, and `synstructure 0.13`.
   - `rind` dev-dep `flate2`: recompress the 3 CCTV `.txt.gz` vector fixtures to `.zst`, update `rind/src/high/kem.rs:721` and `admin/sync-vectors:268-270` to read `.zst` via already-present `ruzstd`, and remove `flate2` (dropping 5 crates).
4. **Trim `proptest` default features**:
   - Set `default-features = false, features = ["std", "bit-set"]` on `proptest` in `rind-aws-lc-rs/Cargo.toml:111` and `rind-ring/Cargo.toml:75` (matching `rind` and `rind-tests`), dropping `rusty-fork`, `tempfile`, and `wait-timeout` from their test builds.
5. **Lakefile and audit hygiene**:
   - Delete the dead `[[lean_exe]] spec-server` stanza in `proofs/lakefile.toml:74-76` (`admin/prove:2628-2639` builds `spec-server` exclusively from `proofs/spec/lakefile.toml`).
   - Delete the stale `RUSTSEC-2026-0387` ignore entry in `deny.toml:19` (`crypto-bigint 0.5` and `elliptic-curve 0.13` are no longer in `Cargo.lock`).
   - Prune the 7 stale `cargo-vet` exemption versions in `supply-chain/config.toml` (verified via `cargo vet`).
6. **Verify**:
   - Run `just ci`, `cargo vet`, `cargo deny check`, `cargo check -p rind-bench --benches`, and `cargo check --manifest-path fuzz/Cargo.toml`.

## Related

- [Delete libcrux-hacl-rs, libcrux-macros, and cfg-if from rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) - deletes `libcrux-hacl-rs`/`libcrux-macros` from `rind`
- [Delete crabgrind and use internal Valgrind client requests](/quest/m2/delete-crabgrind.md) - deletes workspace `crabgrind` usage
- [Trim published adapter dependencies across rind adapters](/quest/m4/trim-published-adapter-deps.md) - trims published adapter runtime deps
- [kixel-ai/rind#2739](https://github.com/kixel-ai/rind/pull/2739) - draft PR removing SLH-DSA (owns `fips205 0.5`)
