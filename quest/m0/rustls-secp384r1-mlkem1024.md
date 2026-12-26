# [S] Add SECP384R1MLKEM1024 hybrid key exchange to rind-rustls for rustls 0.23.49 parity

## Goal

`rind-rustls` exposes `kx_group::SECP384R1MLKEM1024` and includes it in `ALL_KX_GROUPS` in the exact order of `rustls 0.23.49`'s `rustls::crypto::aws_lc_rs` provider, restoring item-for-item API parity promised by `rind-rustls/README.md` so downstream consumers using CNSA 2.0 hybrid post-quantum key exchange compile and interoperate cleanly.

Non-goals: adding `SECP384R1MLKEM1024` to `DEFAULT_KX_GROUPS` (upstream `rustls 0.23.49` leaves `DEFAULT_KX_GROUPS` unchanged).

## Plan

Root cause: `rustls 0.23.49` added `NamedGroup::secp384r1MLKEM1024` (`0x11ed`), `rustls::crypto::aws_lc_rs::kx_group::SECP384R1MLKEM1024`, and inserted it into `ALL_KX_GROUPS` right after `SECP256R1MLKEM768` (`rustls-0.23.49/src/crypto/aws_lc_rs/{mod.rs:248,267, pq/mod.rs:41-54}`). `rind-rustls/Cargo.toml:31,49` currently depends on `rustls 0.23.33` (dev-dep `0.23.48`), so `rind-rustls/src/kx_group.rs` omits `SECP384R1MLKEM1024` and `rind-rustls/src/lib.rs:94-103` omits it from `ALL_KX_GROUPS`.

Implementation steps:
1. Bump the `rustls` dependency in `rind-rustls/Cargo.toml` (normal dependency and non-wasm dev-dependency, plus `Cargo.lock`) to `0.23.49` so `rustls::NamedGroup::secp384r1MLKEM1024` is available.
2. In `rind-rustls/src/kx_group/mlkem.rs`, add `impl MlKem1024` constants `ENCAPS_LEN = 1568` and `CIPHERTEXT_LEN = 1568` alongside `MlKem768`'s constants.
3. In `rind-rustls/src/kx_group.rs`, define `pub static SECP384R1MLKEM1024: &dyn SupportedKxGroup` using `hybrid::Hybrid` with `classical: SECP384R1`, `post_quantum: MLKEM1024`, `classical_share_len: 97`, `post_quantum_client_share_len: mlkem::MlKem1024::ENCAPS_LEN`, `post_quantum_server_share_len: mlkem::MlKem1024::CIPHERTEXT_LEN`, `post_quantum_first: false`, and `name: rustls::NamedGroup::secp384r1MLKEM1024`.
4. In `rind-rustls/src/lib.rs:94-103`, insert `kx_group::SECP384R1MLKEM1024` into `ALL_KX_GROUPS` immediately after `kx_group::SECP256R1MLKEM768`, matching `rustls 0.23.49`.
5. Update the hand-written group lists (`README.md:93`, `rind-rustls/src/test.rs:116-119`, `rind-rustls/tests/it/pair.rs:77-80`, and `rind-rustls/tests/it/surfaces.rs:222-231`) and add unit and differential interoperability tests between `rind_rustls::kx_group::SECP384R1MLKEM1024` and `rustls::crypto::aws_lc_rs::kx_group::SECP384R1MLKEM1024` (client and server directions, TLS 1.3 handshake, and invalid share lengths).
6. Verify with `just ci` and `admin/adapter-api`.
