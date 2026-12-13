# [XS] Borrow ML-KEM encapsulation key bytes in rind-rustls

## Goal

`rind-rustls/src/kx_group/mlkem.rs`'s `Active<A>` borrows `self.decaps_key.public_key().as_ref()` directly in `ActiveKeyExchange::pub_key()` instead of cloning the 1,184-byte encapsulation key into a separate `Vec<u8>`, matching classical `KxGroup` (`rind-rustls/src/kx_group.rs:102`), with `rind-rustls/tests/allocations.rs` updated to the lower count if it drops.

Non-goals: eliminating `Hybrid`'s `combined_pub_key: Vec<u8>` concatenation buffer in `rind-rustls/src/kx_group/hybrid.rs`.

## Plan

Planned 2026-12-12 (maintainer, `/quest-plan`): ✅ remove the redundant `encaps_key_bytes: Vec<u8>` allocation in `rind-rustls` (rejected: dropping).

- Drop `encaps_key_bytes: Vec<u8>` from `Active<A>` in `rind-rustls/src/kx_group/mlkem.rs:46-52,85` and return `self.decaps_key.public_key().as_ref()` from `Active::pub_key(&self)`.
- Run `rind-rustls`'s `allocations` test (`cargo nextest run --cargo-profile test-fast -p rind-rustls --test allocations`) and update `EXPECTED` in `rind-rustls/tests/allocations.rs` (and any synced count in `admin/bench-report`) if the handshake allocation count drops by 1.
- Run `just ci` on `rind-rustls`.

## Related

- [Use 5-byte TLS 1.3 AAD in benchmarks and keep handshake allocation prose in sync](/quest/m5/bench/tls-aad-and-allocations.md) - keeps `admin/bench-report`'s allocation prose synced with `allocations.rs`
