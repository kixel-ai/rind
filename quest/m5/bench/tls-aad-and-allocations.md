# [XS] Use 5-byte TLS 1.3 AAD in benchmarks and keep handshake allocation prose in sync

## Goal

`rind-bench/benches/common/mod.rs` seals its TLS AEAD rows under TLS 1.3's actual 5-byte record AAD (`&[0; 5]`) instead of 32 bytes, and `admin/bench-report`'s handshake allocation figure stays verified against `rind-rustls/tests/allocations.rs` (no stale hardcoded `245`).

Non-goals: running a full multi-host benchmark refresh now (owned by [bench-report-refresh](/quest/m1/bench-report-refresh.md), whose pre-0.6.0 successor requires this quest) or adding separate 32-byte AAD rows.

## Plan

Planned 2026-12-12 (maintainer, `/quest-plan`): ✅ change `AAD` from 32 B to 5 B in place ahead of the 0.6 benchmark refresh, and keep `admin/bench-report`'s handshake allocation count synced with `rind-rustls/tests/allocations.rs` (rejected: keeping 32 B and adding separate 5 B TLS rows; dropping).

- Change `pub const AAD: &[u8]` in `rind-bench/benches/common/mod.rs:133` from `&[0; 32]` to `&[0; 5]`, update the doc comment at lines 138–141 (`32 B` -> `5 B`), and check `rind-bench/benches/aead_sealer.rs` and any `admin/bench-report` prose mentioning 32-byte AAD.
- Update `admin/bench-report:3116`'s handshake allocation sentence so it no longer hardcodes the stale `245`: note clearly whether the reported number includes or excludes ML-KEM's allocations (`rind-rustls/tests/allocations.rs:141` pins `207` excluding `mlkem768()`), and derive the number from `rind-rustls/tests/allocations.rs` (or assert equality in `admin/bench-report-test` / `rind-rustls/tests/allocations.rs`) so future allocation changes cannot silently drift the report.
- Run `cargo bench --no-run -p rind-bench`, `admin/bench-report-test`, and `just ci`.

## Related

- [Benchmark report refresh, to earn the strict ✓ marks and unblock the announcements](/quest/m1/bench-report-refresh.md) - its pre-0.6.0 successor requires this quest and picks up the 5-byte AAD measurements on all hosts
- [Borrow ML-KEM encapsulation key bytes in rind-rustls](/quest/m5/speed/rustls-mlkem-borrow-pub-key.md) - may reduce handshake allocations by 1
