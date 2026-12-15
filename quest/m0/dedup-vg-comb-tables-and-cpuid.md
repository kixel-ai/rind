# [S] Deduplicate VG comb tables and shared x86_64 CPUID decoding

## Goal

Deduplicate the byte-identical P-256 and P-384 VG comb tables across `rind/src/low/{x86_64,aarch64}/vg/` (reclaiming ~2.3 MB of source toward crates.io's 10 MiB `.crate` limit), and share the surviving architectural x86_64 CPUID feature/family decoding between `rind-cpuid/src/main.rs` and `rind/src/low/x86_64/cpu.rs` so `rind-cpuid` cannot drift from `rind`'s runtime detection.

Non-goals: altering `rind/src/low/aarch64/chacha20poly1305.rs:99-108`'s intentional `!cfg!(feature = "__ctgrind")` open-only gate (already covered by `ct_qemu_chacha20poly1305` and `ct_binsec_chacha20_poly1305_vg`), collapsing broader x86_64/aarch64 dispatch tiers ([simplify-cpu-dispatch](/quest/m1/simplify-cpu-dispatch.md)), or pruning VG routines ([prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs.md)).

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ deduplicate `vg_p{256,384}_comb_table.rs` (~2.3 MB source) and share surviving x86_64 CPUID decoding between `rind-cpuid` and `rind` in one fast `m0` PR (dropped: removing `aarch64/chacha20poly1305.rs`'s `open_runs_vg` `__ctgrind` gate, since `ct_qemu_chacha20poly1305` already tests VG's NEON open and VG intentionally branches on the permitted tag-match verdict).

- **Deduplicate VG comb tables (~2.3 MB source):**
  - `rind/src/low/x86_64/vg/vg_p384_comb_table.rs` (42,250 LOC / 1.57 MB) and `rind/src/low/aarch64/vg/vg_p384_comb_table.rs` (1.57 MB) differ by 1 comment line, and `vg_p256_comb_table.rs` (703 KB × 2) is similarly duplicated.
  - Move the shared static tables into one shared `rind/src/low/` module (updating `admin/import-vg`'s `SHARED` map or owned VG files so both architectures reference one shared copy) and verify `admin/vg-bytes`, `admin/structure`, and `admin/regenerate` (if still active) stay green.
- **Deduplicate surviving x86_64 CPUID decoding (`rind-cpuid` vs `rind`):**
  - Share the architectural CPUID feature and vendor/family decoding logic between `rind/src/low/x86_64/cpu.rs` and `rind-cpuid/src/main.rs:10-80` (via a shared `#[path = ...]` helper module, keeping any stepping/model gates decoupled so [simplify-cpu-dispatch](/quest/m1/simplify-cpu-dispatch.md) can prune them cleanly without touching the shared decoder).
- **Validation:** run `just ci`, `admin/vg-bytes`, `cargo run -p rind-cpuid`, and measure `cargo package --list` / compressed `.crate` size before and after.

## Related

- [Simplify x86_64 and aarch64 runtime CPU dispatch to clean monotonic tiers](/quest/m1/simplify-cpu-dispatch.md) - prunes stepping/model gates on top of the shared decoder
- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - further shrinks `low/*/vg/`
