# [M] ML-KEM-768 keygen closes the non-AVX-512 and Apple M4 gap without regressing decaps

## Goal

`mlkem768-keygen` closes its 1.20-1.35x gap against `pyca/verified-garbage` on x86_64 without AVX-512 (`nixos`, `desktop`, `ovh-iad`, `ovh-sea`) and Apple silicon (`kixtop`'s M4, `mini`'s M5 Pro) recorded in `benchmarks/gaps.toml`, without regressing `mlkem768-decaps` or `mlkem768-combined` (TLS 1.3 `X25519MLKEM768` handshakes).

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ optimize rind's `kpke_keygen` and decode/transpose `A^T` lazily on decaps so neither keygen nor combined TLS handshakes regress (rejected: switching keygen to VG on non-AVX-512/M4 and accepting VG's slower decaps; keeping the current `gaps.toml` decision).

- Root cause in `rind/src/mid/mlkem.rs`: `DecapKey::kpke_keygen` eagerly allocates a 5.4 KiB `Box<Decoded>` and transposes the sampled `A` matrix (`a_hat.transpose()`) during key generation, plus hashes `ek`, even when the caller only serializes `ek` or before `decaps` runs.
- Profile `kpke_keygen` and `decaps_rind` on Arrow Lake (`desktop`), Zen 3 (`nixos`), and Apple M4 (`kixtop`) to evaluate:
  - avoiding the eager heap allocation and/or matrix transpose during `kpke_keygen` (e.g., keeping `a_hat` untransposed or building `Decoded` lazily on first decaps, and checking whether sampling `A` directly in transposed order or multiplying by `A` without a separate transpose pass wins on both `keygen` and `combined`);
  - verifying `mlkem768-keygen`, `mlkem768-decaps`, `mlkem768-combined`, and `rustls-full-handshake-group/x25519mlkem768` all hold or improve.
- Keep `kpke_keygen`, `decaps_rind`, and `encaps_rind` names and Aeneas-translatable structure intact, replace the `self.ek_pke.decoded.is_some()` dispatch in `decaps_mitigated` (`rind/src/mid/mlkem.rs:477-479`) with an explicit flag so a lazily decoded rind key never falls back to repeated `Self::decode(&dk, true)` (`SampleNTT`) on every decaps, and update any affected `Decoded` / `DecodedHolds` proofs in `proofs/Rind/Aarch64/MlKemEncrypt.lean` and `MlKemSample.lean` so `admin/prove` stays green in the same PR.
- Re-check `ctgrind`, `ct-binsec`, and `rind/tests/zeroing.rs` (whole-value wipe of `DecapKey` and any cached decoded state), and remove the `mlkem768-keygen` entry from `benchmarks/gaps.toml` once closed.

## Related

- [ML-KEM-768's construction is proven](/quest/m4/verified/mlkem-construction.md) - proves `kpke_keygen` and `decaps_rind` in Lean
- [ML-KEM-768 earns the ✓ from pyca/verified-garbage's proof](/quest/m4/verified/mlkem-vg.md) - composes the VG and rind paths
