# [M] ML-KEM-768 keygen closes the non-AVX-512 and Apple M4 gap without regressing decaps

## Goal

`mlkem768-keygen` closes its 1.20-1.35x gap against `pyca/verified-garbage` on x86_64 without AVX-512 (`nixos`, `desktop`, `ovh-iad`, `ovh-sea`) and Apple silicon (`kixtop`'s M4, `mini`'s M5 Pro) recorded in `benchmarks/gaps.toml`, without regressing `mlkem768-decaps` or `mlkem768-combined` (TLS 1.3 `X25519MLKEM768` handshakes).

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ optimize rind's `kpke_keygen` and decode/transpose `A^T` lazily on decaps so neither keygen nor combined TLS handshakes regress (rejected: switching keygen to VG on non-AVX-512/M4 and accepting VG's slower decaps; keeping the current `gaps.toml` decision).

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ keep `H(ek)` eager and optimize Keccak in keygen sampling. Reuse packed SHAKE128 states across the first three blocks and batch matrix and noise permutations where supported. Rejected deferring `H(ek)` into decapsulation. [Decision](https://github.com/kixel-ai/rind/pull/1236#issuecomment-7265149647)

- `DecapKey::kpke_keygen` in `rind/src/mid/mlkem.rs` samples `A` and the noise polynomials, transposes `A` into a 5.4 KiB `Box<Decoded>`, and computes `H(ek)` before returning the key.
- Profile `kpke_keygen` and `decaps_rind` on Arrow Lake (`desktop`), Zen 3 (`nixos`), and Apple M4 (`kixtop`) to evaluate:
  - avoiding the eager heap allocation and/or matrix transpose during `kpke_keygen` (e.g., keeping `a_hat` untransposed or building `Decoded` lazily on first decaps, and checking whether sampling `A` directly in transposed order or multiplying by `A` without a separate transpose pass wins on both `keygen` and `combined`);
  - verifying `mlkem768-keygen`, `mlkem768-decaps`, `mlkem768-combined`, and `rustls-full-handshake-group/x25519mlkem768` all hold or improve.
- Keep `kpke_keygen`, `decaps_rind`, and `encaps_rind` names and Aeneas-translatable structure intact, replace the `self.ek_pke.decoded.is_some()` dispatch in `decaps_mitigated` (`rind/src/mid/mlkem.rs:477-479`) with an explicit flag so a lazily decoded rind key never falls back to repeated `Self::decode(&dk, true)` (`SampleNTT`) on every decaps, and update any affected `Decoded` / `DecodedHolds` proofs in `proofs/Rind/Aarch64/MlKemEncrypt.lean` and `MlKemSample.lean` so `admin/prove` stays green in the same PR.
- Re-check `ctgrind`, `ct-binsec`, and `rind/tests/zeroing.rs` (whole-value wipe of `DecapKey` and any cached decoded state), and remove the `mlkem768-keygen` entry from `benchmarks/gaps.toml` once closed.

### Measurements on 2026-11-29

- The baseline keygen profiles attribute about two-thirds of the work to Keccak-f1600 (Arrow Lake `perf` cycles and Zen 3 Callgrind instructions). Memory copies account for about 5–8%. Keygen uses Keccak when it samples `A` and the noise polynomials and hashes `ek`.
- Keeping `A` in row order and transposing a stack copy for re-encryption moved M5 Pro keygen from 6.34 to 6.31 µs, against 5.13 µs for verified-garbage. Decapsulation moved from 3.91 to 3.95 µs and the combined row moved from 15.09 to 15.56 µs.
- Sampling `A` directly into its heap allocation and deferring the transpose moved M5 Pro keygen from 6.87 to 6.43 µs in a separate run, against 5.79 µs for verified-garbage. Decapsulation moved from 4.41 to 4.30 µs, the combined row from 15.95 to 15.77 µs, and the TLS handshake from 144.5 to 144.5 µs. On Zen 3 the keygen ratio to its same-build verified-garbage row moved from 1.29× to 1.26× under concurrent load.
- Deferring `H(ek)` and computing it in parallel with the implicit-rejection hash `J(z || c)` moved Arrow Lake keygen from 6.73 to 5.33 µs, against 4.93 µs for verified-garbage. Decapsulation moved from 4.71 to 5.67 µs, the combined row from 16.44 to 16.06 µs, and the TLS handshake from 155.6 to 156.1 µs. The Arrow Lake measurements used median CPU time pinned to one logical CPU.
- The same paired hash moved M5 Pro keygen from 6.72 to 5.47 µs, against 5.78 µs for verified-garbage. Decapsulation moved from 4.49 to 5.01 µs. Concurrent load made the M5 Pro combined and TLS rows too noisy to assess.

### Packed sampling with eager `H(ek)`

The prototype kept the four SHAKE128 states packed across three blocks and batched the final matrix polynomial with the six SHAKE256 noise inputs. On Arrow Lake, keygen moved from 6.67 to 6.24 µs, against 4.90 µs for verified-garbage and 8.30 µs for aws-lc-rs. Decapsulation moved from 4.70 to 4.64 µs, and combined from 16.42 to 16.65 µs. On Zen 3, keygen moved from 8.78 to 8.47 µs, against 6.83 µs for verified-garbage and 9.56 µs for aws-lc-rs. Decapsulation moved from 6.14 to 6.17 µs, and combined from 21.03 to 21.06 µs. These are median CPU times with the Linux runs pinned to one logical CPU. The remaining keygen gap is 24–27% on these two hosts.

The Arrow Lake X25519MLKEM768 handshake moved from 157.8 to 155.9 µs. Zen 3 handshake timings varied with concurrent load, including the aws-lc-rs control. The M5 Pro trial waited on host admission and the M4 host was unreachable.

## Related

- [ML-KEM-768's construction is proven](/quest/m4/verified/mlkem-construction.md) - proves `kpke_keygen` and `decaps_rind` in Lean
- [ML-KEM-768 earns the ✓ from pyca/verified-garbage's proof](/quest/m4/verified/mlkem-vg.md) - composes the VG and rind paths
