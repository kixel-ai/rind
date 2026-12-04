# [M] x86_64 VAES AES-CTR and AES-CBC decrypt via pyca/verified-garbage

## Goal

`aes{128,192,256}-ctr` and `aes{128,192,256}-cbc-decrypt` close their 1.80-2.04x gap at 16 KB (and 1.03-1.29x at 1200-1350 B) on x86_64 CPUs with VAES by running `pyca/verified-garbage`'s VAES kernels under rind's pre-expanded round-key schedule, and earn the `✓` on VAES tiers by composing VG's Lean proofs into `AesModesApi.lean`.

## Plan

- **CTR** (done in Rust): from four blocks on CPUs with AVX2 and VAES, `HwKey::ctr32` (`rind/src/low/x86_64/aes_ctr.rs`) runs VG's proved 256-bit `vg_aes_ctr_vaes` (`VG.Spec.Ctr.aesContract`) on rind's round keys, split where the 32-bit counter wraps, since VG's contract counts over all 128 bits. Measure on Zen 3 (`nixos`) and Zen 5 (`fedora`) before considering a wider CTR kernel.
- **CBC decrypt**: keep rind's inverse schedule (`HwDecKey`). [The inverse-schedule contract PR](https://github.com/kixel-ai/rind/pull/1536) vendors VG's CBC spec and adds `Rind.Spec.Cbc.aesDecryptInvContract` under `proofs/verified-garbage/RindIsa/`. Implement and prove a VAES CBC decrypt entry point against it in rind's VG fork, vendor it via `admin/import-vg`, and dispatch by length as CTR does. Gate any 512-bit kernel on the existing AVX-512+VAES check with no Intel model-specific exclusion (PLATFORMS.md).
- **Proofs**: the CTR theorems now take `RunsAwsLcCtr` (no VAES). Vendor `VerifiedGarbage.Spec.Ctr.Contract`, restate VG's CTR and CBC functional and `ConstantTime` theorems as axioms under the composition rule over thin single-call wrappers, prove the wrap-splitting loop, compose into `AesModesApi.lean` without the CPU hypothesis, pin in `proofs/Rind/X86_64/Axioms.lean`, document in `proofs/README.md`, and flip ALGORITHMS.md's ⚡ to ✓. Cosimulate any new instructions via `admin/prove vg`.
- Check constant time with `admin/ct-binsec` or ctgrind under SDE (valgrind cannot decode VAES), and benchmark 32 B to 16 KB on Zen 3, Arrow Lake (`desktop`), and Zen 5. `admin/bench-report` has no `aes*-ctr` or `aes*-cbc` `OPERATIONS` rows; add `benchmarks/verified.toml` entries only if those rows are registered first.
