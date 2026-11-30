# [S] One-shot HMAC-SHA384/512 and single-block HKDF-Expand close the AVX-512 gap

## Goal

`hmac-sha384/{32B,64B}` (which also backs `rind-rustls`'s `HkdfUsingHmac` for `TLS_AES_256_GCM_SHA384`) and standalone `hkdf-sha{384,512}/extract-expand` close their 1.17-1.19x gap against `pyca/verified-garbage` on the `x86_64 AVX-512` tier (where rind already beats `aws-lc-rs` at 0.76-0.81x) without regressing any other tier, while keeping `proofs/Rind/X86_64/{Hmac,HmacApi,Hkdf,Sha512}.lean` and their aarch64 counterparts proven in the same PR.

## Plan

- Finding (profiled before any edit): the three trims below cannot be what closes the gap. On the weekly bench's `x86_64 AVX-512` runner, `hmac-sha384/*/32B` is 695.8 ns for rind against 592.9 for pyca/verified-garbage, but `reused-key/32B` is 357.9 against 373.1, so rind's signing is already ahead and the whole gap is key setup: 338 ns for rind (about two compressions) against 220 for VG (under two). On `fedora`'s Zen 5 the same rows show rind ahead on both (397.5 vs 443.6 ns; 206.3 vs 237.5 reused), so `fedora` cannot show the gap.
  - Likely cause, unmeasured on such a CPU: VG's `vg_hmac_sha512_init` dispatches to `vg_hmac_sha512_init_avx512` (and `hmac_sha384`'s) on CPUs with AVX-512 and `avx512fp16` (Sapphire Rapids and later), a dedicated routine for both the `ipad` and `opad` states (its body not read), where rind's `HmacKey::new` runs two separate one-block compressions of OpenSSL's AVX2 SHA-512. Zen 5 lacks `avx512fp16`, so VG runs its other init there. The tier's runner is an Intel Xeon 6975P-C (Granite Rapids, which has `avx512fp16`; [run 44941104585](https://github.com/kixel-ai/rind/actions/runs/44941104585)), and VG's HMAC `finalize` has no AVX-512 variant, so its AVX-512 code runs only in init, which fits the gap showing in fresh-key rows and not in reused-key ones.
  - rind vendors none of VG's HMAC init routines (`admin/import-vg` imports only the PBKDF2 ones), and no host here has `avx512fp16`, so only a dispatched `bench` run on a drawn runner measures it.
  - Closing it means importing `vg_hmac_sha{384,512}_init_avx512`, with VG's Lean proofs as upstream axioms and rind's glue proof, and a dispatch on `avx512fp16`: a larger quest than this [S].

- Profile the hot path on `x86_64 AVX-512` (`rind-bench --bench hmac --bench hkdf`) to separate key-setup, zeroing, and hash-finish overhead:
  - `high::hkdf::Prk::expand_into` (`rind/src/high/hkdf.rs`) currently calls `self.0.start()` on every iteration, cloning `HmacKey<H>` and initializing a 128-byte `Blockwise` buffer even for one-block standalone HKDF derivations (16 to 48 bytes). A single-block stack path feeding `info` directly into `inner.finish_with` avoids constructing `Hmac<H>` and cloning `outer`.
  - `mid::sha2::Sha512State::finish_with` (`rind/src/mid/sha2.rs`) allocates and zeroes a 256-byte `[[0u8; 128]; 2]` padding buffer on every call, whereas `Sha256State::finish_with` delegates to a fused `low::sha256_finish`.
  - Check `high::hmac::HmacKey::new` (`rind/src/high/hmac.rs`) for avoidable key-block copies, scalar pad XOR loops, or repeated `Entry::new_secret()` overhead, keeping whole-value `Key` zeroing on drop intact (`AGENTS.md`).
- Keep any restructured Rust Aeneas-friendly so `admin/prove` stays green in the same PR with no new trust-base axioms.
- If profiling shows the remaining gap against `pyca/verified-garbage` is purely `Key::drop` wiping overhead required by `AGENTS.md` (since `hmac-sha384/*/reused-key/32B` already measures 0.96x), ship any net win on `expand_into` / `finish_with` and record the remaining measured floor in `ALGORITHMS.md` or the PR body (do not add a tier-only `benchmarks/gaps.toml` entry unless host `OPERATIONS` rows exist and show the gap, since `admin/bench-report`'s `load_gaps` rejects unmatched VG tier entries).

## Related

- [HMAC-SHA384/512 and HKDF-SHA384/512 earn the ✓ in verified.toml](/quest/m4/verified/verified-toml-sha512-mac-kdf.md) - ensures the proven SHA-384/512 HMAC and HKDF paths carry `✓` in the report
