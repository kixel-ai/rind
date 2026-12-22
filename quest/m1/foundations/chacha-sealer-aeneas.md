# [M] Translate the ChaCha20-Poly1305 streaming sealer with Aeneas

## Goal

Restructure `ChaCha20Poly1305Sealer` (`rind/src/mid/chacha20poly1305.rs:110-245`) so Aeneas translates its state initialization, streaming update (including the 512-byte `GROUP` / `cipher_last` tail-padding fast path landed in [PR #2532](https://github.com/kixel-ai/rind/pull/2532)), and finish directly on x86_64 and aarch64—retiring `proofs/Rind/ChaChaSealerModel.lean` and the `aead.ChaChaState` computing hand model in `proofs/Rind/X86_64/AeadDispatch.lean:600-662` (and its generated copies), leaving only a one-line key-borrow shim in `AeadDispatch.lean` as Slice 10 ([PR #2390](https://github.com/kixel-ai/rind/pull/2390)) did for `GcmSealer`—within `AGENTS.md`'s 3% speed budget.

## Plan

Decided 2026-12-22 (maintainer, [PR #2527](https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276)): ✅ restructure the ChaCha20-Poly1305 streaming sealer as Slice 10 did AES-GCM's, passing the key by argument to each step and removing `zip`, within `AGENTS.md`'s 3% speed budget (rejected: only listing `ChaChaSealerModel` / `AeadDispatch` as computing hand models without retiring them; waiting on upstream Aeneas `#1053`).

- Follow Slice 10's `rind/src/mid/gcm_sealer.rs` pattern ([PR #2390](https://github.com/kixel-ai/rind/pull/2390)): split `ChaCha20Poly1305Sealer<'a>` into a borrowed wrapper holding `ZeroableBorrow<'a, ChaCha20Poly1305>` beside a plain `State` struct whose `new`, `update`, and `finish` take `&ChaCha20Poly1305` by argument, so Aeneas translates all streaming logic without a borrow held across mutable calls.
- Replace the two `zip` loops in `update` (`rind/src/mid/chacha20poly1305.rs:169` for the saved-block head XOR and `:184` for the partial-block tail XOR) with indexed loops so Aeneas translates them cleanly without waiting on [AeneasVerif/aeneas#1053](https://github.com/AeneasVerif/aeneas/issues/1053). Preserve [PR #2532](https://github.com/kixel-ai/rind/pull/2532)'s 512-byte `GROUP` / `cipher_last` (`:236`) padded tail path and lone-partial-block path so Zen 3/4/5 and aarch64 sealer performance stays within `AGENTS.md`'s 3% speed budget.
- Translate the new `State` with Aeneas on x86_64 and aarch64, re-prove `ChaChaSealer` over the translation (matching RFC 8439 one-shot ChaCha20-Poly1305 for every partition, reusing `Rind.ChaChaCursor`), and replace `aead.ChaChaState` in `proofs/Rind/X86_64/AeadDispatch.lean:600-662` with the one-line key-borrow shim matching `GcmSealer` (`:665-698`).
- Delete `proofs/Rind/ChaChaSealerModel.lean`, remove it from `admin/lean_foundations.py`, `admin/prove`, `admin/check-hand-model-quotes`, `proofs/README.md`, and `proofs/docs/hand-models.md` (and from `per-target-spec-glue`'s computing hand-model list if already listed).
- Verify with paired `swole bench` across ChaCha20-Poly1305 sealer rows (16 B, 1350 B, 16 KiB on x86_64 and aarch64), `admin/prove lean --changed=origin/main`, `admin/ctgrind`, `admin/ct-binsec`, `admin/ledger`, and `just ci`.

## Role

- advice - restructuring the hot streaming sealer without regressing paired benchmarks and re-proving partition equivalence over Aeneas output requires careful design

## Hosts

- linux - `admin/prove lean`, `admin/ctgrind`, and paired x86_64/aarch64 `swole` benchmarks run on Linux

## Related

- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - parent hand-model thinning effort (Slice 10 established the `GcmSealer` pattern)
- [Classify per-target spec glue and computing hand models under the unified inventory](/quest/m1/foundations/per-target-spec-glue.md) - lists `X86_64/AeadDispatch.lean`'s `aead.ChaChaState` as a computing hand model until this quest retires it
- [Every hand model of untranslated Rust is retired](/quest/m2/verified/aeneas-fn-pointers.md) - tracks the remaining one-line key-borrow shim in `AeadDispatch.lean`
