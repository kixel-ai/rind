# [L] Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust

## Goal

Eliminate or shrink the remaining non-SIMD LLM-written Rust hand-models listed in `admin/lean_foundations.py` (`SlhDsaGlue.lean`, `SlhDsaShake.lean`, `GcmStreamModel.lean`, `ChaChaSealerModel.lean`, `X86_64/VpaesModel.lean`, `Aarch64/NeonModel.lean`, and `Mcu/Poly1305Model.lean`) by isolating untranslatable lines into tiny `#[inline(always)]` Rust helpers, rewriting `zip` loops, and binding assembly entry states so Aeneas translates the surrounding logic within `AGENTS.md`'s 20% threshold, and differentially fuzz every remaining executable hand-model against compiled Rust.

Non-goals: refactoring `low/{x86_64,aarch64}` SIMD-intrinsic Rust kernels, their `__m128i` key/wrapper models (`X86_64/{VgAesGcmModel,VaesKeyModel}.lean`), or adopting SymCrypt Lean intrinsic axioms—those kernels and `Simd.lean`/`Argon2Simd.lean` are retired by moving them to assembly in [simd-to-asm](/quest/m1/foundations/simd-to-asm/README.md). Argon2's raw-pointer memory model (`Argon2/FunsExternal.lean:279-327`) stays listed in `COMPUTING_HAND_MODELS` until Aeneas supports raw pointers ([aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)).

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`): ✅ non-trivial LLM-written Rust hand-models and SIMD intrinsic models force `?` until thinned/eliminated or audited, while trivial quote-checked Aeneas dispatch shims stay documented on `/rigor#foundations` (amended by the 2026-12-22 `✓` audit, [signed foundations](/CONTRIBUTING.md#signed-foundations): reached dispatch shims require hash-pinned sign-off in `HUMAN_REVIEWED_FOUNDATIONS`; originally rejected: allowing large hand-models under `✓`; blocking `✓` on trivial dispatch shims).

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ narrow this quest to non-SIMD Rust hand-models and drop the SymCrypt Lean intrinsic-axiom path so it does not duplicate [simd-to-asm](/quest/m1/foundations/simd-to-asm/README.md), which replaces all `low/{x86_64,aarch64}` SIMD-intrinsic Rust kernels with assembly and deletes `Simd.lean`, `Argon2Simd.lean`, and `Neon.lean` (rejected: keeping SymCrypt intrinsic axioms as an interim bridge).

Decided 2026-12-22 (maintainer, [PR #2527](https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276)): ✅ remove computing hand models where possible within `AGENTS.md`'s 3% speed budget (bind aarch64 AES's proven assembly, rewrite `Nonce::from_sequence` without `zip`, restructure the ChaCha20-Poly1305 streaming sealer like Slice 10's AES-GCM sealer, bind `hashValue`), keep `set_row` in `simd-to-asm`, and keep Argon2's raw-pointer memory listed in `COMPUTING_HAND_MODELS` until Aeneas supports raw pointers (rejected: only listing them; splitting modules into separate files; Close).

Decided 2026-12-22 (maintainer, [kixel-ai/aeneas#1](https://github.com/kixel-ai/aeneas/pull/1#issuecomment-7960895184)): ✅ wait for upstream to fix [AeneasVerif/aeneas#1642](https://github.com/AeneasVerif/aeneas/issues/1642) before retiring `KemModel` and `XWingModel`, since a translator patched by our own agents would weaken trust in every proof (rejected: reviewing that patch and publishing a release of it for the four hosts). Slice 19 retired both without a patched translator by changing rind's traits instead.

Decided 2026-12-25 (maintainer): ✅ retire `KemModel` and `XWingModel` now, without a patched translator: rind's traits drop the `UnwindSafe` and `RefUnwindSafe` supertraits, a breaking change for callers generic over the algorithm (rejected: waiting for [AeneasVerif/aeneas#1642](https://github.com/AeneasVerif/aeneas/issues/1642)).

- Status of original targets by size: `{X86_64,Aarch64}/SlhDsaGlue.lean` (~1,523 lines, retired), `Rind/ChaChaSealerModel.lean` (~359 lines, retired), `Rind/GcmStreamModel.lean` (~261 lines, retired), `X86_64/VpaesModel.lean` (~202 lines, thinned to six opaque adapters in Slice 11), `Aarch64/NeonModel.lean` (~194 lines, retired), and `Mcu/Poly1305Model.lean` (retired).
- For each file, refactor the Rust (measuring benchmarks to stay within `AGENTS.md`'s 20% threshold) or split out the few lines using raw pointers, atomics, `as_chunks`, or `zip` into tiny `#[inline(always)]` helpers so Aeneas translates 90%+ of the function automatically.
- Remove each retired hand-model from `admin/lean_foundations.py`, `admin/prove`'s `check_quote` list, and `proofs/README.md`.

### Progress in [the first slice](https://github.com/kixel-ai/rind/pull/2179)

- Landed Aeneas translations for x86 AES round-key slices, GHASH byte reversal, power lookup and multiplication by H, both parallel SHA-256 constant tables, and the AVX2 transpose, plus compiled differential checks in `admin/spec-tests` covering AES-NI/bitsliced GCM, incremental GCM, bitsliced CBC, parallel SHA-256, layouts, shuffles, Argon2, point selection, RSA gather, and MCU memory operations. Differential coverage alone does not retire a hand model; all remaining SIMD intrinsic and kernel-loop work moved to [simd-to-asm](/quest/m1/foundations/simd-to-asm/README.md) on 2026-12-18.

### Progress in [the second slice](https://github.com/kixel-ai/rind/pull/2195)

- Landed Aeneas translations for aarch64 `Ghash::add`'s PMULL path (`one_block`, `eight_blocks`, `_mul_h`, `_mul8`), shrinking `Aarch64/AesGcmModel.lean` by ~200 lines (`GhashPmull.lean`). The rest of that model is gone since [the short path became assembly](https://github.com/kixel-ai/rind/pull/2539).

### Progress in [the third slice](https://github.com/kixel-ai/rind/pull/2248)

- Retired `Argon2/ScalarModel.lean`. Aeneas translates the scalar compression and accumulation, including the word XORs and permutation. Lean proves both output modes against RFC 9106. Only the destination dispatch in `Argon2/Block.lean` and the single-word store to `MaybeUninit` in `Argon2/FunsExternal.lean` remain quote-checked for the scalar kernel.

### Progress in [the fourth slice](https://github.com/kixel-ai/rind/pull/2294)

- Incremental GCM's saved-block XOR and bounded CTR/GHASH chunk operations now live in always-inlined Rust helpers.

### Progress in [the fifth slice](https://github.com/kixel-ai/rind/pull/2308)

- Aeneas translates x86_64 VPAES `key_bits`. Both key setup proofs use the generated function for all three AES key sizes. The remaining wrappers stay quote-checked and classified as unaudited.

### Progress in [the sixth slice](https://github.com/kixel-ai/rind/pull/2321)

- Aeneas translates `shake256_xn`, batch eligibility, and the entire four-state fallback on x86_64, AArch64 and portable. Lean proves the dispatch and fallback over the generated Rust translation, removing ten hand-written definitions from `SlhDsaShake`. The two short batch adapters and their shared function-pointer `batch` remain quote-checked, as do the target kernels in `SlhDsaGlue`.

### Progress in [the seventh slice](https://github.com/kixel-ai/rind/pull/2335)

- Aeneas translates both SHAKE256 batch kernel entry points and the eight-lane availability check on all three targets, including the x86_64 AVX2 and AVX-512 wrappers. `SlhDsaGlue` proves the generated dispatch selects the verified kernels or declines the batch. Production Rust is unchanged.

### Progress in [the eighth slice](https://github.com/kixel-ai/rind/pull/2347)

- Retired `SlhDsaShake`'s hand model. Direct four- and eight-lane adapters replace the function-pointer `batch`, and Aeneas translates both on all three targets. Lean proves both paths over the translation, including the in-place path's write-back through its flattened and rechunked views of the outputs.

### Progress in [the ninth slice](https://github.com/kixel-ai/rind/pull/2377)

- Retired `SlhDsaGlue`'s eight-way SHA-256 hand model. The finish takes its messages and lanes by recursion over an index instead of closures, `zip` and loops over slices of borrows, which Aeneas cannot translate. Aeneas translates the serial loop, the x86_64 AVX2 path down to `Sha256x8Model`'s compression, and the AArch64 four-lane path down to `compress_x4`'s generated contract. `SlhDsaGlueSpec` proves all three against `sha256Finished` over the translation.

### Progress in [the tenth slice](https://github.com/kixel-ai/rind/pull/2390)

- Retired `GcmStreamModel`. Incremental AES-GCM's steps live in a `State` that takes the key by argument, so Aeneas translates `new`, `update`, `finish` and their block loops on x86_64 and AArch64. `GcmState` proves each step keeps the stream invariant over the translation, and `GcmSealer` proves sealing in pieces matches Vale's one-shot AES-GCM for every partition. Only `GcmSealer`'s one-line key-borrow shims stay quote-checked in `AeadDispatch`. Slicing relative to the block offset keeps the paired sealer benchmarks within 0.5% of the base.

### Progress in [the eleventh slice](https://github.com/kixel-ai/rind/pull/2403)

- Aeneas translates the x86_64 VPAES key types, constructors, clone, key length, single blocks, CTR32 and CBC, including the byte count and local IV. `VpaesModel` declares only six opaque assembly adapters. `VpaesBinding` pins their Rust and reads the translated schedule fields. The System V bindings and ISA model remain unaudited.
- Checked `SlhDsaGlue` on x86_64, AArch64 and portable. Each contains only aliases of translated SHAKE kernels and proofs. Portable uses the AArch64 source with the hardware-specific section removed.

### Progress in [the twelfth slice](https://github.com/kixel-ai/rind/pull/2438)

- Retired `Aarch64/NeonModel`. Aeneas translates the AArch64 VPAES key types, constructors, clone, single blocks, CTR32 and CBC, and the NEON GHASH table, fold and zero-padded tail. `Aes/AssemblyExternal` declares only the eight opaque raw-pointer adapters. `VpaesBinding` quotes them and binds each to its assembly entry state under per-family `aapcs64_call.vpaes` and `aapcs64_call.ghashneon` axioms, as Slice 11 does on x86_64. `VpaesFfi` proves the wrappers over the translation. The AAPCS64 bindings and ISA model remain unaudited.
- Retired `Mcu/Poly1305Model`. Aeneas translates the aligned word load's check. Only the borrow's address and the raw pointer cast stay in always-inlined helpers, modelled in `Mcu/WordCast`. The spec tests run the cast's model against a Rust re-implementation of the little-endian load.

### Progress in [the thirteenth slice](https://github.com/kixel-ai/rind/pull/2502)

- Aeneas translates `mid::mlkem`'s generic key and ciphertext types and all of `high::kem`'s generic API on every target, shrinking `KemModel` from 1,146 to 383 lines. The pinned Aeneas refuses only the concrete `Params` and `Algorithm` impls, whose `UnwindSafe` bounds it cannot translate, so those stay quote-checked and are passed to the translation as records. `admin/lean_kem_params.py` checks that no `_mitigated` function reaches a `Params` method. `mid::mlkem::Ciphertext::from_slice` applies its constructor directly, which compiles to the same code.

### Progress in [the fourteenth slice](https://github.com/kixel-ai/rind/pull/2546)

- Retired `ChaChaSealerModel` and `AeadDispatch`'s `ChaChaState`. Incremental ChaCha20-Poly1305's steps live in a `State` that takes the key by argument, as the tenth slice did for AES-GCM, so Aeneas translates `new`, `update`, `finish`, the padded copy of a piece's last blocks and the XOR loop on x86_64 and AArch64. `ChaChaSealer` proves over the translation that sealing in pieces matches RFC 8439 for every partition. Only `ChaCha20Poly1305Sealer`'s one-line key-borrow shims stay quote-checked in `AeadDispatch`.

### Progress in [the fifteenth slice](https://github.com/kixel-ai/rind/pull/2572)

- Retired `Nonce::from_sequence`'s hand model. It XORs the IV's last eight bytes as one big-endian word, which Aeneas translates.
- `admin/spec-tests` and `admin/spec-fuzz` run these hand models against compiled Rust: digests, HMAC, HKDF, PBKDF2, ChaCha20 header protection, the portable constant-time compares, Argon2's memory, ChaCha20-Poly1305, XChaCha20-Poly1305, RSA loading and verification, and the DER lifts. `poly-words` now runs rind's own cast, not a copy of it. No model disagreed with the Rust, and each case fails on a deliberately broken model. [Hand models](/proofs/docs/hand-models.md#run-against-the-compiled-rust) lists what each request covers, and what stays unrun and why.

### Progress in [the sixteenth slice](https://github.com/kixel-ai/rind/pull/2585)

- Retired `hashValue`, its `VG.Mem` word reader and the hand-written `run`, `sha384` and `sha512` around it. VG's streaming state is now typed as three rows of eight words, so the hash value is the first row and Aeneas translates all of `low::x86_64::hmac_vg` but its two raw calls. The existing `sysv_x86_64_call.vghmac` rule reads each state's 192 bytes through the generic `Layout` instead of handing the proof the whole memory. The four callers compile to the same instructions, with the zero-fill stores in another order.

### Progress in [the seventeenth slice](https://github.com/kixel-ai/rind/pull/2652)

- Replaced `ReuseCache`'s computing hand model with a contract, which still blocks its theorems until the maintainer signs it. Its atomics and `UnsafeCell` sit in six always-inlined methods, and Aeneas translates the rest of it once for every target. `Rind/ReuseCache/TypesExternal.lean` states what the proofs assume of those six, as an opaque value Lean checks to exist, not as axioms: a value a use finds is one a use published. Each ECDSA and ML-DSA theorem now proves that whatever it publishes satisfies its key's invariant. The contract cannot say that a cache's uses must share one invariant, so it is private: one module per key type names the invariant, `admin/lean-modules` refuses any other that opens the contract, and `Rind/ReuseCacheTest.lean` checks that a theorem cannot name another. `admin/loom` checks the contract of the Rust file itself under the C11 memory model, over every interleaving of two threads, which the retired single-threaded `reuse-cache` test could not.

### Progress in [the eighteenth slice](https://github.com/kixel-ai/rind/pull/2659)

- Retired `Portable/Compare` and its MCU copy. The compares read through slices and hide the difference with `low::ct::opaque`, whose existing identity shims are all that Aeneas leaves opaque. `u128::from_le_bytes` makes the 16-byte compare's proof exact on big-endian targets too.
- Retired `X86_64/HkdfExpand` and its AArch64 and portable copies. Aeneas translates no loop with a slice of borrows in scope, so HKDF-Expand recurses instead, once per block and once per `info` part, and both calls compile to loops. Nothing is left to model.

### Progress in [the nineteenth slice](https://github.com/kixel-ai/rind/pull/2699)

- Retired `KemModel` and `XWingModel`. ML-KEM's `Params`, `Vector`, `FixedArray` and the KEM API's `Plain` no longer require `UnwindSafe` and `RefUnwindSafe`, which `high::kem`'s public types now implement explicitly, and each parameter set's methods moved from `Params` to `Operations: Params`. Aeneas translates every `Params`, `Operations` and `Algorithm` impl, X-Wing's keys included, and the theorems are about those translations on every target. The hand model left out the MXCSR mitigation each method holds. The translation runs it, so the theorems that reach one also take `Mcdt::enter` returning, as ML-DSA's do.

### Remains

- **Update (2026-12-24):** Once `SlhDsaGlue` retires with [PR #2739](https://github.com/kixel-ai/rind/pull/2739) (or refreshes in a full replay if kept), close this quest. `PosInt.mod_inverse` is owned by [revert-unaudited-fork-and-peephole](/quest/m1/foundations/revert-unaudited-fork-and-peephole.md), and Argon2id is removed in [PR #2737](https://github.com/kixel-ai/rind/pull/2737).

- Decided 2026-12-20 (afk, /quest-afk): Keep the three `SlhDsaGlue` modules out of `admin/lean-reviewed` until a full replay can refresh the nine theorem verdicts in `benchmarks/lean-proofs.json` and the six assumed notes in `benchmarks/verified.toml` together. Review `SlhDsaShake` in that pass too. A scoped build cannot publish this evidence.
- `Mcu/WordCast`'s `words` models a raw pointer cast as a load of each word. It holds the 32-bit half of the portable AES-GCM rows at `?` too, since `AeadDispatch` reaches every AEAD's Rust. Have Aeneas translate the load, or keep the other AEADs out of what the AES-GCM theorems state.
- Most other models still unrun reach assembly, which Lean only declares, so running them needs an executable model of each routine, as `argon-block` has for the Argon2 kernels.
- Owned elsewhere: Argon2's raw-pointer memory (`Argon2/FunsExternal.lean:279-327`) stays listed in `COMPUTING_HAND_MODELS` until Aeneas supports raw pointers ([aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)).

## Related

- [Retire Rust SIMD intrinsic models and enforce asm-only low SIMD](/quest/m1/foundations/simd-to-asm/README.md) - replaces all `low/{x86_64,aarch64}` SIMD-intrinsic Rust kernels with assembly and deletes `Simd.lean`, `Argon2Simd.lean`, `Neon.lean`, and the SIMD kernel hand-models
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - tracks the upstream Aeneas issues that retire remaining unavoidable wrappers
- [Revert MulP521 peephole and s2n-bignum ML-KEM fork edits, and translate PosInt::mod_inverse](/quest/m1/foundations/revert-unaudited-fork-and-peephole.md) - retires `PosInt.mod_inverse` from `COMPUTING_HAND_MODELS`
- [Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them](/quest/m1/foundations/enum-dispatch-retire-models.md) - retires ~6,500 LOC of non-computing dispatch/wrapper hand-models in `m1`
