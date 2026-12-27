# [L] Prove ML-DSA over its translated parameter-set impls

## Goal

Prove ML-DSA's published theorems over Aeneas's translation of rind's three parameter-set impls (`MlDsa44`, `MlDsa65`, `MlDsa87`) on every target (`x86_64`, `aarch64`, `portable`, `armv7`) with no hand-written `Params` or `ParameterSet` premise (`IsSet`, `Is44`/`Is65`/`Is87`, `IsBytes`, `IsImpl`, `IsKeygen`, `IsSign`, `IsLoad`, `HasOid`) and no quote-checked `params!`/`ByteArray`/`ParameterSet` excerpts, mirroring [kixel-ai/rind#2699](https://github.com/kixel-ai/rind/pull/2699)'s ML-KEM pattern (dropping `UnwindSafe`/`RefUnwindSafe` supertraits from `Params`/`ByteArray`/`ParameterSet` and splitting `Params` methods into `Operations: Params`, with explicit `UnwindSafe`/`RefUnwindSafe` impls and compile-time checks on the concrete public ML-DSA types).

Non-goals: SLH-DSA (removed in [kixel-ai/rind#2739](https://github.com/kixel-ai/rind/pull/2739)); grounding `Rind.MlDsaSpec` or moving ML-DSA's benchmark rows from `?` to `✓` (owned by [mldsa-cold-tiers](/quest/m3/verified/mldsa-cold-tiers.md) and the ISA/ABI quests); patching Charon or Aeneas.

## Plan

Decided 2026-12-25 (maintainer, `/quest-import`, [kixel-ai/rind#2700](https://github.com/kixel-ai/rind/issues/2700)): ✅ plan ML-DSA only (dropping the SLH-DSA half because [kixel-ai/rind#2739](https://github.com/kixel-ai/rind/pull/2739) removes SLH-DSA), accepting the same `ParameterSet` `UnwindSafe`/`RefUnwindSafe` public API break for 0.7 that [kixel-ai/rind#2699](https://github.com/kixel-ai/rind/pull/2699#issuecomment-8052186633) approved for ML-KEM (rejected: keeping `UnwindSafe`/`RefUnwindSafe` supertraits and waiting on [AeneasVerif/aeneas#1642](https://github.com/AeneasVerif/aeneas/issues/1642); closing and leaving ML-DSA's `Params` hand-model premises in place).

Already done in [kixel-ai/rind#2973](https://github.com/kixel-ai/rind/pull/2973): `ByteArray` and `Params` dropped both markers, the public types implement them behind a `const` assertion with a generic-caller test, and x86_64's `AnyKey` family translates each set's constants, `ByteArray`, and `ParameterSet` impls. The `Operations` split, the other targets, and the proofs' premises remain.

1. **Restructure ML-DSA traits (`rind/src/mid/util.rs`, `rind/src/mid/mldsa.rs`, `rind/src/high/signature/ml_dsa.rs`)**
   - Drop `UnwindSafe` and `RefUnwindSafe` supertraits from `mid::util::ByteArray` (`rind/src/mid/util.rs:162-163`, ML-DSA-only once #2739 lands) and `mid::mldsa::Params` (`rind/src/mid/mldsa.rs:69`), avoiding [AeneasVerif/aeneas#1642](https://github.com/AeneasVerif/aeneas/issues/1642). If `ByteArray`'s hidden `fmt::Debug` supertrait or `Params`'s `Debug` impl hits `&dyn Debug` in Aeneas, leave `Debug` opaque in `admin/prove` or drop `fmt::Debug` from `ByteArray` (`PublicKey<P>` and `Signature<P>` format `&self.as_ref()`, not the inner array directly).
   - Split `mid::mldsa::Params` to avoid [AeneasVerif/aeneas#1264](https://github.com/AeneasVerif/aeneas/issues/1264) (trait methods using their own `Params` impl): keep the 8 primary constants, 5 derived default constants, and 3 associated array types (`PublicKey`, `SecretKey`, `Signature`) on `Params`; move the 4 methods (`keygen`, `public_key_from_secret`, `sign`, `verify`) into `pub trait Operations: Params` implemented in `params!` for `MlDsa44`, `MlDsa65`, and `MlDsa87`; bound `high::signature::ml_dsa::ParameterSet: Operations`. Keep internal functions (`keygen`, `public_key_from_secret`, `sign_internal`, `verify_internal`, length helpers) bounded on `P: Params`, while `VerifyingKey::{verify, verify_hashed}` and `mid::mldsa::{KeyPair, PublicKey}` entry points calling the trait operations take `P: Operations`.
   - Implement `UnwindSafe` and `RefUnwindSafe` explicitly for all five generic public types in `rind/src/high/signature/ml_dsa.rs`: `PublicKey<P>`, `KeyPair<P>`, `Signer<'_, P>`, `Verifier<'_, P>`, and `Signature<P>` (`Seed` and the uninhabited concrete enums `MlDsa44`/`MlDsa65`/`MlDsa87` keep both automatically). Add a compile-time `const _: ()` assertion beside those impls checking that each concrete parameter set's underlying types truly satisfy `UnwindSafe + RefUnwindSafe`, and add a generic-caller test in `rind-tests/tests/it/unit/high/signature.rs` checking `Send + Sync + Unpin + UnwindSafe + RefUnwindSafe` on all five public types for arbitrary `P: ParameterSet`.
   - Confirm workspace adapters (`rind-rustls`, `rind-aws-lc-rs`) compile unchanged (`rind-rustls/src/sign.rs` wraps `MlDsaKeyPair<P>`, not `PhantomData<P>`). None of the listed downstreams (`moq`, `web-transport`, `kodecs`, `kixel.ai`) use `rind::ml_dsa`. If any adapter file is edited on the breaking `!` PR, bump its patch version by hand per [Releases](/CONTRIBUTING.md#releases).

2. **Translate the concrete impls (`admin/prove`, `proofs/Rind/<Arch>/MlDsa/FunsExternal.lean`, `UPSTREAM.md`)**
   - Add `--start-from` entries to `mldsa` in `admin/prove` for the `Params`, `Operations`, and `ParameterSet` impls of `MlDsa44`, `MlDsa65`, and `MlDsa87` and `[u8; LEN]`'s `ByteArray` impl (keeping `fmt::Debug` impls opaque if needed). Check `family_lean`'s duplicate-trait-clause renaming and `Rind/<Arch>/MlDsa/FunsExternal.lean`'s `ByteArrayOf`/`utilByteArrayInst` shims on all four targets (`x86_64`, `aarch64`, `portable`, `armv7`).
   - Update `UPSTREAM.md` to drop the `AeneasVerif/aeneas#1642` workaround note (or delete the entry if #2699 and #2739 leave no workaround under it).

3. **Port ML-DSA proofs and witnesses across all four targets**
   - Keep lower-level generic proofs (`MlDsaVerify`, `MlDsaSign`, `MlDsaExpand`, `MlDsaExpandS`, `MlDsaPack`, `MlDsaKeyPack`, `MlDsaComputeT`, `MlDsaMask`, `MlDsaPackZ`, `MlDsaHints`, `MlDsaBall`, `MlDsaW1`) polymorphic over `Params`, and prove the parameter-set constants, `ByteArray`, `Operations`, and `ParameterSet` OID facts once for the three translated impls (`MlDsa44`, `MlDsa65`, `MlDsa87`).
   - Remove all `IsSet`/`Is44`/`Is65`/`Is87`, `IsBytes`, `IsImpl`, `IsKeygen`, `IsSign`, `IsLoad`, and `HasOid` premises from concrete theorems in `proofs/Rind/X86_64/` (`admin/prove`'s `mldsa_copies` propagates them to `Aarch64`, `Portable`, and `Armv7`): `MlDsaVerifyFips.lean`, `MlDsaApi.lean` (add concrete `new_44`/`new_65`/`new_87` instantiated on the real `ParameterSet` impls so no pinned theorem takes `IsBytes`), `MlDsaKeygen.lean`, `MlDsaKeyPair.lean`, `MlDsaLoad.lean`, `MlDsaSignFips.lean`, `MlDsaSignApi.lean`, `MlDsaStream.lean`, `MlDsaPkcs8.lean`, `MlDsaSpki.lean`, `MlDsaPanicFree.lean`, plus `AnyKeyLoad.lean`'s `IsKeygen` and `IsLoad` premises, their witnesses in `AnyKeyWitness.lean`, and their `rind_dispatch_model` marks in `X86_64/WitnessMarks.lean`.
   - Replace the synthetic `Dict`/`constants`/`methods` builders in `proofs/Rind/X86_64/MlDsaApiWitnesses.lean` with witnesses over the real translated impls, and update the audit descriptions in `proofs/Rind/{X86_64,Aarch64,Portable,Armv7}/Axioms.lean`.
   - Delete `mldsa_params_items` (`X86_64/MlDsaApi`) and `X86_64/MlDsaPkcs8` from `admin/check-hand-model-quotes` along with the quoted Rust blocks in `MlDsaApi.lean` and `MlDsaPkcs8.lean`.

4. **Refresh proof evidence, docs, and release metadata**
   - Update all 12 ML-DSA entries in `benchmarks/verified.toml` (replace `MlDsaApi.new_spec` with `new_44`/`new_65`/`new_87` across all four targets and remove the quote-checked `Params` hand-model prose). Run `just prove lean --changed` and `admin/bench-report render` to refresh `benchmarks/lean-proofs.json` and `docs/benchmarks.md`; request `@kixelated` approval for the `.github/CODEOWNERS`-protected `benchmarks/verified.toml` and `benchmarks/lean-proofs.json` edits (including the `new_spec` → `new_{44,65,87}` pin change).
   - Compare release assembly across `x86_64`, `aarch64`, `armv7`, and `portable` (as #2699 did), verify `admin/ct-vartime` still sees the `Operations` methods and MXCSR mitigation, and pass `just prove lean --changed` and `just ci`.
   - Mark the implementation PR title with `!` (`refactor(ml-dsa)!: ...`), since `cargo-semver-checks` does not catch dropped `UnwindSafe`/`RefUnwindSafe` supertraits, and state the 0.7 generic-caller migration in `## Impact` (a caller's type holding `PhantomData<P>` for generic `P: ml_dsa::ParameterSet` must implement `UnwindSafe`/`RefUnwindSafe` itself; rind's own ML-DSA types keep them).

## Hosts

- linux - Lean proof translation and replay run on Linux (`azure-x64` or `azure-arm`)

## Waiting

- kixel-ai/rind: [refactor(kem)!: prove ML-KEM and X-Wing over their translated impls](https://github.com/kixel-ai/rind/pull/2699) merges into `main`, establishing the `Operations: Params` split, explicit `UnwindSafe`/`RefUnwindSafe` impl pattern, and `UPSTREAM.md` updates to mirror. Check with `gh pr view 2699 --repo kixel-ai/rind --json state`.
- kixel-ai/rind: [feat!: remove SLH-DSA](https://github.com/kixel-ai/rind/pull/2739) merges into `main`, removing SLH-DSA from `mid::util::ByteArray`, `AnyKeyLoad.lean`, `Axioms.lean`, and `admin/check-hand-model-quotes` so ML-DSA lands cleanly without conflicts. Check with `gh pr view 2739 --repo kixel-ai/rind --json state`.

## Related

- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - tracks the ML-KEM/X-Wing hand-model retirement in #2699 whose pattern this quest mirrors
- [ML-DSA's FIPS 204 spec is grounded in a publicly maintained upstream spec](/quest/m3/verified/mldsa-cold-tiers.md) - owns grounding `Rind.MlDsaSpec` so ML-DSA's rows can move past `?`
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - tracks remaining Aeneas limitations
