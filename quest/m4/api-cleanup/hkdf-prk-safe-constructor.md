# [S] Replace hkdf::Prk::new(&[u8]) with fixed-length from_uniform_bytes and legacy slice helper

## Goal

Eliminate accidentally skipping HKDF-Extract via `hkdf::Prk`'s default constructor name and prevent short, empty, or non-uniform secrets from constructing a `Prk<H>` directly:

- Today, `hkdf::Prk::new(bytes: &[u8])` (`rind/src/high/hkdf.rs`) takes an arbitrary slice under the shortest, most discoverable constructor name `new`, accepting empty slices, passwords, or raw non-uniform `agreement::SharedSecret` bytes while silently skipping HKDF-Extract (violating RFC 5869 section 3.3). Both `ring` and `aws-lc-rs` intentionally avoid `Prk::new`, naming the raw bypass `Prk::new_less_safe`.
- Remove `Prk::<H>::new(&[u8])` and replace it with `Prk::<H>::from_uniform_bytes(bytes: &H::Output) -> Self`, enforcing exact hash length at compile time (`&[u8; 32]` for `Sha256`, `&[u8; 48]` for `Sha384`, `&[u8; 64]` for `Sha512`) and naming the uniform-entropy precondition explicitly so callers reach for `Salt::<H>::new(...).extract(...)` by default.
- Provide `rind::hkdf::legacy::prk_from_slice<H: Algorithm>(bytes: &[u8]) -> Prk<H>` solely for strict upstream-compat adapters (`rind-ring` and `rind-aws-lc-rs`, whose `Prk::new_less_safe` accepts arbitrary slice lengths per `.claude/rules/adapters.md`), keeping `Prk<H>`'s own inherent API strictly fixed-length and safe.

All workspace callers, adapters, tests, rustdoc examples, `docs/migrating/guide.md`, and HKDF Lean proofs pass.

Non-goals: keeping `Prk::new` alongside `from_uniform_bytes` (one way to do each job per `AGENTS.md`), changing `Salt::new` / `Salt::extract` / `Prk::expand` / `Prk::fill`, or changing `rind-ring` / `rind-aws-lc-rs`'s upstream `Prk::new_less_safe` signatures.

## Plan

Decided 2026-12-29 (afk, /quest-afk):
- ✅ Replace `Prk::<H>::new(&[u8])` with `Prk::<H>::from_uniform_bytes(&H::Output)` and quarantine arbitrary-length slice loading as `hkdf::legacy::prk_from_slice` — every native protocol caller (`rind/src/high/hpke.rs`, `rind-rustls/src/hmac.rs`, `hkdf::KeyType`) already passes exact `H::OUTPUT_LEN` uniform bytes, while only `rind-ring` and `rind-aws-lc-rs` need arbitrary-length `new_less_safe` parity; matches `rind`'s `legacy` submodule pattern (`rsa::legacy`, `digest::legacy`, `hkdf::legacy::Sha1`) (rejected: keeping `Prk::new(&[u8])` with a doc warning; putting `from_bytes_less_safe(&[u8])` directly on `Prk<H>` where autocomplete surfaces it beside `from_uniform_bytes`; expanding `[L]` `monomorphic-hmac-hkdf-pbkdf2.md`).

Implementation steps:

1. **Harden `hkdf::Prk<H>` (`rind/src/high/hkdf.rs`, `rind/src/lib.rs`):**
   - Replace `Prk::<H>::new(bytes: &[u8]) -> Self` with `pub fn from_uniform_bytes(bytes: &H::Output) -> Self` delegating to `hmac::Key::<H>::new(bytes.as_ref())`.
   - Export `pub fn prk_from_slice<H: Algorithm>(bytes: &[u8]) -> Prk<H>` under `rind::hkdf::legacy` (alongside `hkdf::legacy::Sha1`) with a doc comment explaining it exists for protocols or compatibility adapters implementing `new_less_safe` over non-hash-length slices.
   - Update `rind/src/lib.rs` `hkdf` module docs so `Salt::new(...).extract(...)` is shown first and `Prk::from_uniform_bytes` is documented for protocol key schedules handing over an already-uniform PRK.
2. **Update callers & adapters:**
   - Update `rind/src/high/hpke.rs` (`Prk::<H>::from_uniform_bytes`) and `rind-rustls/src/hmac.rs` (`Prk::<H>::from_uniform_bytes` from exact-sized OKM/tag bytes).
   - Update `rind-ring/src/hkdf.rs` and `rind-aws-lc-rs/src/hkdf.rs` (`Prk::new_less_safe`) to call `rind::hkdf::legacy::prk_from_slice`.
   - Update `rind-tests/`, `rind-bench/`, `fuzz/`, and `docs/migrating/guide.md`, and add a `compile_fail` doctest confirming `Prk::<Sha256>::from_uniform_bytes(&[0u8; 16])` fails to compile.
3. **Proofs & validation:**
   - Re-extract with Aeneas and update HKDF Lean proofs (`Hkdf`, `HkdfAead`, `Hpke`); verify with `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, and `admin/ctgrind` run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md) - introduces monomorphic `hkdf::Prk<H>` over `digest::Algorithm::Output` fixed-size hash arrays

## Related

- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - coordinates pre-1.0 API breaking changes
