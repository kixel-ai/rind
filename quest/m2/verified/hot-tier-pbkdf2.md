# [S] Prove hot-tier PBKDF2-HMAC-SHA2 on x86_64 and aarch64

## Goal

Prove `rind::pbkdf2` (`Secret<H>` derive and constant-time verify for HMAC-SHA256, HMAC-SHA384, and HMAC-SHA512) on `x86_64` and `aarch64` against `Rind.Exec.HashSpec` (`rind.spec.pbkdf2`), closing the unmarked PBKDF2 hot-tier cells in `ALGORITHMS.md` with `✓` entries in `benchmarks/verified/hash.toml`.

Non-goals: proving legacy `PBKDF2-HMAC-SHA1` on `x86_64` (legacy x86_64 SHA-1 AVX2/SHA-NI proofs were retired with `m3` per [m2/verified/README.md](/quest/m2/verified/README.md)), grounding `rind.spec.pbkdf2` against an upstream spec (tracked in [spec-grounding](/quest/m2/tcb/spec-grounding/README.md)), or proving `portable` PBKDF2 (owned by [portable/symmetric-kdf-and-hpke](/quest/m2/portable/symmetric-kdf-and-hpke.md)).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ split hot-tier PBKDF2 out of [hot-tier-aes-and-chacha](/quest/m2/verified/hot-tier-aes-and-chacha.md) with an explicit `## Required` dependency on [monomorphic-hmac-hkdf-pbkdf2](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md) so PBKDF2 is proven once against the settled monomorphic `pbkdf2::Secret<H>` API without blocking AES-KW/CBC/CTR/ChaCha20.

- Compose `rind/src/mid/pbkdf2.rs` (Aeneas-translated over monomorphic `hmac::Key<H>`) with `x86_64` and `aarch64`'s already-proven SHA-2 HMAC theorems against `Rind.Exec.HashSpec`'s `rind.spec.pbkdf2`.
- Witness the PBKDF2-HMAC-SHA{256,384,512} theorems in `Checks/*Witnesses.lean`, register `benchmarks/verified/hash.toml` entries, refresh `ALGORITHMS.md` via `admin/audit fix`, and verify with `just prove lean --changed`, `admin/bench-report check`, and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proofs, and `admin/prove lean --changed` run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md) - settles `rind::pbkdf2` onto monomorphic `Secret<H>` before proving PBKDF2 end-to-end

## Related

- [Prove remaining hot-tier symmetric paths (AES-KW/CBC/CTR, ChaCha20)](/quest/m2/verified/hot-tier-aes-and-chacha.md) - sibling hot-tier symmetric quest
- [Prove portable symmetric, KDF, and HPKE operations](/quest/m2/portable/symmetric-kdf-and-hpke.md) - `portable` PBKDF2 coverage
- [Every rind path is proven, with the smallest trust base](/quest/m2/verified/README.md) - parent verification epic
