# [M] Prove remaining hot-tier symmetric paths (AES-KW/CBC/CTR, ChaCha20)

## Goal

Close the remaining unmarked symmetric cipher and key-wrap cells on the `x86_64` and `aarch64` hot tiers in `ALGORITHMS.md` so each earns `✓` in `benchmarks/verified/`:

- **AES-KW and AES-KWP** (`rind::key_wrap::AesKek`, RFC 3394 / RFC 5649) on `x86_64` and `aarch64`, reusing `Rind.Exec.AesKw` (already proven on `portable`) and proven AES block routines.
- **x86_64 AES-CBC and AES-CTR coverage rows:** Witness and register `proofs/Rind/X86_64/AesModesApi.lean` (which already proves the public x86_64 AES-CBC/AES-CTR APIs) in `benchmarks/verified/aes.toml` so `ALGORITHMS.md`'s x86_64 AES-CBC and AES-CTR cells earn `✓` (while [x86-aes](/quest/m2/verified/x86-aes.md) separately ports the two underlying HOL Light proofs onto Kraken).
- **AArch64 AES-CBC and AES-CTR** (`rind::cipher::AesCbc*`, `AesCtr`, `AesCtrStream`) over AArch64's already-proven AES block/CTR/VPAES assembly and `Rind.Exec.AesModes`.
- **Raw ChaCha20 stream cipher** (`rind::cipher::ChaCha20`, `ChaCha20Stream`) on `x86_64` and `aarch64` over the already-proven ChaCha20 kernels.

Non-goals: porting x86_64 AES-NI CBC/CTR HOL Light proofs to Kraken (owned by [x86-aes](/quest/m2/verified/x86-aes.md)), proving PBKDF2 (split into [hot-tier-pbkdf2](/quest/m2/verified/hot-tier-pbkdf2.md) so this quest does not wait on `monomorphic-hmac-hkdf-pbkdf2`), proving retired legacy x86_64 SHA-1 (`m2/verified/README.md` exception), grounding `Rind.Exec.AesModes` / `Rind.Exec.AesKw` against upstream specs (tracked in [spec-grounding](/quest/m2/tcb/spec-grounding/README.md)), or proving `portable` ChaCha20 (owned by [portable/symmetric-kdf-and-hpke](/quest/m2/portable/symmetric-kdf-and-hpke.md)).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ add explicit `m2/verified/` quests for the unmarked hot-tier `ALGORITHMS.md` symmetric rows so `m2/verified/` genuinely covers every hot-tier operation `rind` exports (`VISION.md`), splitting PBKDF2 into [hot-tier-pbkdf2](/quest/m2/verified/hot-tier-pbkdf2.md) so AES-KW/CBC/CTR and ChaCha20 can start immediately without waiting on `monomorphic-hmac-hkdf-pbkdf2`.

- Reuse `proofs/Rind/X86_64/AesModesApi.lean` and `proofs/Rind/Portable/AesKw.lean` via `admin/lean-copies` or shared target-parameterized proof modules where `x86_64` and `aarch64` share `mid/` code (`mid/aes_kw.rs`, `mid/aes_cbc.rs`, `mid/aes_ctr.rs`, `mid/chacha20.rs`).
- Register all newly proven operations (including x86_64 AES-CBC and AES-CTR) in `benchmarks/verified/{aes,chacha}.toml`, witness them in `Checks/*Witnesses.lean`, and verify with `just prove lean --changed`, `admin/bench-report check`, `admin/audit fix`, and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proofs, and `admin/prove lean --changed` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Prove x86_64 AES-CBC and CTR in Lean](/quest/m2/verified/x86-aes.md) - ports x86_64 AES-NI CBC/CTR HOL Light proofs onto Kraken
- [Prove hot-tier PBKDF2-HMAC-SHA2 on x86_64 and aarch64](/quest/m2/verified/hot-tier-pbkdf2.md) - sibling hot-tier KDF quest gated on `monomorphic-hmac-hkdf-pbkdf2`
- [Prove portable symmetric, KDF, and HPKE operations](/quest/m2/portable/symmetric-kdf-and-hpke.md) - `portable` backend coverage for ChaCha20, PBKDF2, and HPKE
- [Every rind path is proven, with the smallest trust base](/quest/m2/verified/README.md) - parent verification epic
