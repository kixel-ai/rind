# [M] Prove portable symmetric, KDF, and HPKE operations

## Goal

Prove the remaining unmarked `portable` backend symmetric, KDF, and HPKE operations in Lean (`proofs/Rind/Portable/`) and register them as `✓` in `benchmarks/verified/`:

- **ChaCha20-Poly1305 and XChaCha20-Poly1305** on 64-bit `portable` (closing the gap where only 32-bit `Mcu` proved ChaCha20-Poly1305 while 64-bit `portable` in `ALGORITHMS.md` has no mark), plus raw **ChaCha20** stream cipher (`rind::cipher::ChaCha20`).
- **PBKDF2** (`rind::pbkdf2`) over `portable`'s already-proven HMAC proofs.
- **HPKE** (`rind::hpke` base mode and export-only) over `portable`'s already-proven X25519, ML-KEM, HKDF, and AEAD proofs (and NIST curves once [nist-curves-and-x25519-32bit](/quest/m2/portable/nist-curves-and-x25519-32bit.md) lands).

Non-goals: proving 32-bit `limb32` NIST curves, duplicating hot-tier assembly proofs (owned by [hot-tier-aes-chacha-and-pbkdf2](/quest/m2/verified/hot-tier-aes-and-chacha.md) and [hot-tier-hpke-and-x86-rsa-oaep](/quest/m2/verified/hot-tier-hpke-and-x86-rsa-oaep.md)), or weakening `open_assumptions`.

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ prove 64-bit `portable` ChaCha20-Poly1305, XChaCha20-Poly1305, raw ChaCha20, PBKDF2, and HPKE in Lean so `VISION.md`'s single proven `portable` backend covers every symmetric/KDF/HPKE primitive.

- Wait for [verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md) so `portable` PBKDF2 and HPKE proofs target the frozen monomorphic `hmac`/`hkdf`/`pbkdf2`/`agreement` APIs.
- Reuse `proofs/Rind/X86_64/Poly1305Unbounded.lean`, `ChaCha20Poly1305*.lean`, `Hpke*.lean`, and `Mcu`'s portable ChaCha20 proofs via `admin/lean-copies` where `low::portable` and `low::generic` share Rust implementations.
- Witness all new theorems in `proofs/Rind/Portable/Checks/*Witnesses.lean`, add `arch = "portable"` entries in `benchmarks/verified/{chacha,hash,hpke}.toml`, refresh `ALGORITHMS.md` via `admin/audit fix`, and verify with `just prove lean --changed` and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proofs, and `admin/prove lean --changed` run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Verify rind's pre-1-0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - freezes monomorphic `pbkdf2`, `hkdf`, and `agreement` APIs before adding `portable` proofs

## Related

- [Prove the single pure-Rust portable backend (64-bit limbs) end to end](/quest/m2/portable/README.md) - parent `portable` verification epic
- [Prove remaining hot-tier symmetric paths (AES-KW/CBC/CTR, ChaCha20)](/quest/m2/verified/hot-tier-aes-and-chacha.md) - hot-tier sibling
- [Prove hot-tier PBKDF2-HMAC-SHA2 on x86_64 and aarch64](/quest/m2/verified/hot-tier-pbkdf2.md) - hot-tier PBKDF2 sibling
