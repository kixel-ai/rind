# [S] Finish macOS AArch64 RSA-4096 and OAEP apple-bytes proof coverage

## Goal

Extend AArch64's already-proven Linux `✓¹³⁴⁶` RSA-4096 PKCS#1 v1.5 signing and RSA-2048 OAEP encryption/decryption rows in `benchmarks/verified/rsa.toml` to macOS (`admin/apple-bytes` passing for the routines those rows name, removing `os = "linux"` on those three entries) and confirm `no crypto` AArch64 RSA coverage.

Non-goals: redoing Linux AArch64 RSA-2048 sign/verify/load, RSA-4096 sign, or RSA-2048 OAEP proofs (all already `✓¹³⁴⁶` on `main` in `ALGORITHMS.md` and `benchmarks/verified/rsa.toml`), or x86_64 RSA-OAEP / RSA-3072/4096 proofs (tracked in `m2/verified/`).

## Plan

Rescoped 2027-01-01 (vision backlog audit): Linux AArch64 RSA-2048 verify/sign/load, RSA-4096 PKCS#1 v1.5 sign, and RSA-2048 SHA-256 OAEP encrypt/decrypt already earn `✓¹³⁴⁶` in `benchmarks/verified/rsa.toml` (`RsaLoad`, `RsaApi`, `RsaPrivate`, `RsaSign`, `OaepApi`, `OaepLoad`, `Checks/RsaWitnesses.lean`). Only macOS Mach-O coverage (`admin/apple-bytes`) for `rsa4096-pkcs1-sha256-sign-aarch64-aes-pmull-sha2-linux`, `rsa2048-oaep-sha256-encrypt-aarch64-aes-pmull-sha2-linux`, and `rsa2048-oaep-sha256-decrypt-aarch64-aes-pmull-sha2-linux` (plus confirming whether `no crypto` AArch64 RSA rows can lift without `aes`/`pmull`/`sha2`) remains.

1. Run `admin/apple-bytes` on macOS aarch64 against the routines reached by AArch64 RSA-4096 signing and RSA-2048 OAEP, closing any Mach-O relocation/symbol gaps without loosening `admin/apple-bytes`.
2. Remove `os = "linux"` from those three `benchmarks/verified/rsa.toml` entries (and add `no crypto` coverage if the routines are feature-independent) and refresh `ALGORITHMS.md` via `admin/audit fix`.
3. Verify with `admin/apple-bytes`, `admin/bench-report check`, `admin/audit`, and `just ci`.

## Hosts

- macos - runs `admin/apple-bytes` on Apple Silicon Mach-O release builds
- linux - runs `admin/bench-report check` and `just ci`
