# [S] x86_64 SHA-1 dispatch states one contract per path

## Goal

Replace x86_64's monolithic `Sha1Blocks` hypothesis with a per-path `Sha1Routine`, as `Sha256Routine` does for SHA-256, so each later tier retires only its own case.

## Plan

- In `proofs/Rind/X86_64/ShaBlocks.lean`, define `Sha1Routine : low.x86_64.sha1_mux.Path → Prop` with one case per `Path` variant (`Shaext`, `Avx2`, `Avx`, `Ssse3`, `Nohw`). Keep the SHA extensions' padded-compression field. Prove `Compresses sha1.compress low.x86_64.sha1_mux.sha1_compress_blocks` from the selected path's case.
- Keep the theorems over `Sha1Blocks` stable for their callers (digest, HMAC, HKDF, RSA). Keep the pinned axioms unchanged, and copy the aarch64 hypothesis' shape only where its dispatch differs.
