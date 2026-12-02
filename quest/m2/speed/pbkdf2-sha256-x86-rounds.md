# [M] Specialize repeated PBKDF2-HMAC-SHA256 rounds on x86_64

## Goal

Reduce PBKDF2-HMAC-SHA256 derive and verify latency for the same password, salt, iteration count, and output length on x86_64 CPUs with SHA extensions, or record why the current loop wins.

## Plan

In `high/pbkdf2.rs`, `Rind::block` computes the first HMAC over the salt and block counter. Every subsequent HMAC takes exactly the previous 32-byte digest. The keyed inner and outer SHA-256 chaining states already exist. Each needs just one compression with the same padding and encoded length on every repeated round. The current loop calls the general `hmac::Key::tag` for each round. The existing 1,000-iteration row exercises that path 999 times per output block.

- Profile the x86_64 SHA-extension path against main. Try selecting a SHA-256-specific loop once and feeding the fixed-format blocks to the existing SHA-256 code, accumulating the XOR across rounds. Compare against aws-lc-rs and the pinned verified-garbage SHA-NI implementation under equivalent key setup. Its whole-operation entry is a control for whether specializing rind's loop earns its cost. [Verified-garbage's x86_64 implementation](https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/crates/verified-garbage-asm-x86_64/src/pbkdf2_sha256.rs)
- Time the existing `pbkdf2-sha256` row on Intel and AMD with SHA extensions. Cover one and two iterations, a single output block, and a partial second block. Include repeated use of one `Secret` and full-length verification. Measure the one-iteration path separately because it has no repeated round.
- Validate against the existing Wycheproof and differential tests, including long passwords and salts crossing a padding boundary. Preserve full-length constant-time comparison and the existing output and error behavior. Exercise the new secret path under ctgrind and compose the round loop with the existing RFC 8018 proof in `proofs/Rind/X86_64/Pbkdf2.lean`. Keep the faster measured implementation or record the result and close the quest.
