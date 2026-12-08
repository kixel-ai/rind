# [L] Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean

## Goal

Every public hostile-input parser (`asn1`, `pkcs8`, `pkcs1`, `sec1`, `spki`, key and point decoders) and verification/decapsulation entry point (`ecdsa`, `ed25519`, `rsa`, `ml_kem`, `ml_dsa`, `slh_dsa`, `hpke`, `oprf`, `vrf`, `frost`, `opaque`, `aead`, `key_wrap`) in `rind` has a Lean theorem over Aeneas's translation proving `∀ bytes : List U8, f bytes ≠ Result.fail .panic` (never panicking on any arbitrary byte slice of any length), pinned in `Rind/<Arch>/Axioms.lean`. Non-goal: adapter crates outside `rind` or allocator OOM freedom.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ prove total hostile-input panic-freedom in Lean over Aeneas's translation across `rind`'s public parsers and verification/decapsulation entry points as the first half of the panic-freedom epic, followed by the automated clippy-expect guard (rejected: continuing to rely solely on fuzzing and manual review of clippy `reason = "..."` strings; dropping).

- **Audit existing theorems:** Many existing total-correctness proofs in `proofs/Rind/` already imply panic-freedom on *valid* inputs or on specific DER containers (such as `Rind/Der/` and PR #1557's RSA loading), but leave malformed lengths, trailing bytes, out-of-range coordinates/scalars, or truncated ciphertexts either unquantified or only checked per-case. Extract a uniform `PanicFree` predicate (`∀ input, result ≠ .fail .panic`, allowing `Ok`, `Err`, or modeled non-termination where applicable) and prove it for every public hostile-input entry point already translated by Aeneas.
- **Close remaining parser and entry-point gaps:** Prioritize modules carrying `#[expect(clippy::indexing_slicing | arithmetic_side_effects)]` in hostile-input paths (`high/asn1.rs`, `high/pkcs1.rs`, `high/pkcs8.rs`, `high/sec1.rs`, `high/ecdsa.rs`, `high/rsa.rs`, `mid/mldsa.rs`, `mid/mlkem.rs`, `mid/slhdsa.rs`, `mid/frost.rs`, `mid/oprf`, `mid/opaque`, `mid/hpke`). Any entry point whose underlying algorithm proof is still pending in `m4/verified` can prove panic-freedom directly over its opaque low-level calls where those calls are safe for all well-typed slice arguments.
- **Pin and replay:** Pin every top-level `PanicFree` theorem in `Rind/<Arch>/Axioms.lean` (so adding axioms or weakening signatures fails CI), verify under `admin/prove lean` (including `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`), and record coverage in `AUDIT.md` and `proofs/README.md`.

## Related

- [RSA SPKI and PKCS#8 key loading are proven](/quest/m4/verified/der-keys-and-ecdsa-signatures.md) - already covers RSA DER container decoding on valid and malformed inputs
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - ensures `PanicFree` theorems are non-vacuous
