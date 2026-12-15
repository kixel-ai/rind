# [XL] Prove incremental AES-GCM sealing on hot tiers

## Goal

Prove that `aead::Sealer` under every AES-GCM key produces the one-shot
ciphertext and tag for any partition of a message, including empty pieces
and splits inside a block. Cover every hot tier of x86_64 and aarch64.

## Plan

Decided 2026-12-14 (afk, /quest-afk): prove the stateful path separately
from one-shot AES-GCM. `mid::GcmSealer` calls CTR and GHASH independently
and can stop partway through a keystream block.

- Translate the exported `new`, `update` and consuming `finish` through
  `rind/src/mid/gcm_sealer.rs`. Induct over updates with a common invariant
  for the next counter, lengths, GHASH of padded AAD and complete ciphertext
  blocks, and the partial block's ciphertext prefix and unused keystream.
- Prove final padding, length encoding and tag masking against the one-shot
  specification. Cover AAD and cumulative message limits, including that
  rejected updates preserve both the buffer and sealer state. On 32-bit
  targets the whole stream need never fit in one slice.
- Compose each backend's CTR and GHASH proofs under the
  [composition rule](/quest/m2/verified/README.md#composition-rule).
  Pin the API axioms and update the proof ledger. Teach `admin/bench-report`'s
  `load_verified` to recognize the unranked AES rows from
  `rind-bench/benches/aead_sealer.rs` and record their coverage.
