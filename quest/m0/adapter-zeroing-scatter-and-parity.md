# [S] Seal scattered AEAD messages in rind-aws-lc-rs without a heap copy

## Goal

`LessSafeKey::seal_in_place_scatter` and `TlsRecordSealingKey::seal_out_of_place_scatter` in `rind-aws-lc-rs` seal `in_out` and `extra_in` without allocating, and no slower than today.

Today they join the two in a heap `Vec`, seal it in place, and copy it back. The buffer holds only ciphertext when it is freed, so the cost is one allocation and two copies, not a leak.

Non-goals: changing any upstream adapter API signature.

## Plan

- `rind::aead::Sealer` seals the two buffers in place, but encrypts and authenticates in separate passes. Calling it here instead of joining was measured on a Zen 3+ laptop, with a one-byte `extra_in`:

  | `in_out` | AES-128-GCM | AES-256-GCM | ChaCha20-Poly1305 |
  |---|---|---|---|
  | 16 B | +240% | +236% | +111% |
  | 1350 B | +52% | +53% | +35% |
  | 16 KiB | +51% | +46% | +21% |

- So first make `Sealer` run the one-shot assembly over whole blocks, or decide that the allocation is worth more than the speed.
- Then seal through `Sealer`, keeping the length check that runs before anything is written. The differential, ctgrind and TLS record tests already cover the call.
