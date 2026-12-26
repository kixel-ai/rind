# [S] Seal scattered AES-GCM messages in rind-aws-lc-rs without a heap copy

## Goal

`LessSafeKey::seal_in_place_scatter` and `TlsRecordSealingKey::seal_out_of_place_scatter` in `rind-aws-lc-rs` seal `in_out` and `extra_in` without allocating, and no slower than today, for the AES-GCM messages that `rind::aead::Sealer` runs through a stitched kernel: whole blocks at or above the crossover, on x86_64 with VAES and on AArch64 with PMULL.

Today they join the two in a heap `Vec`, seal it in place, and copy it back. The buffer holds only ciphertext when it is freed, so the cost is one allocation and two copies, not a leak.

Non-goals: ChaCha20-Poly1305, x86_64 without VAES, and messages below the crossover, which keep the join because `Sealer` stays slower there; changing any upstream adapter API signature.

## Plan

- `Sealer` seals the two buffers in place, but encrypts and authenticates in separate passes. Calling it here instead of joining was measured on a Zen 3+ laptop, with a one-byte `extra_in`:

  | `in_out` | AES-128-GCM | AES-256-GCM | ChaCha20-Poly1305 |
  |---|---|---|---|
  | 16 B | +240% | +236% | +111% |
  | 1350 B | +52% | +53% | +35% |
  | 16 KiB | +51% | +46% | +21% |

- Once the required quest lands, time the two again, and seal through `Sealer` only where it is no slower. If that is nowhere, delete this quest.
- Keep the length check that runs before anything is written. The differential, ctgrind and TLS record tests already cover the call.

## Required

- [Route GcmSealer through the existing stitched VAES and AArch64 PMULL kernels](/quest/m5/speed/gcm-sealer-stitched-kernels.md) - makes `Sealer` fast enough to call here
