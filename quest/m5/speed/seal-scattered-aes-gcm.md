# [S] Seal scattered AES-GCM messages in rind-aws-lc-rs without a heap copy

## Goal

`LessSafeKey::seal_in_place_scatter` and `TlsRecordSealingKey::seal_out_of_place_scatter` in `rind-aws-lc-rs` seal `in_out` and `extra_in` without allocating, and no slower than today, for the AES-GCM messages that `rind::aead::Sealer` runs through a stitched kernel: whole blocks at or above the crossover, on x86_64 with VAES and on AArch64 with PMULL.

Today they join the two in a heap `Vec`, seal it in place, and copy it back. The buffer holds only ciphertext when it is freed, so the cost is one allocation and two copies, not a leak.

Non-goals: ChaCha20-Poly1305, x86_64 without VAES, and messages below the crossover, which keep the join because `Sealer` stays slower there; changing any upstream adapter API signature.

## Plan

- `Sealer` seals the two buffers in place, and since it runs the stitched kernels it may be fast enough to call here. While it encrypted and authenticated in separate passes, calling it instead of joining was measured on a Zen 3+ laptop, with a one-byte `extra_in`:

  | `in_out` | AES-128-GCM | AES-256-GCM | ChaCha20-Poly1305 |
  |---|---|---|---|
  | 16 B | +240% | +236% | +111% |
  | 1350 B | +52% | +53% | +35% |
  | 16 KiB | +51% | +46% | +21% |

- Timed again on 2026-12-31 with the stitched kernels, `Sealer` pays only for long messages. With a one-byte `extra_in`, against the join, on a Core Ultra 9 275HX P-core (VAES with AVX2, while proofs ran on other cores) and a Raspberry Pi 5 (Cortex-A76, PMULL):

  | `in_out` | 275HX AES-128 | 275HX AES-256 | Pi 5 AES-128 | Pi 5 AES-256 |
  |---|---|---|---|---|
  | 1350 B | +29% | +28% | -1% | +1% |
  | 4 KiB | +6% | +7% | -8% | -6% |
  | 8 KiB | -3% | -2% | -11% | -8% |
  | 16 KiB | -8% | -5% | -12% | -9% |

  With a 300-byte `extra_in`, 8 KiB is even on the 275HX (+1%). No AVX-512 CPU was timed.
- Seal through `Sealer` only where it is no slower: from about 4 KiB on the Pi 5 and 12 KiB on the 275HX, where 8 KiB is close to even. First give the adapter a way to ask whether the CPU has a stitched kernel, since without one the join stays faster at every length.
- Keep the length check that runs before anything is written. The differential, ctgrind and TLS record tests already cover the call.
