# [S] aarch64's 96-bit AES-GCM theorems state their refusals

## Goal

aarch64's `AesGcm::encrypt` and `decrypt` theorems, and the AEAD API theorems above them, state that AAD of 2^61 bytes or more and messages past 2^36 - 32 bytes are refused with `WrongLength`, leaving the buffer as it was, instead of taking those bounds as hypotheses, as x86_64's and armv7's do.

## Plan

- Restate `aes_gcm_encrypt_spec` and `aes_gcm_decrypt_spec` in `proofs/Rind/Aarch64/AesGcmAead.lean` in x86_64's shape: split on `check_gcm_lengths_eq`, and the refused branch returns its inputs.
- Then drop aarch64's own copy of the AEAD API theorems and have `admin/prove` write `Rind/Aarch64/AesGcmApi.lean` from x86_64's, as it does for armv7, so the three targets share one statement.
