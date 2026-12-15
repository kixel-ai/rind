# [S] Credit the verified HPKE paths on measurements of the proven Rust

## Goal

Give the four registered HPKE rows their composite verification marks on x86_64 and aarch64 only for measurements containing [the HPKE proofs and Rust changes](https://github.com/kixel-ai/rind/pull/1965). Keep earlier measurements unmarked.

## Plan

Use the squash commit of that PR on `main` as `since` in `benchmarks/verified.toml`. A branch SHA would disappear from history. Cite `proofs/Rind/X86_64/HpkeConstructors.lean` for the two X25519 setup rows and `Hpke.lean` for the two timed context operations. Both targets use the same statements.

- `hpke-x25519-setup-sender` and `hpke-x25519-setup-recipient` need `x25519-ecdh`, `hkdf-sha256/extract-expand`, `hkdf-sha256/expand` and `aes128-gcm/1350B` (includes AES key setup, which has no separate registered row).
- `hpke-x25519-aes128-gcm-seal/1350B` needs `aes128-gcm/1350B`. `hpke-x25519-aes128-gcm-open/1350B` needs `aes128-gcm-open/1350B`. Setup is outside both timed loops.
- Check the marks with `admin/bench-report render` against the saved measurements and a fixture at the new revision. No post-quantum HPKE rows are registered.

## Waiting

- kixel-ai/rind: [The proof PR](https://github.com/kixel-ai/rind/pull/1965) must land before its squash SHA exists. Check its merge commit on `main`.
