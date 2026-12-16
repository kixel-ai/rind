# [S] Validate the AEAD open, pieced AAD, and RandomizedNonceKey change

## Goal

The breaking `rind::aead` change is written, but nothing has compiled, tested, benchmarked, or elaborated it. Before it merges:

- One-shot sealing and opening with one AAD slice lose no throughput against `main` from the `aead::single` dispatch in `Expanded::seal` and `Expanded::open`, at short packets above all.
- Every workspace caller, adapter, test, and Lean proof passes, constant-time checks included.

Non-goals: proving AAD in two or more pieces, or changing `Sealer`'s cipher linking (owned by [sealer-links-one-cipher](/quest/m4/adoption/sealer-links-one-cipher.md)).

## Plan

- Time AES-GCM and ChaCha20-Poly1305, sealing and opening, paired with `main` on x86_64 and aarch64, with aws-lc-rs's rows beside them: `nix run .#swole -- bench main -- -p rind-bench --bench aes_gcm --bench chacha20poly1305`. Read `32B`, `1350B`, and `quic-64B`, which only AES-GCM has: ChaCha20-Poly1305's shortest rows are `32B` and `quic-128B`. Where timings are noisy, count instructions with `swole sim` ([CONTRIBUTING.md](/CONTRIBUTING.md)).
- Fix any regression beyond noise in the dispatch, keeping one slice on the fused kernels.
- Run `just ci`, `admin/ctgrind`, and `admin/prove lean`, and fix what fails.
- Record the results in the PR's `## Validation`, and delete this quest in the same PR once they pass.

## Related

- [Link only the key's cipher into aead::Sealer](/quest/m4/adoption/sealer-links-one-cipher.md)
