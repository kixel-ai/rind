# [XS] AES-192-GCM earns its ✓ on aarch64 cores with SHA3

## Goal

`benchmarks/verified.toml` has a `rind` entry for `aes192-gcm/*` and `aes192-gcm-open/*` on aarch64 cores with SHA3, whose `since` is the commit [kixel-ai/rind#1811](https://github.com/kixel-ai/rind/pull/1811) landed as on `main`, so docs/benchmarks.md marks results of rind's proven eight-way AES-192-GCM copies with a ✓ and leaves earlier ones, which ran aws-lc's text, unmarked.

## Plan

- [kixel-ai/rind#1811](https://github.com/kixel-ai/rind/pull/1811) proved rind's structured copies of `aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192` (`Rind/Aarch64/AesGcm8x192Kernel.lean`'s `enc_correct` and `dec_correct`) and, through `Rind/Aarch64/AesGcm192.lean`'s axioms, the AEAD API with AES-192 keys on those cores (`Rind/Aarch64/AesGcmAead.lean`). Its squash commit only exists once it lands, so the entry follows it, as [kixel-ai/rind#1745](https://github.com/kixel-ai/rind/pull/1745) followed [kixel-ai/rind#1583](https://github.com/kixel-ai/rind/pull/1583).
- Model the entry on the aarch64 AES-128 and AES-256 one, with `sha3` in `cpu`: its proof names the short path, those copies, composed with rind's Lean proofs of the machine code rind's Linux build emits and `admin/apple-bytes` checks Apple's build holds, on pyca/verified-garbage's model with rind's instructions, which `admin/prove vg` cosimulates against the CPU, and rind's HOL Light proofs of its constant-time tag compare.
- `admin/bench-report render` must accept the entry; the ✓ shows once a SHA3 host's results at or after `since` are in.
