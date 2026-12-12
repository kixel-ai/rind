# [M] The portable backend's secret branches are checked on loongarch64

## Goal

rind's portable backend built for `loongarch64-unknown-linux-gnu` gets a weekly constant-time check that fails on a branch or memory address that depends on a secret, as `ctgrind.yml`'s `portable-targets` jobs check i686, s390x, riscv64gc, and 32-bit PowerPC with valgrind. Any branch it finds is fixed in its PR.

## Plan

Split from [kixel-ai/rind#859](https://github.com/kixel-ai/rind/pull/859), which checks the portable targets `build.yml`'s `qemu` job tests, i686, and ARMv6: valgrind (through 3.27) has no LoongArch port (UPSTREAM.md, "Valgrind has no LoongArch port").

- Recommended: extend `admin/ct-qemu` with `qemu-loongarch64`, teaching its plugin (`admin/ct-qemu-plugin.c`, which takes only `arm` and `aarch64` and finds its marks by their `hint` encodings) a LoongArch mark instruction, and add `ct_qemu_*` tests for the portable backend, gated on `rind_backend = "portable"`. ct-qemu compares two seeds' traces, so it misses a branch both seeds steer the same way: each test picks secrets that drive every branch-prone idiom both ways, such as a carry or borrow set and clear, zero and nonzero coefficients, and a sign mask set and clear. Cover what the portable backend runs on a secret: the NIST field and scalar arithmetic, X25519 and Ed25519, `aes_nohw` and `ghash_nohw`, Poly1305, ML-KEM, ML-DSA, SLH-DSA, and RSA.
- Alternative: wait for a valgrind LoongArch port, then add `loongarch64` to `flake.nix`'s `portable` set and the `portable-targets` matrix; nothing else changes.
- The same `ct_qemu` tests would also check what valgrind cannot run elsewhere, such as ARMv5TE (`arm-linux-androideabi`), which is not worth a quest of its own.

## Waiting

- Maintainer: is a constant-time check for loongarch64 still wanted, now that [trim-qemu-matrix](/quest/m0/slim-down/trim-qemu-matrix.md) drops its runtime tests (`just qemu loongarch64`) and only `admin/ct-vartime` still compiles it?
  - Keep it (Recommended) - PLATFORMS.md still lists loongarch64 as a portable target, and the libsodium and RUSTSEC-2026-0426 bugs show compilers branching on secrets on targets like it.
  - Delete this quest - loongarch64 keeps only `admin/ct-vartime`'s scan, matching the trimmed runtime coverage.
