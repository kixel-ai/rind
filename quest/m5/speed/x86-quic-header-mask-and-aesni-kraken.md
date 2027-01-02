# [S] Recover x86_64 QUIC header-mask regression and track AES-NI Kraken grounding

## Goal

Recover the compounded `~1.24×` x86_64 AES-128 QUIC header-mask latency regression introduced across [PR #2946](https://github.com/kixel-ai/rind/pull/2946) (`1.05×` on Zen 5 vs pre-`#2946` `main`) and [PR #3263](https://github.com/kixel-ai/rind/pull/3263) (`1.18×` on Zen 5 vs post-`#2946`, `benchmarks/x86-aes-gcm-short.md:107, 172`)—which cumulatively exceeds `AGENTS.md`'s 20% budget—without reopening the inlined-copy `prove-bytes` soundness gap closed by `#3263`, and ground the proven x86_64 AES-NI kernels on Kraken once AES-NI instruction support is available.

Non-goals: reverting `#3263`'s `#[unsafe(naked)]` standalone enforcement (`asm.standalone()` in `admin/prove_lib/asm.py`), adding unproven fast paths (`AGENTS.md`), or forking `AeneasVerif/kraken`.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` 35h PR audit): ✅ keep [PR #2946](https://github.com/kixel-ai/rind/pull/2946) and [PR #3263](https://github.com/kixel-ai/rind/pull/3263) landed to preserve standalone `prove-bytes` coverage, and plan this `[S]` `m5/speed` quest to recover QUIC header-mask latency via a proven low-overhead naked AES-NI kernel and track moving x86_64 AES-NI off `verified-garbage`'s cosimulated ISA (`²`) onto Kraken (rejected: accepting the `~1.24×` Zen 5 QUIC header-mask regression permanently; reverting `#3263`'s naked function on `aes*_encrypt` and verifying inlined callsites).

Verified evidence in current `main`:
- `benchmarks/x86-aes-gcm-short.md:107` shows `#2946` regressed QUIC header mask by `1.05×` on Zen 5 (`1.02–1.12×` across cores).
- `benchmarks/x86-aes-gcm-short.md:149-185` shows `#3263` added another `1.18× (1.06–1.39)` on Zen 5 (`1.10×` Xeon 6973P-C, `1.11–1.12×` 270K P, `1.09×` Zen 3) for AES-128 QUIC header mask (compounded `~1.24×` on Zen 5), while AES-GCM/CTR/CBC/KW/HPKE stayed flat (`0.95–1.05×`).
- `benchmarks/lean-proofs/x86_64/aes.json` shows `aes_header_new` and `aes_header_mask` rest on `verified-garbage`'s cosimulated ISA (`cosim-isa`, footnote `²`) because pinned Kraken lacks AES-NI instructions (`quest/m1/foundations/x86-kraken-isa-refinement.md:216`).

Implementation steps:

1. **Profile and recover x86_64 QUIC header-mask latency:**
   - Profile `rind::aead::quic::HeaderProtectionKey::mask` (`rind/src/aead/quic.rs` → `rind/src/low/x86_64/aes.rs:1321-1615`) on Zen 5 and Intel hosts to separate call-setup / stack-spill / round-key-load overhead from the AES-NI pipeline.
   - Implement a proven standalone `#[unsafe(naked)] extern "sysv64"` kernel (e.g., passing the 16-byte sample/mask directly in `xmm0` or taking `&[u8; 16]` without extra stack copies, matching the `aes*_encrypt_words_asm` pattern that eliminated `#3263`'s key-wrap stall) and prove it in Lean with zero new axioms beyond `sysv_x86_64_call.aesni`.
   - Benchmark with `swole` against `main` and `aws-lc-rs` (recording before/after numbers in `benchmarks/x86-aes-gcm-short.md`), bringing AES-128/256 QUIC header mask back within parity of pre-`#2946` `main` and `aws-lc-rs`.
2. **Track AES-NI Kraken grounding:**
   - If Kraken has gained AES-NI (`aesenc`, `aesenclast`, `aesdec`, `aesdeclast`, `aesimc`, `aeskeygenassist`) by the time this quest runs—or once [compact-kraken-release-representation](/quest/m1/foundations/compact-kraken-release-representation.md) is in place—ground the AES-NI kernels on Kraken (or document the remaining missing Kraken opcodes in [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md) and finish the perf recovery cleanly without blocking on upstream).
3. **Verify:**
   - Run `just test aead aes`, `just abi-check aes`, `just prove-bytes`, `just prove lean --changed`, `admin/ctgrind`, and `just ci`.

## Hosts

- linux - runs `swole`, `prove-bytes`, `ctgrind`, and Lean proofs
- x86_64 - measures and verifies x86_64 AES-NI QUIC header-mask latency

## Related

- [The hot tiers get the speedups nobody has taken yet](/quest/m5/speed/README.md) - parent hot-tier performance epic
- [Replace per-instruction X86_64/Release/*.lean listings with a compact Kraken representation](/quest/m1/foundations/compact-kraken-release-representation.md) - prerequisite before expanding `X86_64/Release/` with additional routines
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - tracks missing AES-NI opcodes in Kraken
