# [S] AES header protection on Apple silicon matches aws-lc-rs

## Goal

rind's QUIC AES header-protection mask (`rind::aead::quic::HeaderProtectionKey::mask`) takes no more than 1.10× aws-lc-rs's time on `mini`'s Apple M5 Pro and `kixtop`'s M4, for AES-128 and AES-256, and stays ahead on every other host, so `benchmarks/gaps.toml` drops its `quic-header-protection/aes*` entry.

## Plan

Found by the Mac mini's first report run ([kixel-ai/rind#1114](https://github.com/kixel-ai/rind/pull/1114)): two runs of the same commit on its Super cores measured rind at 3.79 against aws-lc-rs's 3.26 ns for AES-128 (1.16×) and 4.19 against 3.65 ns for AES-256 (1.15×), with ring between them. `kixtop`'s M4 measured rind ahead, at 2.50 against 2.89 ns, but under Criterion at `8656d89`, before the benches moved to swole ([kixel-ai/rind#1141](https://github.com/kixel-ai/rind/pull/1141)) and before aarch64's AES-GCM was proven ([kixel-ai/rind#1110](https://github.com/kixel-ai/rind/pull/1110)).

A gap of half a nanosecond is a few cycles. What is known, and what to try if `kixtop` still shows it:

- `kixtop` at `f5a6f4784` under swole: rind trails there too, at 1.21× and 1.20× aws-lc-rs (4.22 against 3.47 ns for AES-128), so the gap is not specific to the M5. Over the same span rind's 32-byte AES-GCM seal slowed by 4 to 6 ns on both Apple hosts ([kixel-ai/rind#1676](https://github.com/kixel-ai/rind/issues/1676)).
- [kixel-ai/rind#1913](https://github.com/kixel-ai/rind/pull/1913) bisected that slowdown on `mini` to [kixel-ai/rind#1615](https://github.com/kixel-ai/rind/pull/1615), an SLH-DSA-only edit that changed LLVM's inlining: `enter_cpu_state` and `leave_cpu_state`, which every secret entry runs, went out of line, and the mask rose from 3.3 to 4.0 ns (+21%) beside it. #1913 always inlines them. On `mini` at `a7f4cbf16`, before and after #1913, paired `swole bench` measured rind's AES-128 mask at 3.10 ns against aws-lc-rs's 3.23 ns, and AES-256's at 3.45 ns, so `mini` no longer shows the gap; `kixtop` is unmeasured since.
- Diff `Aes::header_protection_mask`'s aarch64 code before and after #1110.
- `Masker` reaches the cipher through a function pointer (`rind/src/aead/quic.rs`) so that matching on `Key` names no cipher's code. Measure a direct call, since an indirect one costs a few cycles.

Keep whatever closes it to the API as is: no new public QUIC API without an end-to-end win.

## Waiting

- Maintainer: `mini` now times rind's AES header-protection mask ahead of aws-lc-rs (3.10 against 3.23 ns for AES-128, paired `swole bench` in kixel-ai/rind#1913), so the gap this quest and draft kixel-ai/rind#1426 chase may be gone. What next?
  - Re-measure on `kixtop` and the report hosts, then delete this quest and close #1426 if rind stays within 1.10× (Recommended) - `kixtop` showed the gap too and has not been timed since
  - Delete this quest and close #1426 now - trusts `mini` alone
  - Keep working the plan as written - pursues the direct-call idea even with no gap on `mini`

