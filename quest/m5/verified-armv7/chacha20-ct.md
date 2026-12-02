# [L] armv7's ChaCha20 routines are constant-time

## Goal

`proofs/hol-light/armv7/chacha_armv4.ml` proves `ChaCha20_ctr32_nohw` and `ChaCha20_ctr32_neon` constant-time on the AArch32 model: each routine's branches and memory accesses depend only on the buffer's address and length, the key's and counter-and-nonce's addresses, SP, and the code and return addresses, never on the key, counter, nonce, or data.

## Plan

Split from `quest/m5/verified-armv7/chacha20-poly1305.md` after [kixel-ai/rind#1295](https://github.com/kixel-ai/rind/pull/1295) proved `ChaCha20_ctr32_nohw` functionally (maintainer decision 2026-12-02, [comment](https://github.com/kixel-ai/rind/pull/1295#issuecomment-7332608941)).

- State a `_SAFE` theorem for each routine using `aarch32/proofs/consttime.ml`'s tactics, as `ct_compare_bytes.ml` and `ct_compare_16.ml` do, taking the same frame and nonoverlapping premises as the `_CORRECT` theorems.
- The trace is a function of the public inputs alone: buffer address and length, key address, counter-and-nonce pointer held in the stack slot, SP, code address `pc`, and return address. In `memaccess_inbounds`, list as readable the buffer, key, counter and nonce, frame, constants, and the four-byte stack argument slot at entry SP (read by `ldr r12,[sp,#0]`); list the buffer and frame as writable.
- The integer routine's partial-block byte loop runs once per byte of the public length; the NEON routine's tails branch on length alone and its handoff can reuse the integer routine's loop theorem. A skipped conditional access has length zero in the trace, as [the armv7 epic's README](/quest/m5/verified-armv7/README.md) records.
- Independent of [armv7's NEON ChaCha20 functional proof](/quest/m5/verified-armv7/chacha20-neon.md): neither needs the other's invariants.
- Update `proofs/README.md` and `low::arm::chacha_armv4`'s doc.

## Related

- [armv7's NEON ChaCha20 is proven](/quest/m5/verified-armv7/chacha20-neon.md) - edits `chacha_armv4.ml` in parallel
- [armv7's ChaCha20-Poly1305 seal and open are proven](/quest/m5/verified-armv7/chacha20-poly1305-lean.md) - restates the constant-time contracts for the armv7 ✓

## Closes

- [#1359](https://github.com/kixel-ai/rind/issues/1359)
