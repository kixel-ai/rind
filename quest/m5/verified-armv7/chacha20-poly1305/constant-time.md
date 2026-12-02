# [L] armv7's ChaCha20 routines are constant-time

## Goal

`proofs/hol-light/armv7/chacha_armv4.ml` proves `ChaCha20_ctr32_nohw` and `ChaCha20_ctr32_neon` constant-time on the AArch32 model. Each routine's branches and memory accesses depend only on the buffer's address and length, the key's and the counter-and-nonce's addresses, SP, and the code and return addresses, never on the key, the counter, the nonce, or the data.

## Plan

- State a `_SAFE` theorem for each routine with `aarch32/proofs/consttime.ml`'s tactics, as `ct_compare_bytes.ml` and `ct_compare_16.ml` do. Take the same frame and nonoverlapping premises as the `_CORRECT` theorems. The trace is a function of the public inputs alone: the buffer's address and length, the key's address, the counter-and-nonce pointer the stack slot holds, SP, the code's address `pc`, and the return address, since the trace records branch targets and the return, as `CT_COMPARE_BYTES_SAFE` lists `pc` and `returnaddress`. In `memaccess_inbounds`, list as readable the buffer, the key, the counter and nonce, the frame, the constants, and the four-byte stack argument slot at entry SP, which the first instruction (`ldr r12,[sp,#0]`) reads to fetch the counter-and-nonce pointer; list the buffer and the frame as writable.
- These are the first `_SAFE` theorems for a looping armv7 routine this size. The integer routine's byte loop over a last partial block runs once per byte of the public length. The NEON routine's tails branch on the length alone, and its handoff can reuse the integer routine's loop theorem. A skipped conditional access has length zero in the trace, as [the epic's README](/quest/m5/verified-armv7/README.md) says.
- Independent of [the NEON routine's functional proof](/quest/m5/verified-armv7/chacha20-poly1305/chacha20-neon.md): neither needs the other's invariants, so both can run in parallel.
- Update `proofs/README.md` and `low::arm::chacha_armv4`'s doc.
