# [XL] armv7's SHA-1 is proven

## Goal

SHA-1's block function and the hash APIs that call it are proven against FIPS 180-4 on every ARMv7 tier.

## Plan

- `proofs/hol-light/sha1_spec.ml` defines FIPS 180-4 compression. `SHA1_BLOCK_DATA_ORDER_HW_SUBROUTINE_CORRECT` in `proofs/hol-light/armv7/sha1_armv4.ml` proves the crypto-extension routine against it from entry to ABI return. The byte and symbol checks also cover the NEON and integer routines.
- For the integer routine, `SHA1_NOHW_ROUNDS`, `SHA1_NOHW_SCHEDULE`, and `SHA1_NOHW_FEED` express the round, schedule, and feed-forward arithmetic in the form its instructions compute. Connect those lemmas to the instruction trace, then prove the block loop and the subroutine return.
- Prove `sha1_block_data_order_neon` against the shared spec and prove the public trace and memory bounds of all three routines.
- Restate the subroutine contracts in Lean against `Rind/HashSpec.lean` and compose the entry guard, empty-input handling, and CPU dispatch with the hash and MAC glue. Check the bytes and axioms before recording coverage for the proven API paths.

## Related

- [SHA-1 on x86_64, aarch64, and the portable backend](/quest/m5/verified/sha1.md) shares the spec and the hash and MAC contracts.
