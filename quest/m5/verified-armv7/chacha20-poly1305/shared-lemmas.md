# [XS] The ChaCha20 proofs share one copy of their byte lemmas

## Goal

The 31 definitions and lemmas that `proofs/hol-light/x86_64/chacha20_ctr32_ssse3_4x.ml` and `proofs/hol-light/armv7/chacha_armv4.ml` both carry, identical apart from whitespace and comments (about 220 lines in each), live in one file that both proofs load. Both proofs still pass.

## Plan

- The copies include `chacha_bnum` and its `CHACHA_BNUM_*` lemmas, `chacha20_block_words`, `EL_CHACHA20_*` and `LENGTH_CHACHA20_*`, `CHACHA20_STATE_BNUM`, `EL_MAP2_LE`, and `CHACHA_LEN_TAC`. They are about the spec and byte lists, not machine state, so they need no architecture's model. Both proofs already load the fork's `common/chacha20poly1305.ml`, so put the lemmas beside it (for example `common/chacha20_bytes.ml`) and list the file in `thirdparty/s2n-bignum/RIND.md` with the fork's other changes.
- Leave the lemmas that share a name but differ alone: x86_64 works in 16-byte pieces and armv7 in 32-bit words.
- Run `admin/prove hol-light x86_64` and `admin/prove hol-light armv7` through `quest gate`.

## Related

- [armv7's NEON ChaCha20](/quest/m5/verified-armv7/chacha20-poly1305/chacha20-neon.md) - edits `chacha_armv4.ml` too, so whichever lands second merges
