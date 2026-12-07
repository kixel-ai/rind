# [S] armv7 SHA-256's conditional loads and store have memaccess_inbounds ranges

## Goal

`proofs/hol-light/armv7/sha256_armv4.ml` states and proves `memaccess_inbounds` readable and writable ranges for all four conditional memory accesses across its integer (`nohw`) and NEON routines, matching [quest/m5/verified-armv7/README.md](/quest/m5/verified-armv7/README.md)'s conditional-access rule and [kixel-ai/rind#1458](https://github.com/kixel-ai/rind/pull/1458)'s SHA-1 pattern, with `proofs/README.md` updated to reflect the bounded conditional accesses.

Non-goals: adding full `memaccess_inbounds` read or write bounds for unconditional accesses on SHA-256 or SHA-1 (kept optional and separate per the maintainer's decision on [kixel-ai/rind#1458](https://github.com/kixel-ai/rind/pull/1458#issuecomment-7462652264)).

## Plan

On [kixel-ai/rind#1458](https://github.com/kixel-ai/rind/pull/1458#issuecomment-7462652264) (2026-12-06), the maintainer kept the no-unconditional-read-bounds precedent for SHA-1 and SHA-256 while requiring conditional loads and stores to carry `memaccess_inbounds` readable or writable ranges, matching the armv7 epic rule. `proofs/hol-light/armv7/sha256_armv4.ml` still has four conditional memory accesses whose `_SUBROUTINE_TRACE` theorems assert no `memaccess_inbounds` (`proofs/README.md:417`):

- `sha256_block_data_order_nohw`: `ldreq r3, [sp, #0x40]` (line 977; reloads the state pointer on the last round).
- `sha256_block_data_order_neon`: `strne r1, [sp, #0x44]` (line 1461; stores the updated input pointer when another block remains), `ldrne r2, [sp]` (line 1774; reloads the next block's first scheduled word), and `ldreq sp, [sp, #0x4c]` (line 1776; restores `sp` after the last block).

Approach:

- Follow `sha1_safe_goal` / `SHA1_BLOCK_DATA_ORDER_NEON_SUBROUTINE_SAFE` from [kixel-ai/rind#1458](https://github.com/kixel-ai/rind/pull/1458): state explicit `memaccess_inbounds` readable stack-frame ranges for the three conditional loads and a writable four-byte stack-frame range for `strne r1, [sp, #0x44]` beside the existing trace witnesses for `nohw` and `neon`, covering both taken and non-taken paths while keeping the existing functional and trace theorems intact.
- Update `proofs/README.md` to qualify which accesses are bounded (`memaccess_inbounds` on the conditional loads and store, while unconditional access bounds remain unstated).
- Verify with `admin/prove hol-light armv7` and confirm `check_axioms ()` and exported Lean axiom statements remain sound.

## Closes

- [#1631](https://github.com/kixel-ai/rind/issues/1631)

## Related

- [armv7's SHA-1 is proven](/quest/m5/verified-armv7/sha1.md) - establishes the `sha1_safe_goal` pattern for conditional load bounds on armv7
