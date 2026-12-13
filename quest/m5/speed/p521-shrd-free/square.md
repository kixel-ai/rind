# [L] Prove the P-521 square fold rewrite

## Goal

Prove the shift-by-9 rule the maintainer selects in the [epic's Waiting section](/quest/m5/speed/p521-shrd-free/README.md#waiting) and use it at the eight `bignum_sqr_p521` fold sites.

## Plan

Extend the encoder, instruction model and cosimulation for the selected rule. Prove that it produces the same destination value and that any changed flags or scratch register are dead at the fold exit. Use the selected rule's equivalence relation to transfer the square's CORRECT and SAFE contracts from the pinned bytes. Measure caller performance on both desktop core types and require at most 1.02× the current ADX time for each affected caller benchmark on Lion Cove, as specified in the epic.
