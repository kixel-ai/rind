# [L] Prove the scratch-free P-521 square fold

## Goal

Prove the scratch-free shift-by-9 rule and use it at the eight `bignum_sqr_p521` fold sites.

## Plan

Extend the encoder, instruction model and cosimulation for the rule. Prove that the replacement preserves the destination value and every other register, with only flags requiring a deadness check. Use exact block `Bisim` to transfer the square's CORRECT and SAFE contracts from the pinned bytes. Measure caller performance on both desktop core types and address any regression before shipping the replacement.
