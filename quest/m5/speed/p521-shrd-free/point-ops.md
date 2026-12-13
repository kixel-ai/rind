# [L] Prove fold rewrites in inline P-521 point operations

## Goal

Replace the 56 ADX shift-by-9 fold sites in `p521_jadd`, `p521_jdouble` and `p521_jmixadd` with the rule selected by the maintainer and proved for the square.

## Required

- [Square fold proof](/quest/m5/speed/p521-shrd-free/square.md) - supplies the rule and the encoding checks.

## Plan

Check that any clobbered flags or scratch registers are dead at each fold exit and prove exact address-trace equivalence with the original. Bind the pinned bytes and transfer the available HOL contracts. The pinned mixed-add theorem supplies CORRECT only. Establish its access bounds independently before projecting to the region-checked model, and check its constant time independently of the HOL correctness import.
