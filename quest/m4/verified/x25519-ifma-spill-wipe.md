# [L] The AVX-IFMA X25519 ladder drops its stack-spill wipe

## Goal

The converted AVX-IFMA X25519 ladder no longer zeroes its 96-byte spill frame after the loop, and its proof still holds. AGENTS.md's rule to wipe no stack temporaries then has no exception here.

## Plan

Planned with the maintainer on 2026-12-04 (`/quest-run`, on [kixel-ai/rind#1305](https://github.com/kixel-ai/rind/pull/1305)): ✅ #1305 keeps the wipe its proof depends on, and this quest removes it later (rejected: dropping the wipe in #1305).

- The converter in #1305 writes 4 stores per X25519 call to zero the ladder's spill frame. All three of #1305's reviewers flagged the wipe as contrary to AGENTS.md. The stores cost nothing measurable, so removing them is about the rule, not about speed.
- The proof depends on the wipe because later calls in the same exchange reuse the freed stack. Without it, the proof has to track which stack bytes were written since. Extend the frame invariant so it states that the spill bytes are dead after return, rather than zero.
- Measure X25519 before and after on an AVX-IFMA-only host (Arrow Lake), and keep the wipe if removing it costs anything measurable.

## Waiting

- kixel-ai/rind#1305: lands the AVX-IFMA converter and the proof this quest changes, then deletes its quest, so this quest links no blocker; delete this item once `gh pr view 1305` shows it merged
